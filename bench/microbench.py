# SPDX-License-Identifier: MIT
"""Hardware-calibrated microbenchmark suite for nix-archive-1 & NAR-MS-SMT v1.

Measures real wall-clock throughput on the local host (warmup + multiple runs +
mean/std/p50/p95/95% CI) for:
1. Native OpenSSL-backed `hashlib.sha256` (single-core across 64KB..64MB + 8-process aggregate).
2. `nix-archive-1` serialization (small files, mixed Nix package, large binaries).
3. MS-SMT primitives (`CompactedMsSmt` at N=8..4096 and `ExactMsSmt` at D=144/288):
   leaf hash, branch hash, incremental insert/update, disjoint subtree merge,
   proof extraction, proof verification, wire proof size, and `proof_left_offset`.
4. Out-of-order `os.pwrite` scatter-gather I/O (buffered and with `os.fsync`).

Writes sanitized results (no usernames, hostnames, or local paths) to
`bench/results/microbench.json`.
"""

from __future__ import annotations

import hashlib
import json
import math
import multiprocessing
import os
import platform
import random
import ssl
import statistics
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Callable, Dict, List, Sequence, Tuple

# Ensure repository root is importable when invoked as `python3 bench/microbench.py`
_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from bench.nar_protocol import (
    CompactedMsSmt,
    Directory,
    ExactMsSmt,
    Regular,
    branch_hash_bytes,
    encode_lex_key_int,
    leaf_hash_bytes,
    scatter_gather_pwrite_fd,
    serialize_entry,
    serialize_nar,
)


def _percentile(sorted_vals: Sequence[float], p: float) -> float:
    if not sorted_vals:
        return 0.0
    if len(sorted_vals) == 1:
        return float(sorted_vals[0])
    idx = (len(sorted_vals) - 1) * (p / 100.0)
    lo = int(math.floor(idx))
    hi = int(math.ceil(idx))
    if lo == hi:
        return float(sorted_vals[lo])
    frac = idx - lo
    return float(sorted_vals[lo] * (1.0 - frac) + sorted_vals[hi] * frac)


# Exact two-tailed 95% Student-t critical values t_{0.975, df} for df = 1..30
_STUDENT_T_95: Dict[int, float] = {
    1: 12.7062, 2: 4.3027, 3: 3.1824, 4: 2.7764, 5: 2.5706,
    6: 2.4469, 7: 2.3646, 8: 2.3060, 9: 2.2622, 10: 2.2281,
    11: 2.2010, 12: 2.1788, 13: 2.1604, 14: 2.1448, 15: 2.1314,
    16: 2.1199, 17: 2.1098, 18: 2.1009, 19: 2.0930, 20: 2.0860,
    21: 2.0796, 22: 2.0739, 23: 2.0687, 24: 2.0639, 25: 2.0595,
    26: 2.0555, 27: 2.0518, 28: 2.0484, 29: 2.0452, 30: 2.0423,
}


def _student_t_95(df: int) -> float:
    if df <= 0:
        return 0.0
    if df <= 30:
        return _STUDENT_T_95[df]
    return 1.9600


def _summarize(values: Sequence[float]) -> Dict[str, float]:
    vals = sorted(float(v) for v in values)
    n = len(vals)
    mean = statistics.fmean(vals)
    std = statistics.stdev(vals) if n > 1 else 0.0
    t_crit = _student_t_95(n - 1)
    half_ci = t_crit * (std / math.sqrt(n)) if n > 1 else 0.0
    return {
        "n": n,
        "mean": round(mean, 4),
        "std": round(std, 4),
        "min": round(vals[0], 4),
        "p50": round(_percentile(vals, 50.0), 4),
        "p95": round(_percentile(vals, 95.0), 4),
        "max": round(vals[-1], 4),
        "ci95_low": round(max(0.0, mean - half_ci), 4),
        "ci95_high": round(mean + half_ci, 4),
    }


def _time_throughput(
    fn: Callable[[], Any],
    total_bytes: int,
    warmup: int = 3,
    runs: int = 10,
) -> Dict[str, Any]:
    for _ in range(warmup):
        fn()
    mb_s_samples: List[float] = []
    ms_samples: List[float] = []
    mb = total_bytes / (1024.0 * 1024.0)
    for _ in range(runs):
        t0 = time.perf_counter()
        fn()
        dt = time.perf_counter() - t0
        ms_samples.append(dt * 1000.0)
        mb_s_samples.append(mb / dt if dt > 0 else 0.0)
    s_mb = _summarize(mb_s_samples)
    s_ms = _summarize(ms_samples)
    return {
        "total_bytes": total_bytes,
        "mean_mb_s": s_mb["mean"],
        "std_mb_s": s_mb["std"],
        "p50_mb_s": s_mb["p50"],
        "p95_mb_s": s_mb["p95"],
        "ci95_low_mb_s": s_mb["ci95_low"],
        "ci95_high_mb_s": s_mb["ci95_high"],
        "mean_ms": s_ms["mean"],
        "p50_ms": s_ms["p50"],
        "p95_ms": s_ms["p95"],
    }


def _time_ops(
    fn: Callable[[], Any],
    ops_per_call: int,
    warmup: int = 3,
    runs: int = 10,
) -> Dict[str, Any]:
    for _ in range(warmup):
        fn()
    us_samples: List[float] = []
    ops_s_samples: List[float] = []
    for _ in range(runs):
        t0 = time.perf_counter()
        fn()
        dt = time.perf_counter() - t0
        us_per_op = (dt * 1_000_000.0) / ops_per_call
        us_samples.append(us_per_op)
        ops_s_samples.append(ops_per_call / dt if dt > 0 else 0.0)
    s_us = _summarize(us_samples)
    s_ops = _summarize(ops_s_samples)
    return {
        "ops_per_call": ops_per_call,
        "ops_per_sec_mean": s_ops["mean"],
        "ops_per_sec_p50": s_ops["p50"],
        "us_per_op_mean": s_us["mean"],
        "us_per_op_std": s_us["std"],
        "us_per_op_p50": s_us["p50"],
        "us_per_op_p95": s_us["p95"],
        "ci95_low_us": s_us["ci95_low"],
        "ci95_high_us": s_us["ci95_high"],
    }


def _sha256_worker_proc(
    buf_size: int, barrier: Any, result_q: Any, worker_idx: int, seed: int
) -> None:
    rng = random.Random(seed + worker_idx)
    block = rng.randbytes(65536)
    buf = block * (buf_size // 65536)
    # Warmup
    hashlib.sha256(buf).digest()
    barrier.wait()
    t0 = time.perf_counter()
    digest = hashlib.sha256(buf).digest()
    dt = time.perf_counter() - t0
    result_q.put((worker_idx, dt, digest[0]))


def bench_sha256_throughput(warmup: int = 3, runs: int = 10) -> Dict[str, Any]:
    rng = random.Random(1337)
    base_64k = rng.randbytes(65536)
    single_core: Dict[str, Any] = {}
    for label, sz in [
        ("64KB", 64 * 1024),
        ("1MB", 1 * 1024 * 1024),
        ("16MB", 16 * 1024 * 1024),
        ("64MB", 64 * 1024 * 1024),
    ]:
        buf = base_64k * (sz // 65536)
        reps = 64 if sz == 64 * 1024 else 8 if sz == 1024 * 1024 else 1

        def _run(b: bytes = buf, r: int = reps) -> bytes:
            out = b""
            for _ in range(r):
                out = hashlib.sha256(b).digest()
            return out

        res = _time_throughput(_run, sz * reps, warmup=warmup, runs=runs)
        res["buffer_bytes"] = sz
        res["reps_per_run"] = reps
        single_core[label] = res

    # Multi-process 8-core aggregate SHA-256 benchmark (8 x 32 MB = 256 MB)
    workers = min(8, os.cpu_count() or 4)
    per_worker_bytes = 32 * 1024 * 1024
    ctx = multiprocessing.get_context("spawn")
    agg_mb_s_runs: List[float] = []
    for run_i in range(5):
        barrier = ctx.Barrier(workers + 1)
        q = ctx.Queue()
        procs = [
            ctx.Process(
                target=_sha256_worker_proc,
                args=(per_worker_bytes, barrier, q, w, 2000 + run_i * 100),
            )
            for w in range(workers)
        ]
        for p in procs:
            p.start()
        barrier.wait()
        t0 = time.perf_counter()
        worker_dts = []
        for _ in range(workers):
            _idx, wdt, _ = q.get()
            worker_dts.append(wdt)
        wall_dt = time.perf_counter() - t0
        for p in procs:
            p.join()
        total_mb = (workers * per_worker_bytes) / (1024.0 * 1024.0)
        agg_mb_s_runs.append(total_mb / wall_dt)

    agg_sum = _summarize(agg_mb_s_runs)
    single_ref = single_core["64MB"]["mean_mb_s"]
    return {
        "single_core": single_core,
        "multi_process_parallel": {
            "workers": workers,
            "per_worker_bytes": per_worker_bytes,
            "total_bytes": workers * per_worker_bytes,
            "aggregate_mean_mb_s": agg_sum["mean"],
            "aggregate_p50_mb_s": agg_sum["p50"],
            "aggregate_p95_mb_s": agg_sum["p95"],
            "ci95_low_mb_s": agg_sum["ci95_low"],
            "ci95_high_mb_s": agg_sum["ci95_high"],
            "per_worker_mean_mb_s": round(agg_sum["mean"] / workers, 4),
            "speedup_vs_single_core": round(agg_sum["mean"] / single_ref, 3) if single_ref > 0 else 0.0,
        },
    }


def bench_nar_serialization(warmup: int = 3, runs: int = 10) -> Dict[str, Any]:
    rng = random.Random(2026)
    chunk_4k = rng.randbytes(4096)
    chunk_256k = rng.randbytes(256 * 1024)
    chunk_4m = rng.randbytes(4 * 1024 * 1024)

    small_dir = Directory(
        tuple((f"f-{i:04d}.txt".encode(), Regular(False, chunk_4k)) for i in range(1024))
    )
    mixed_dir = Directory(
        tuple((f"obj-{i:03d}.o".encode(), Regular(i % 4 == 0, chunk_256k)) for i in range(64))
    )
    large_dir = Directory(
        tuple((f"libpkg-{i:02d}.so".encode(), Regular(True, chunk_4m)) for i in range(16))
    )

    out: Dict[str, Any] = {}
    for label, tree, fcount in [
        ("small_files_1024x4kb", small_dir, 1024),
        ("mixed_pkg_64x256kb", mixed_dir, 64),
        ("large_blobs_16x4mb", large_dir, 16),
    ]:
        sample_nar = serialize_nar(tree)
        res = _time_throughput(lambda t=tree: serialize_nar(t), len(sample_nar), warmup=warmup, runs=runs)
        res["file_count"] = fcount
        res["serialized_nar_bytes"] = len(sample_nar)
        out[label] = res
    return out


def bench_mssmt_primitives(warmup: int = 3, runs: int = 10) -> Dict[str, Any]:
    rng = random.Random(31415)
    h1 = hashlib.sha256(b"left-seed").digest()
    h2 = hashlib.sha256(b"right-seed").digest()

    # Raw branch_hash ops/s
    branch_res = _time_ops(
        lambda: [branch_hash_bytes(h1, h2, i) for i in range(2000)],
        ops_per_call=2000,
        warmup=warmup,
        runs=runs,
    )

    # Leaf hash throughput on 64KB and 1MB entry payloads + small 256B leaf ops/s
    small_payload = rng.randbytes(256)
    payload_64k = rng.randbytes(64 * 1024)
    payload_1m = rng.randbytes(1024 * 1024)
    leaf_small_ops = _time_ops(
        lambda: [leaf_hash_bytes(small_payload, 256) for _ in range(1000)],
        ops_per_call=1000,
        warmup=warmup,
        runs=runs,
    )
    leaf_64k = _time_throughput(
        lambda: [leaf_hash_bytes(payload_64k, len(payload_64k)) for _ in range(64)],
        len(payload_64k) * 64,
        warmup=warmup,
        runs=runs,
    )
    leaf_1m = _time_throughput(
        lambda: [leaf_hash_bytes(payload_1m, len(payload_1m)) for _ in range(16)],
        len(payload_1m) * 16,
        warmup=warmup,
        runs=runs,
    )

    # CompactedMsSmt across N = 8, 64, 512, 4096 (max_bytes = 32 -> 288-bit keyspace)
    max_bytes = 32
    compacted_by_n: Dict[str, Any] = {}
    for n in (8, 64, 512, 4096):
        names = [f"pkg-{i:05d}.drv".encode() for i in range(n)]
        keys = [encode_lex_key_int(max_bytes, nm) for nm in names]
        lhashes = [hashlib.sha256(nm).digest() for nm in names]
        weights = [1024 + (i % 17) * 256 for i in range(n)]

        tree = CompactedMsSmt(max_bytes)
        for k, lh, w in zip(keys, lhashes, weights):
            tree.insert_hashed(k, lh, w)

        # Build two disjoint halves: interleaved (worst-case radix) & prefix-disjoint (host-sharded)
        left_interleaved = CompactedMsSmt(max_bytes)
        right_interleaved = CompactedMsSmt(max_bytes)
        for idx in range(0, n, 2):
            left_interleaved.insert_hashed(keys[idx], lhashes[idx], weights[idx])
        for idx in range(1, n, 2):
            right_interleaved.insert_hashed(keys[idx], lhashes[idx], weights[idx])

        left_prefix = CompactedMsSmt(max_bytes)
        right_prefix = CompactedMsSmt(max_bytes)
        mid = n // 2
        for idx in range(0, mid):
            left_prefix.insert_hashed(keys[idx], lhashes[idx], weights[idx])
        for idx in range(mid, n):
            right_prefix.insert_hashed(keys[idx], lhashes[idx], weights[idx])

        # Incremental single-leaf update benchmark (update 100 existing keys)
        upd_count = min(n, 100)
        upd_indices = [i * (n // upd_count) for i in range(upd_count)]
        new_lhashes = [hashlib.sha256(names[i] + b":v2").digest() for i in upd_indices]

        def _do_updates() -> None:
            for j, idx in enumerate(upd_indices):
                tree.insert_hashed(keys[idx], new_lhashes[j], weights[idx] + 64)

        ins_res = _time_ops(_do_updates, ops_per_call=upd_count, warmup=warmup, runs=runs)

        # Restore original tree for proof benchmarks
        for idx in upd_indices:
            tree.insert_hashed(keys[idx], lhashes[idx], weights[idx])

        merge_reps = 50 if n <= 64 else 10 if n <= 512 else 3
        merge_res = _time_ops(
            lambda: [left_interleaved.merge(right_interleaved) for _ in range(merge_reps)],
            ops_per_call=merge_reps,
            warmup=2,
            runs=runs,
        )
        prefix_merge_reps = 200
        prefix_merge_res = _time_ops(
            lambda: [left_prefix.merge(right_prefix) for _ in range(prefix_merge_reps)],
            ops_per_call=prefix_merge_reps,
            warmup=2,
            runs=runs,
        )

        # Proof extraction, verification, wire size, proof_left_offset
        sample_idxs = [i * (n // min(n, 64)) for i in range(min(n, 64))]
        proofs = [tree.extract_proof(keys[i]) for i in sample_idxs]
        avg_wire = statistics.fmean(p.wire_size_bytes() for p in proofs)
        avg_steps = statistics.fmean(len(p.steps) for p in proofs)

        extract_res = _time_ops(
            lambda: [tree.extract_proof(keys[i]) for i in sample_idxs],
            ops_per_call=len(sample_idxs),
            warmup=warmup,
            runs=runs,
        )
        extract_res["avg_proof_wire_bytes"] = round(avg_wire, 2)
        extract_res["avg_branch_steps"] = round(avg_steps, 2)

        verify_res = _time_ops(
            lambda: [
                CompactedMsSmt.verify_inclusion(keys[idx], lhashes[idx], weights[idx], proofs[j])
                for j, idx in enumerate(sample_idxs)
            ],
            ops_per_call=len(sample_idxs),
            warmup=warmup,
            runs=runs,
        )

        offset_res = _time_ops(
            lambda: [CompactedMsSmt.proof_left_offset(p) for p in proofs],
            ops_per_call=len(proofs),
            warmup=warmup,
            runs=runs,
        )

        compacted_by_n[str(n)] = {
            "entries": n,
            "max_bytes": max_bytes,
            "bit_depth": 9 * max_bytes,
            "insert_update": ins_res,
            "merge_disjoint_halves": merge_res,
            "merge_prefix_disjoint_halves": prefix_merge_res,
            "extract_proof": extract_res,
            "verify_inclusion": verify_res,
            "proof_left_offset": offset_res,
        }

    # ExactMsSmt (Lean-identical full-depth hashing) at max_bytes=16 (D=144) & max_bytes=32 (D=288), N=64
    exact_by_depth: Dict[str, Any] = {}
    for mb in (16, 32):
        n = 64
        names = [f"pkg-{i:04d}.drv".encode() for i in range(n)]
        keys = [encode_lex_key_int(mb, nm) for nm in names]
        lhashes = [hashlib.sha256(nm).digest() for nm in names]
        weights = [1024 + (i % 11) * 128 for i in range(n)]

        etree = ExactMsSmt(mb)
        for k, lh, w in zip(keys, lhashes, weights):
            etree.insert_hashed(k, lh, w)

        eleft = ExactMsSmt(mb)
        eright = ExactMsSmt(mb)
        for idx in range(0, n, 2):
            eleft.insert_hashed(keys[idx], lhashes[idx], weights[idx])
        for idx in range(1, n, 2):
            eright.insert_hashed(keys[idx], lhashes[idx], weights[idx])

        eproofs = [etree.extract_proof(k) for k in keys[:16]]
        avg_wire = statistics.fmean(p.wire_size_bytes() for p in eproofs)
        avg_sibs = statistics.fmean(len(p.siblings) for p in eproofs)

        e_ins = _time_ops(
            lambda: [etree.insert_hashed(keys[i], lhashes[i], weights[i]) for i in range(16)],
            ops_per_call=16,
            warmup=2,
            runs=runs,
        )
        e_merge = _time_ops(
            lambda: [eleft.merge(eright) for _ in range(5)],
            ops_per_call=5,
            warmup=2,
            runs=runs,
        )
        e_ext = _time_ops(
            lambda: [etree.extract_proof(k) for k in keys[:16]],
            ops_per_call=16,
            warmup=2,
            runs=runs,
        )
        e_ext["avg_compressed_wire_bytes"] = round(avg_wire, 2)
        e_ext["avg_non_empty_siblings"] = round(avg_sibs, 2)
        e_ver = _time_ops(
            lambda: [
                ExactMsSmt.verify_proof(lhashes[i], weights[i], keys[i], eproofs[i])
                for i in range(16)
            ],
            ops_per_call=16,
            warmup=2,
            runs=runs,
        )
        exact_by_depth[f"D{9 * mb}"] = {
            "entries": n,
            "max_bytes": mb,
            "bit_depth": 9 * mb,
            "insert_update": e_ins,
            "merge_disjoint_halves": e_merge,
            "extract_proof": e_ext,
            "verify_proof": e_ver,
        }

    return {
        "branch_hash": branch_res,
        "leaf_hash_small_256b": leaf_small_ops,
        "leaf_hash_64kb": leaf_64k,
        "leaf_hash_1mb": leaf_1m,
        "compacted_mssmt": compacted_by_n,
        "exact_mssmt": exact_by_depth,
    }


def bench_pwrite_scatter_gather(warmup: int = 2, runs: int = 8) -> Dict[str, Any]:
    rng = random.Random(9001)
    results: Dict[str, Any] = {}
    for label, count, chunk_sz in [
        ("1MB_16x64KB", 16, 64 * 1024),
        ("16MB_64x256KB", 64, 256 * 1024),
        ("64MB_64x1MB", 64, 1024 * 1024),
    ]:
        base = rng.randbytes(chunk_sz)
        # Ensure 8-byte aligned slices in scrambled order
        packets: List[Tuple[int, bytes]] = [(i * chunk_sz, base) for i in range(count)]
        rng.shuffle(packets)
        total_dir_bytes = count * chunk_sz
        total_nar_bytes = total_dir_bytes + 96

        def _pwrite_buffered(pkts: List[Tuple[int, bytes]] = packets, td: int = total_dir_bytes) -> None:
            with tempfile.TemporaryFile() as tf:
                scatter_gather_pwrite_fd(tf.fileno(), td, pkts)

        def _pwrite_fsync(pkts: List[Tuple[int, bytes]] = packets, td: int = total_dir_bytes) -> None:
            with tempfile.TemporaryFile() as tf:
                fd = tf.fileno()
                scatter_gather_pwrite_fd(fd, td, pkts)
                os.fsync(fd)

        buf_res = _time_throughput(_pwrite_buffered, total_nar_bytes, warmup=warmup, runs=runs)
        fsync_res = _time_throughput(_pwrite_fsync, total_nar_bytes, warmup=1, runs=max(5, runs // 2))
        results[label] = {
            "chunk_count": count,
            "chunk_bytes": chunk_sz,
            "total_nar_bytes": total_nar_bytes,
            "buffered": buf_res,
            "fsync": fsync_res,
        }
    return results


def run_microbenchmarks() -> Dict[str, Any]:
    warmup = 3
    runs = 10
    t_start = time.perf_counter()

    sha_res = bench_sha256_throughput(warmup=warmup, runs=runs)
    nar_res = bench_nar_serialization(warmup=warmup, runs=runs)
    smt_res = bench_mssmt_primitives(warmup=warmup, runs=runs)
    io_res = bench_pwrite_scatter_gather(warmup=2, runs=8)

    calibration_summary = {
        "sha256_single_core_mb_s": sha_res["single_core"]["64MB"]["mean_mb_s"],
        "sha256_single_core_1mb_mb_s": sha_res["single_core"]["1MB"]["mean_mb_s"],
        "sha256_parallel_aggregate_mb_s": sha_res["multi_process_parallel"]["aggregate_mean_mb_s"],
        "sha256_parallel_workers": sha_res["multi_process_parallel"]["workers"],
        "nar_serialize_mixed_mb_s": nar_res["mixed_pkg_64x256kb"]["mean_mb_s"],
        "nar_serialize_large_mb_s": nar_res["large_blobs_16x4mb"]["mean_mb_s"],
        "nar_serialize_small_mb_s": nar_res["small_files_1024x4kb"]["mean_mb_s"],
        "pwrite_buffered_64mb_mb_s": io_res["64MB_64x1MB"]["buffered"]["mean_mb_s"],
        "pwrite_fsync_64mb_mb_s": io_res["64MB_64x1MB"]["fsync"]["mean_mb_s"],
        "mssmt_branch_hash_us": smt_res["branch_hash"]["us_per_op_mean"],
        "mssmt_leaf_hash_1mb_mb_s": smt_res["leaf_hash_1mb"]["mean_mb_s"],
        "mssmt_compact_insert_us_n8": smt_res["compacted_mssmt"]["8"]["insert_update"]["us_per_op_mean"],
        "mssmt_compact_insert_us_n64": smt_res["compacted_mssmt"]["64"]["insert_update"]["us_per_op_mean"],
        "mssmt_compact_insert_us_n512": smt_res["compacted_mssmt"]["512"]["insert_update"]["us_per_op_mean"],
        "mssmt_compact_insert_us_n4096": smt_res["compacted_mssmt"]["4096"]["insert_update"]["us_per_op_mean"],
        "mssmt_compact_merge_us_n8": smt_res["compacted_mssmt"]["8"]["merge_disjoint_halves"]["us_per_op_mean"],
        "mssmt_compact_merge_us_n64": smt_res["compacted_mssmt"]["64"]["merge_disjoint_halves"]["us_per_op_mean"],
        "mssmt_compact_merge_us_n512": smt_res["compacted_mssmt"]["512"]["merge_disjoint_halves"]["us_per_op_mean"],
        "mssmt_compact_merge_us_n4096": smt_res["compacted_mssmt"]["4096"]["merge_disjoint_halves"]["us_per_op_mean"],
        "mssmt_compact_prefix_merge_us_n64": smt_res["compacted_mssmt"]["64"]["merge_prefix_disjoint_halves"]["us_per_op_mean"],
        "mssmt_compact_prefix_merge_us_n4096": smt_res["compacted_mssmt"]["4096"]["merge_prefix_disjoint_halves"]["us_per_op_mean"],
        "mssmt_compact_proof_extract_us_n64": smt_res["compacted_mssmt"]["64"]["extract_proof"]["us_per_op_mean"],
        "mssmt_compact_proof_verify_us_n64": smt_res["compacted_mssmt"]["64"]["verify_inclusion"]["us_per_op_mean"],
        "mssmt_compact_proof_wire_bytes_n64": smt_res["compacted_mssmt"]["64"]["extract_proof"]["avg_proof_wire_bytes"],
        "mssmt_compact_proof_wire_bytes_n4096": smt_res["compacted_mssmt"]["4096"]["extract_proof"]["avg_proof_wire_bytes"],
        "mssmt_exact_d144_verify_us": smt_res["exact_mssmt"]["D144"]["verify_proof"]["us_per_op_mean"],
        "mssmt_exact_d288_verify_us": smt_res["exact_mssmt"]["D288"]["verify_proof"]["us_per_op_mean"],
        "mssmt_exact_d144_compressed_wire_bytes": smt_res["exact_mssmt"]["D144"]["extract_proof"]["avg_compressed_wire_bytes"],
        "mssmt_exact_d288_compressed_wire_bytes": smt_res["exact_mssmt"]["D288"]["extract_proof"]["avg_compressed_wire_bytes"],
    }

    payload = {
        "metadata": {
            "schema_version": "1.0",
            "os": platform.system(),
            "arch": platform.machine(),
            "cpu_count": os.cpu_count(),
            "python_version": platform.python_version(),
            "openssl_version": ssl.OPENSSL_VERSION,
            "warmup_runs": warmup,
            "measured_runs": runs,
            "total_bench_wall_sec": round(time.perf_counter() - t_start, 3),
        },
        "calibration_summary": calibration_summary,
        "sha256_throughput": sha_res,
        "nar_serialization": nar_res,
        "mssmt_primitives": smt_res,
        "pwrite_scatter_gather": io_res,
    }

    out_path = _REPO_ROOT / "bench" / "results" / "microbench.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    return payload


if __name__ == "__main__":
    data = run_microbenchmarks()
    cs = data["calibration_summary"]
    meta = data["metadata"]
    print(f"Microbenchmarks complete in {meta['total_bench_wall_sec']}s ({meta['os']} {meta['arch']}, {meta['cpu_count']} CPUs)")
    for k, v in cs.items():
        print(f"  {k}: {v}")
