#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Hardware-calibrated discrete-event simulator for distributed NAR fleets.

Reads empirical host throughput measurements from `bench/results/microbench.json`
and simulates periodic NAR Orchestrator epoch dispatches over 100%-occupied
LLM feature-builder fleets (`00-libHEIV`, `a-openssh`, `b-openssl`, `c-ffmpeg`,
`d-glibc`, `e-llvm-core`, `f-rust-std`, `g-zlib`, scaling 4 -> 128 hosts).

Compares four protocol modes under identical paired random draws:
  1. Legacy-NAR               : full-archive gather + sequential serialize + sequential SHA-256
  2. Legacy-NAR-ParallelSer   : parallel shard serialization ablation (Lean Theorem 1A)
  3. NarSmt-Phase1-Bridge     : incremental MS-SMT + authenticated subtree delta + out-of-order pwrite +
                                honest sequential legacy narHash dual-commitment bridge
  4. NarSmt-Phase3-Native     : incremental MS-SMT + authenticated subtree delta + overlapped (⊕) merge
                                committing directly to (smtRoot, totalNarBytes)

Outputs:
  - bench/results/scale_sim.json
  - bench/results/scale_sweep.csv
  - bench/results/host_scaling.csv
  - bench/results/queue_cadence.csv
  - bench/results/kaldor_hicks_surplus.csv
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import random
import statistics
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any


ROOT_DIR = Path(__file__).resolve().parent.parent
RESULTS_DIR = ROOT_DIR / "bench" / "results"
DEFAULT_MICROBENCH = RESULTS_DIR / "microbench.json"
DEFAULT_OUTPUT_JSON = RESULTS_DIR / "scale_sim.json"

MODES = [
    "Legacy-NAR",
    "Legacy-NAR-ParallelSer",
    "NarSmt-Phase1-Bridge",
    "NarSmt-Phase3-Native",
]

NAMED_FLEET_PREFIX = [
    "00-libHEIV",
    "a-openssh",
    "b-openssl",
    "c-ffmpeg",
    "d-glibc",
    "e-llvm-core",
    "f-rust-std",
    "g-zlib",
]

# Scale sweep sizes: 8 KB .. 50 GB (small sizes explicitly locate break-even crossover)
SCALE_SIZES: list[tuple[str, int]] = [
    ("8 KB", 8 * 1024),
    ("64 KB", 64 * 1024),
    ("512 KB", 512 * 1024),
    ("1 MB", 1 * 1024 * 1024),
    ("10 MB", 10 * 1024 * 1024),
    ("100 MB", 100 * 1024 * 1024),
    ("1 GB", 1 * 1024 * 1024 * 1024),
    ("10 GB", 10 * 1024 * 1024 * 1024),
    ("50 GB", 50 * 1024 * 1024 * 1024),
]

HOST_COUNTS = [4, 8, 16, 32, 64, 128]
CHURN_RATES = [0.02, 0.10, 0.25, 0.50, 1.00]
STRAGGLER_REGIMES = ["symmetric", "pareto_heavy_tail", "adversarial_lex_first"]


@dataclass(frozen=True)
class NetworkProfile:
    key: str
    label: str
    bandwidth_gbps: float
    bandwidth_mb_s: float  # exact decimal MB/s = bandwidth_gbps * 125.0
    rtt_ms: float


NETWORK_PROFILES: list[NetworkProfile] = [
    NetworkProfile("datacenter", "Datacenter (10 Gbps / 0.5 ms)", 10.0, 1250.0, 0.5),
    NetworkProfile("cross_region_wan", "Cross-Region WAN (1 Gbps / 45 ms)", 1.0, 125.0, 45.0),
    NetworkProfile("global_federated", "Global Federated (100 Mbps / 120 ms)", 0.1, 12.5, 120.0),
]
NETWORK_BY_KEY = {p.key: p for p in NETWORK_PROFILES}


@dataclass(frozen=True)
class CalibratedHardware:
    sha256_mb_s: float
    sha256_parallel_mb_s: float
    sha256_parallel_workers: int
    nar_ser_mb_s: float
    nar_ser_small_mb_s: float
    pwrite_mb_s: float
    pwrite_fsync_mb_s: float
    mssmt_branch_hash_us: float
    mssmt_insert_us_n64: float
    mssmt_insert_us_n4096: float
    mssmt_prefix_merge_us_n64: float
    mssmt_prefix_merge_us_n4096: float
    mssmt_proof_extract_us_n64: float
    mssmt_proof_verify_us_n64: float
    mssmt_proof_wire_bytes_n64: float
    mssmt_proof_wire_bytes_n4096: float
    source_file: str
    raw_hardware: dict[str, Any]

    def insert_us(self, total_entries: int) -> float:
        """Log-linear interpolation of empirical compacted MS-SMT insert cost (µs)."""
        log_n = math.log2(max(8, total_entries))
        # Anchor points: log2(64)=6, log2(4096)=12
        slope = (self.mssmt_insert_us_n4096 - self.mssmt_insert_us_n64) / 6.0
        return max(1.0, self.mssmt_insert_us_n64 + slope * (log_n - 6.0))

    def prefix_merge_us(self, total_entries: int) -> float:
        """Log-linear interpolation of empirical prefix-disjoint MS-SMT merge cost (µs)."""
        log_n = math.log2(max(8, total_entries))
        slope = (self.mssmt_prefix_merge_us_n4096 - self.mssmt_prefix_merge_us_n64) / 6.0
        return max(1.0, self.mssmt_prefix_merge_us_n64 + slope * (log_n - 6.0))

    def proof_wire_bytes(self, total_entries: int) -> float:
        """Log-linear interpolation of empirical compressed MS-SMT proof wire size (bytes)."""
        log_n = math.log2(max(8, total_entries))
        slope = (self.mssmt_proof_wire_bytes_n4096 - self.mssmt_proof_wire_bytes_n64) / 6.0
        return max(120.0, self.mssmt_proof_wire_bytes_n64 + slope * (log_n - 6.0))

    def proof_extract_us(self, total_entries: int) -> float:
        scale = math.log2(max(8, total_entries)) / 6.0
        return self.mssmt_proof_extract_us_n64 * max(0.5, scale)

    def proof_verify_us(self, total_entries: int) -> float:
        scale = math.log2(max(8, total_entries)) / 6.0
        return self.mssmt_proof_verify_us_n64 * max(0.5, scale)


def load_calibrated_hardware(path: Path) -> CalibratedHardware:
    """Load real empirical host calibration parameters from microbench.json."""
    if not path.exists():
        raise FileNotFoundError(
            f"Missing calibration file {path}. Run `python3 bench/microbench.py` first."
        )
    data = json.loads(path.read_text(encoding="utf-8"))
    cs = data["calibration_summary"]
    meta = data.get("metadata", {})
    safe_hw = {
        k: v
        for k, v in meta.items()
        if not any(tok in k.lower() for tok in ("user", "host", "path", "home", "dir"))
    }
    return CalibratedHardware(
        sha256_mb_s=float(cs["sha256_single_core_mb_s"]),
        sha256_parallel_mb_s=float(cs.get("sha256_parallel_aggregate_mb_s", cs["sha256_single_core_mb_s"])),
        sha256_parallel_workers=int(cs.get("sha256_parallel_workers", 1)),
        nar_ser_mb_s=float(cs["nar_serialize_mixed_mb_s"]),
        nar_ser_small_mb_s=float(cs.get("nar_serialize_small_mb_s", cs["nar_serialize_mixed_mb_s"])),
        pwrite_mb_s=float(cs["pwrite_buffered_64mb_mb_s"]),
        pwrite_fsync_mb_s=float(cs.get("pwrite_fsync_64mb_mb_s", cs["pwrite_buffered_64mb_mb_s"])),
        mssmt_branch_hash_us=float(cs["mssmt_branch_hash_us"]),
        mssmt_insert_us_n64=float(cs["mssmt_compact_insert_us_n64"]),
        mssmt_insert_us_n4096=float(cs["mssmt_compact_insert_us_n4096"]),
        mssmt_prefix_merge_us_n64=float(cs["mssmt_compact_prefix_merge_us_n64"]),
        mssmt_prefix_merge_us_n4096=float(cs["mssmt_compact_prefix_merge_us_n4096"]),
        mssmt_proof_extract_us_n64=float(cs["mssmt_compact_proof_extract_us_n64"]),
        mssmt_proof_verify_us_n64=float(cs["mssmt_compact_proof_verify_us_n64"]),
        mssmt_proof_wire_bytes_n64=float(cs["mssmt_compact_proof_wire_bytes_n64"]),
        mssmt_proof_wire_bytes_n4096=float(cs["mssmt_compact_proof_wire_bytes_n4096"]),
        source_file="bench/results/microbench.json",
        raw_hardware=safe_hw,
    )


def percentile(xs: list[float], p: float) -> float:
    if not xs:
        return 0.0
    s = sorted(xs)
    if len(s) == 1:
        return s[0]
    idx = (len(s) - 1) * (p / 100.0)
    lo = int(math.floor(idx))
    hi = min(len(s) - 1, lo + 1)
    frac = idx - lo
    return s[lo] + frac * (s[hi] - s[lo])


def summarize_samples(xs: list[float]) -> dict[str, float]:
    n = len(xs)
    mean_v = statistics.fmean(xs) if n else 0.0
    stdev_v = statistics.stdev(xs) if n > 1 else 0.0
    ci95 = 1.96 * stdev_v / math.sqrt(n) if n > 1 else 0.0
    return {
        "mean": round(mean_v, 4),
        "p50": round(percentile(xs, 50.0), 4),
        "p95": round(percentile(xs, 95.0), 4),
        "p99": round(percentile(xs, 99.0), 4),
        "ci95": round(ci95, 4),
        "min": round(min(xs), 4) if n else 0.0,
        "max": round(max(xs), 4) if n else 0.0,
    }


def sample_build_waits_ms(
    num_hosts: int,
    regime: str,
    base_compile_ms: float,
    rng: random.Random,
) -> list[float]:
    """Sample per-host in-flight LLM build checkpoint completion delays (ms).

    Host indices 0..num_hosts-1 are ordered lexicographically (0 = 00-libHEIV,
    1 = a-openssh, ...). Under `adversarial_lex_first`, host 0 experiences a
    heavy compilation spike while hosts 1..H-1 finish near nominal latency.
    """
    if base_compile_ms <= 0.0:
        return [0.0] * num_hosts

    if regime == "symmetric":
        # Mild log-normal jitter around base_compile_ms (CV ~ 0.25)
        sigma = 0.24
        mu = math.log(base_compile_ms) - 0.5 * sigma * sigma
        return [max(0.01, rng.lognormvariate(mu, sigma)) for _ in range(num_hosts)]

    if regime == "pareto_heavy_tail":
        # Bounded Lomax/Pareto tail (alpha = 1.7, capped at 12x base) modeling C++/LLVM spikes
        alpha = 1.7
        waits: list[float] = []
        for _ in range(num_hosts):
            u = max(1e-6, rng.random())
            factor = min(12.0, (u ** (-1.0 / alpha)))
            waits.append(base_compile_ms * (0.45 + 0.55 * factor))
        return waits

    if regime == "adversarial_lex_first":
        # Lex-minimal host 0 (00-libHEIV / a-openssh) suffers a 6x-10x heavy build spike;
        # all remaining H-1 hosts finish quickly around base_compile_ms.
        sigma = 0.20
        mu = math.log(base_compile_ms) - 0.5 * sigma * sigma
        waits = [max(0.01, rng.lognormvariate(mu, sigma)) for _ in range(num_hosts)]
        spike = rng.uniform(6.0, 10.0) * base_compile_ms
        waits[0] = max(waits) + spike
        return waits

    raise ValueError(f"Unknown straggler regime: {regime}")


def estimate_entry_counts(archive_bytes: int, num_hosts: int) -> tuple[int, int]:
    """Return (total_entries, effective_compacted_tree_depth) for an archive size."""
    # Realistic Nix closure: ~32 KiB average entry above 1 MiB, finer granularity below
    if archive_bytes <= 64 * 1024:
        avg_entry = 2048
    elif archive_bytes <= 1024 * 1024:
        avg_entry = 16 * 1024
    else:
        avg_entry = 32 * 1024
    total_entries = max(num_hosts, min(65536, int(round(archive_bytes / avg_entry))))
    # Path-compacted radix MS-SMT depth scales as ceil(log2(M)) + 2 (DESIGN.md §4.2)
    depth_eff = max(4, math.ceil(math.log2(max(2, total_entries))) + 2)
    return total_entries, depth_eff


def _schedule_nic_fifo(
    ready_times_ms: list[float],
    payload_bytes: list[int],
    bandwidth_gbps: float,
    rtt_ms: float,
) -> list[float]:
    """Discrete-event FIFO scheduling across the orchestrator's shared ingress NIC.

    Uses exact SI Gbps-to-bytes/ms conversion: `1 Gbps = 1e9 bits/s = 125_000 bytes/ms`.
    Each host begins transmitting at `max(ready_time_i, nic_free_time)` and
    finishes arriving after `payload_bytes_i / bytes_per_ms + 0.5 * rtt_ms`.
    """
    bytes_per_ms = bandwidth_gbps * 125_000.0
    order = sorted(range(len(ready_times_ms)), key=lambda i: (ready_times_ms[i], i))
    arrivals = [0.0] * len(ready_times_ms)
    nic_free = 0.0
    for idx in order:
        start = max(ready_times_ms[idx], nic_free)
        tx_ms = payload_bytes[idx] / bytes_per_ms if payload_bytes[idx] > 0 else 0.0
        nic_free = start + tx_ms
        # Propagation delay (half-RTT one-way for push response)
        arrivals[idx] = nic_free + 0.5 * rtt_ms
    return arrivals


def simulate_epoch_trial(
    archive_bytes: int,
    num_hosts: int,
    churn_rate: float,
    net: NetworkProfile,
    regime: str,
    hw: CalibratedHardware,
    rng: random.Random,
    base_compile_ms: float,
    extra_sync_rtt_ms: float = 0.0,
) -> dict[str, dict[str, float]]:
    """Simulate one paired epoch across all 4 protocol modes using common random numbers.

    Default `extra_sync_rtt_ms = 0.0` models piggybacked epoch-diff dispatch (matching
    `fleet_bench.py`, where the orchestrator piggybacks prior root/host digests on
    `EPOCH_REQ`). Setting `extra_sync_rtt_ms = net.rtt_ms` models stateless 1-RTT
    `SyncRoots`/`DiffSubtree` negotiation uniformly across ALL churn rates (no 100% cliff).
    """
    mb_factor = 1024.0 * 1024.0
    sha_ms_per_byte = 1000.0 / (hw.sha256_mb_s * mb_factor)
    sha_par_ms_per_byte = 1000.0 / (hw.sha256_parallel_mb_s * mb_factor)
    ser_rate_mb_s = hw.nar_ser_small_mb_s if archive_bytes <= 1024 * 1024 else hw.nar_ser_mb_s
    ser_ms_per_byte = 1000.0 / (ser_rate_mb_s * mb_factor)
    pwrite_ms_per_byte = 1000.0 / (hw.pwrite_mb_s * mb_factor)

    total_entries, depth_eff = estimate_entry_counts(archive_bytes, num_hosts)
    ms_per_insert = hw.insert_us(total_entries) / 1000.0
    ms_per_branch = hw.mssmt_branch_hash_us / 1000.0
    ms_per_merge = hw.prefix_merge_us(total_entries) / 1000.0
    ms_per_extract = hw.proof_extract_us(total_entries) / 1000.0
    ms_per_verify = hw.proof_verify_us(total_entries) / 1000.0

    # Empirically measured compacted MS-SMT proof wire size from microbench.json
    proof_bytes_per_entry = int(round(hw.proof_wire_bytes(total_entries)))
    narinfo_shadow_bytes = 128

    shard_bytes_base = archive_bytes // num_hosts
    shard_bytes = [shard_bytes_base] * num_hosts
    shard_bytes[0] += archive_bytes - shard_bytes_base * num_hosts

    # Assign dirty bytes & dirty entries per host conserving exact total dirty payload
    dirty_bytes = [0] * num_hosts
    dirty_entries = [0] * num_hosts
    total_dirty_entries = max(1, int(round(churn_rate * total_entries)))

    if churn_rate >= 1.0:
        dirty_bytes = list(shard_bytes)
        base_e = total_entries // num_hosts
        dirty_entries = [base_e] * num_hosts
        dirty_entries[0] += total_entries - base_e * num_hosts
    elif churn_rate * num_hosts >= 1.0:
        # Every 100%-occupied LLM host mutates `churn_rate` fraction of its shard
        for i in range(num_hosts):
            dirty_bytes[i] = max(1, int(round(shard_bytes[i] * churn_rate)))
            dirty_entries[i] = max(1, int(round((total_entries / num_hosts) * churn_rate)))
    else:
        # Sparse low churn: subset of hosts dirty (always including host 0 in adversarial mode)
        n_dirty_hosts = max(1, int(round(churn_rate * num_hosts)))
        if regime == "adversarial_lex_first":
            dirty_idxs = [0] + rng.sample(range(1, num_hosts), min(num_hosts - 1, n_dirty_hosts - 1))
        else:
            dirty_idxs = rng.sample(range(num_hosts), n_dirty_hosts)
        per_dirty_bytes = max(1, int(round((archive_bytes * churn_rate) / len(dirty_idxs))))
        per_dirty_entries = max(1, int(round(total_dirty_entries / len(dirty_idxs))))
        for idx in dirty_idxs:
            dirty_bytes[idx] = min(shard_bytes[idx], per_dirty_bytes)
            dirty_entries[idx] = per_dirty_entries

    waits_ms = sample_build_waits_ms(num_hosts, regime, base_compile_ms, rng)
    t_straggler = max(waits_ms)

    # Dispatch trigger from orchestrator takes half-RTT to reach all builders
    dispatch_one_way_ms = 0.5 * net.rtt_ms
    host_done_build = [dispatch_one_way_ms + w for w in waits_ms]
    t_straggler_abs = max(host_done_build)

    # ------------------------------------------------------------------
    # Mode 1: Legacy-NAR (gather all -> sequential serialize -> sequential SHA-256)
    # ------------------------------------------------------------------
    leg_arr = _schedule_nic_fifo(host_done_build, shard_bytes, net.bandwidth_gbps, net.rtt_ms)
    leg_gather_done = max(leg_arr)
    leg_ser_ms = archive_bytes * ser_ms_per_byte
    leg_hash_ms = archive_bytes * sha_ms_per_byte
    leg_total_ms = leg_gather_done + leg_ser_ms + leg_hash_ms
    leg_post_straggler_ms = max(0.0, leg_total_ms - t_straggler_abs)
    # Legacy NAR cannot emit verified bytes until full sequential narHash completes
    leg_ttfvb_ms = leg_total_ms
    leg_verified_before_straggler = 0.0
    leg_net_bytes = float(archive_bytes)
    # Per-host average CPU tax on builders (in legacy gather, builders pack/read full shard)
    leg_builder_cpu_tax_ms = archive_bytes * ser_ms_per_byte

    # ------------------------------------------------------------------
    # Mode 2: Legacy-NAR-ParallelSer (parallel shard ser, sequential lex-ordered SHA-256)
    # ------------------------------------------------------------------
    pser_ready = [host_done_build[i] + shard_bytes[i] * ser_ms_per_byte for i in range(num_hosts)]
    pser_arr = _schedule_nic_fifo(pser_ready, shard_bytes, net.bandwidth_gbps, net.rtt_ms)
    # Strict lexicographic streaming SHA-256 recurrence: Head-of-Line blocked by lex index i
    hash_clock = 0.0
    for i in range(num_hosts):
        hash_clock = max(hash_clock, pser_arr[i]) + shard_bytes[i] * sha_ms_per_byte
    pser_total_ms = hash_clock
    pser_post_straggler_ms = max(0.0, pser_total_ms - t_straggler_abs)
    pser_ttfvb_ms = pser_total_ms
    pser_verified_before_straggler = 0.0
    pser_net_bytes = float(archive_bytes)
    pser_builder_cpu_tax_ms = archive_bytes * ser_ms_per_byte

    # ------------------------------------------------------------------
    # Shared builder-side prep & authenticated subtree delta transfer for MS-SMT modes
    # ------------------------------------------------------------------
    # Uniform sync RTT (0.0 for piggybacked epoch-diff dispatch; net.rtt_ms for cold stateless)
    smt_ready = [0.0] * num_hosts
    smt_wire_bytes = [0] * num_hosts
    smt_builder_cpu_ms = 0.0
    smt_proof_overhead_bytes = narinfo_shadow_bytes

    for i in range(num_hosts):
        k_i = dirty_entries[i]
        b_i = dirty_bytes[i]
        if b_i > 0:
            ser_i = b_i * ser_ms_per_byte
            # Leaf hashing streams over dirty bytes + empirical compacted MS-SMT insert & proof extract
            leaf_stream_i = b_i * sha_ms_per_byte
            insert_i = k_i * ms_per_insert
            extract_i = k_i * ms_per_extract
            local_prep_i = ser_i + leaf_stream_i + insert_i + extract_i
            smt_builder_cpu_ms += local_prep_i
            # Continuous batch-multiproof frontier across ALL churn rates (no 100% cliff):
            # one host-prefix inclusion path + 40 B sibling commitment per additional dirty entry.
            proof_i = min(
                k_i * proof_bytes_per_entry,
                proof_bytes_per_entry + max(0, k_i - 1) * 40,
            )
            smt_proof_overhead_bytes += proof_i + 64
            smt_wire_bytes[i] = b_i + proof_i + 64
            smt_ready[i] = host_done_build[i] + extra_sync_rtt_ms + local_prep_i
        else:
            # Unchanged host sends only a 64-byte root/weight summary
            smt_proof_overhead_bytes += 64
            smt_wire_bytes[i] = 64
            smt_ready[i] = host_done_build[i] + extra_sync_rtt_ms

    smt_arr = _schedule_nic_fifo(smt_ready, smt_wire_bytes, net.bandwidth_gbps, net.rtt_ms)

    # Arrival-ordered opportunistic verify + associative/commutative (⊕) merge
    arrival_order = sorted(range(num_hosts), key=lambda i: (smt_arr[i], i))

    # ------------------------------------------------------------------
    # Mode 3: NarSmt-Phase1-Bridge (opportunistic verify + merge + pwrite + honest legacy narHash)
    # ------------------------------------------------------------------
    orch_clock_p1 = 0.0
    p1_verified_time = [0.0] * num_hosts
    p1_written_time = [0.0] * num_hosts
    for rank, idx in enumerate(arrival_order):
        k_i = dirty_entries[idx]
        b_i = dirty_bytes[idx]
        # Leaf hashes are independent across entries -> parallelizable across orchestrator cores
        verify_i = (b_i * sha_par_ms_per_byte + k_i * ms_per_verify) if b_i > 0 else 0.0
        merge_i = (ms_per_merge + depth_eff * ms_per_branch) if rank > 0 else 0.0
        pwrite_i = b_i * pwrite_ms_per_byte
        start_v = max(orch_clock_p1, smt_arr[idx])
        t_ver = start_v + verify_i + merge_i
        t_wr = t_ver + pwrite_i
        orch_clock_p1 = t_wr
        p1_verified_time[idx] = t_ver
        p1_written_time[idx] = t_wr

    # Honest legacy narHash pass: must stream SHA-256 in strict lex order 0..H-1 once each shard is in place
    p1_hash_clock = 0.0
    for i in range(num_hosts):
        p1_hash_clock = max(p1_hash_clock, p1_written_time[i]) + shard_bytes[i] * sha_ms_per_byte
    p1_total_ms = p1_hash_clock
    p1_post_straggler_ms = max(0.0, p1_total_ms - t_straggler_abs)
    # First verified byte is available as soon as the fastest arriving dirty host passes MS-SMT verification
    dirty_ver_times = [p1_verified_time[i] for i in range(num_hosts) if dirty_bytes[i] > 0]
    p1_ttfvb_ms = min(dirty_ver_times) if dirty_ver_times else min(p1_verified_time)
    p1_verified_before_straggler = float(
        sum(shard_bytes[i] for i in range(num_hosts) if p1_verified_time[i] < t_straggler_abs)
    )
    p1_net_bytes = float(sum(smt_wire_bytes) + narinfo_shadow_bytes)

    # ------------------------------------------------------------------
    # Mode 4: NarSmt-Phase3-Native (opportunistic verify + overlapped (⊕) merge, ZERO serial narHash)
    # ------------------------------------------------------------------
    orch_clock_p3 = 0.0
    p3_merged_time = [0.0] * num_hosts
    for rank, idx in enumerate(arrival_order):
        k_i = dirty_entries[idx]
        b_i = dirty_bytes[idx]
        # Native commit verifies incoming shard delta leaf hashes in parallel + O(D) proof, merges subtree (⊕)
        verify_i = (b_i * sha_par_ms_per_byte + k_i * ms_per_verify) if b_i > 0 else 0.0
        merge_i = (ms_per_merge + depth_eff * ms_per_branch) if rank > 0 else 0.0
        start_m = max(orch_clock_p3, smt_arr[idx])
        t_m = start_m + verify_i + merge_i
        orch_clock_p3 = t_m
        p3_merged_time[idx] = t_m

    # Final O(1) root commitment write (32B rootHash + 8B sumWeight)
    p3_total_ms = max(p3_merged_time) + ms_per_branch
    p3_post_straggler_ms = max(0.0, p3_total_ms - t_straggler_abs)
    dirty_m_times = [p3_merged_time[i] for i in range(num_hosts) if dirty_bytes[i] > 0]
    p3_ttfvb_ms = min(dirty_m_times) if dirty_m_times else min(p3_merged_time)
    p3_verified_before_straggler = float(
        sum(shard_bytes[i] for i in range(num_hosts) if p3_merged_time[i] < t_straggler_abs)
    )
    p3_net_bytes = p1_net_bytes

    return {
        "Legacy-NAR": {
            "total_ms": leg_total_ms,
            "post_straggler_ms": leg_post_straggler_ms,
            "ttfvb_ms": leg_ttfvb_ms,
            "verified_before_straggler_frac": leg_verified_before_straggler / archive_bytes,
            "network_bytes": leg_net_bytes,
            "builder_cpu_tax_ms": leg_builder_cpu_tax_ms,
            "metadata_overhead_bytes": 0.0,
        },
        "Legacy-NAR-ParallelSer": {
            "total_ms": pser_total_ms,
            "post_straggler_ms": pser_post_straggler_ms,
            "ttfvb_ms": pser_ttfvb_ms,
            "verified_before_straggler_frac": pser_verified_before_straggler / archive_bytes,
            "network_bytes": pser_net_bytes,
            "builder_cpu_tax_ms": pser_builder_cpu_tax_ms,
            "metadata_overhead_bytes": 0.0,
        },
        "NarSmt-Phase1-Bridge": {
            "total_ms": p1_total_ms,
            "post_straggler_ms": p1_post_straggler_ms,
            "ttfvb_ms": p1_ttfvb_ms,
            "verified_before_straggler_frac": p1_verified_before_straggler / archive_bytes,
            "network_bytes": p1_net_bytes,
            "builder_cpu_tax_ms": smt_builder_cpu_ms,
            "metadata_overhead_bytes": float(smt_proof_overhead_bytes),
        },
        "NarSmt-Phase3-Native": {
            "total_ms": p3_total_ms,
            "post_straggler_ms": p3_post_straggler_ms,
            "ttfvb_ms": p3_ttfvb_ms,
            "verified_before_straggler_frac": p3_verified_before_straggler / archive_bytes,
            "network_bytes": p3_net_bytes,
            "builder_cpu_tax_ms": smt_builder_cpu_ms,
            "metadata_overhead_bytes": float(smt_proof_overhead_bytes),
        },
    }


def run_cell(
    archive_bytes: int,
    num_hosts: int,
    churn_rate: float,
    net: NetworkProfile,
    regime: str,
    hw: CalibratedHardware,
    trials: int,
    seed: int,
    base_compile_ms: float,
    extra_sync_rtt_ms: float = 0.0,
) -> dict[str, Any]:
    rng = random.Random(seed)
    per_mode: dict[str, dict[str, list[float]]] = {
        m: {
            "total_ms": [],
            "post_straggler_ms": [],
            "ttfvb_ms": [],
            "verified_before_straggler_frac": [],
            "network_bytes": [],
            "builder_cpu_tax_ms": [],
            "metadata_overhead_bytes": [],
        }
        for m in MODES
    }
    for _ in range(trials):
        res = simulate_epoch_trial(
            archive_bytes=archive_bytes,
            num_hosts=num_hosts,
            churn_rate=churn_rate,
            net=net,
            regime=regime,
            hw=hw,
            rng=rng,
            base_compile_ms=base_compile_ms,
            extra_sync_rtt_ms=extra_sync_rtt_ms,
        )
        for m in MODES:
            for k, v in res[m].items():
                per_mode[m][k].append(v)

    summary: dict[str, Any] = {}
    for m in MODES:
        summary[m] = {
            "total_ms": summarize_samples(per_mode[m]["total_ms"]),
            "post_straggler_ms": summarize_samples(per_mode[m]["post_straggler_ms"]),
            "ttfvb_ms": summarize_samples(per_mode[m]["ttfvb_ms"]),
            "verified_before_straggler_frac": round(
                statistics.fmean(per_mode[m]["verified_before_straggler_frac"]), 4
            ),
            "network_bytes": round(statistics.fmean(per_mode[m]["network_bytes"]), 1),
            "builder_cpu_tax_ms": round(statistics.fmean(per_mode[m]["builder_cpu_tax_ms"]), 4),
            "metadata_overhead_bytes": round(
                statistics.fmean(per_mode[m]["metadata_overhead_bytes"]), 1
            ),
        }
    return summary


def find_breakeven_bytes(
    num_hosts: int,
    churn_rate: float,
    net: NetworkProfile,
    hw: CalibratedHardware,
    mode_candidate: str = "NarSmt-Phase3-Native",
    extra_sync_rtt_ms: float = 0.0,
) -> dict[str, Any]:
    """Locate the exact break-even archive size (via log-space bisection) where
    `mode_candidate` crosses below `Legacy-NAR` under zero artificial build wait
    (pure protocol latency comparison)."""

    def diff_ms(size_bytes: int) -> float:
        cell = run_cell(
            archive_bytes=size_bytes,
            num_hosts=num_hosts,
            churn_rate=churn_rate,
            net=net,
            regime="symmetric",
            hw=hw,
            trials=5,
            seed=777,
            base_compile_ms=0.0,
            extra_sync_rtt_ms=extra_sync_rtt_ms,
        )
        return cell[mode_candidate]["total_ms"]["mean"] - cell["Legacy-NAR"]["total_ms"]["mean"]

    lo_b = 4 * 1024
    hi_b = 512 * 1024 * 1024
    d_lo = diff_ms(lo_b)
    d_hi = diff_ms(hi_b)

    if d_lo <= 0.0:
        return {
            "network": net.key,
            "churn_rate": churn_rate,
            "num_hosts": num_hosts,
            "mode": mode_candidate,
            "extra_sync_rtt_ms": extra_sync_rtt_ms,
            "breakeven_bytes": lo_b,
            "breakeven_kb": round(lo_b / 1024.0, 2),
            "legacy_wins_at_8kb": False,
        }
    if d_hi > 0.0:
        return {
            "network": net.key,
            "churn_rate": churn_rate,
            "num_hosts": num_hosts,
            "mode": mode_candidate,
            "extra_sync_rtt_ms": extra_sync_rtt_ms,
            "breakeven_bytes": None,
            "breakeven_kb": None,
            "legacy_wins_at_8kb": True,
        }

    lo_log = math.log(lo_b)
    hi_log = math.log(hi_b)
    for _ in range(22):
        mid_log = 0.5 * (lo_log + hi_log)
        mid_b = int(round(math.exp(mid_log)))
        if diff_ms(mid_b) > 0.0:
            lo_log = mid_log
        else:
            hi_log = mid_log

    cross_b = int(round(math.exp(0.5 * (lo_log + hi_log))))
    return {
        "network": net.key,
        "churn_rate": churn_rate,
        "num_hosts": num_hosts,
        "mode": mode_candidate,
        "extra_sync_rtt_ms": extra_sync_rtt_ms,
        "breakeven_bytes": cross_b,
        "breakeven_kb": round(cross_b / 1024.0, 2),
        "legacy_wins_at_8kb": diff_ms(8 * 1024) > 0.0,
    }


def simulate_queue_cadence(
    archive_bytes: int,
    num_hosts: int,
    churn_rate: float,
    net: NetworkProfile,
    regime: str,
    hw: CalibratedHardware,
    periods_ms: list[float],
    num_epochs: int = 40,
    seed: int = 2026,
    base_compile_ms: float = 25.0,
) -> dict[str, Any]:
    """Run true multi-epoch FIFO discrete-event queueing simulations across dispatch
    periods `ΔT_epoch`, directly measuring utilization `ρ`, backlog blow-up, and
    deadline miss rates (empirical counterpart to Lean `queue_stability_separation`)."""
    rng = random.Random(seed)
    # Pre-sample paired epoch service times for the exact same sequence of `num_epochs`
    service_series: dict[str, list[float]] = {m: [] for m in MODES}
    for _ in range(num_epochs):
        trial = simulate_epoch_trial(
            archive_bytes=archive_bytes,
            num_hosts=num_hosts,
            churn_rate=churn_rate,
            net=net,
            regime=regime,
            hw=hw,
            rng=rng,
            base_compile_ms=base_compile_ms,
        )
        for m in MODES:
            service_series[m].append(trial[m]["total_ms"])

    cadence_rows: list[dict[str, Any]] = []
    trajectories: dict[str, dict[str, list[float]]] = {}

    for period in periods_ms:
        period_key = f"{period:.0f}"
        trajectories[period_key] = {}
        for m in MODES:
            s_times = service_series[m]
            mean_s = statistics.fmean(s_times)
            rho = mean_s / period
            finish_prev = 0.0
            waits: list[float] = []
            queue_depths: list[int] = []
            misses = 0
            # Track completion times to count active/queued epochs at each arrival
            completions: list[float] = []
            for e, svc in enumerate(s_times):
                arrival = e * period
                start = max(arrival, finish_prev)
                wait = start - arrival
                finish = start + svc
                finish_prev = finish
                waits.append(wait)
                if finish - arrival > period:
                    misses += 1
                # Pending dispatches already in system when epoch `e` arrives
                pending = sum(1 for c in completions if c > arrival)
                queue_depths.append(pending)
                completions.append(finish)

            trajectories[period_key][m] = [round(w, 2) for w in waits]
            cadence_rows.append(
                {
                    "period_ms": round(period, 2),
                    "mode": m,
                    "mean_service_ms": round(mean_s, 3),
                    "utilization_rho": round(rho, 4),
                    "stable": rho < 1.0,
                    "mean_backlog_ms": round(statistics.fmean(waits), 3),
                    "final_backlog_ms": round(waits[-1], 3),
                    "max_backlog_ms": round(max(waits), 3),
                    "max_queue_depth": max(queue_depths),
                    "deadline_miss_rate": round(misses / num_epochs, 4),
                }
            )

    return {
        "scenario": {
            "archive_bytes": archive_bytes,
            "num_hosts": num_hosts,
            "churn_rate": churn_rate,
            "network": net.key,
            "regime": regime,
            "num_epochs": num_epochs,
        },
        "periods_ms": periods_ms,
        "rows": cadence_rows,
        "trajectories_wait_ms": trajectories,
    }


def compute_kaldor_hicks_empirical(
    scale_rows: list[dict[str, Any]],
    epochs_per_day: int = 288,  # 1 snapshot every 5 minutes
    egress_usd_per_gb: float = 0.05,
    llm_builder_usd_per_core_hr: float = 0.15,
    maintainer_amortized_usd_per_day: float = 5.0,
) -> list[dict[str, Any]]:
    """Compute empirical Kaldor-Hicks stakeholder surplus (directly paralleling
    `NarDistributed/KaldorHicks.lean`) across scales for Cross-Region WAN @ 10% churn."""
    kh_rows: list[dict[str, Any]] = []
    # Group by archive_size_label for cross_region_wan, churn=0.10
    by_size: dict[str, dict[str, dict[str, Any]]] = {}
    for row in scale_rows:
        if row["network"] == "cross_region_wan" and abs(row["churn_rate"] - 0.10) < 1e-9:
            by_size.setdefault(row["size_label"], {})[row["mode"]] = row

    for size_label, size_bytes in SCALE_SIZES:
        group = by_size.get(size_label)
        if not group:
            continue
        leg = group["Legacy-NAR"]
        p1 = group["NarSmt-Phase1-Bridge"]
        p3 = group["NarSmt-Phase3-Native"]

        # Unbiased signed daily deltas comparing NarSmt-Phase3-Native vs Legacy-NAR
        # (no max(0, ...) clamping: negative values honestly show MS-SMT overhead exceeding savings)
        cpu_ms_saved_epoch = leg["builder_cpu_tax_ms"] - p3["builder_cpu_tax_ms"]
        llm_core_hours_saved_day = (cpu_ms_saved_epoch * epochs_per_day) / 3_600_000.0
        bytes_saved_epoch = leg["network_bytes"] - p3["network_bytes"]
        egress_gb_saved_day = (bytes_saved_epoch * epochs_per_day) / (1024.0 ** 3)
        latency_saved_pct = (
            100.0 * (leg["total_ms_mean"] - p3["total_ms_mean"]) / leg["total_ms_mean"]
            if leg["total_ms_mean"] > 0
            else 0.0
        )
        p1_latency_saved_pct = (
            100.0 * (leg["total_ms_mean"] - p1["total_ms_mean"]) / leg["total_ms_mean"]
            if leg["total_ms_mean"] > 0
            else 0.0
        )

        # Stakeholder daily utility deltas (USD-equivalent/day)
        delta_legacy_usd = 0.0  # Zero-breaking Phase 1 additive extension: ΔU_legacy = 0
        delta_builders_usd = llm_core_hours_saved_day * llm_builder_usd_per_core_hr
        delta_caches_usd = egress_gb_saved_day * egress_usd_per_gb
        # P2P / edge substituters experience signed egress delta proportional to delta sync
        delta_p2p_usd = egress_gb_saved_day * 0.5 * egress_usd_per_gb
        # Explicit MS-SMT proof/index storage cost on caches (wire overhead is already inside network_bytes)
        meta_gb_day = (p3["metadata_overhead_bytes"] * epochs_per_day) / (1024.0 ** 3)
        metadata_storage_cost_usd_day = meta_gb_day * egress_usd_per_gb
        delta_caches_net = delta_caches_usd - metadata_storage_cost_usd_day
        delta_maintainers_usd = -maintainer_amortized_usd_per_day

        net_welfare_usd = (
            delta_legacy_usd
            + delta_builders_usd
            + delta_caches_net
            + delta_p2p_usd
            + delta_maintainers_usd
        )
        kh_rows.append(
            {
                "size_label": size_label,
                "archive_bytes": size_bytes,
                "epochs_per_day": epochs_per_day,
                "legacy_total_ms": leg["total_ms_mean"],
                "phase1_total_ms": p1["total_ms_mean"],
                "phase3_total_ms": p3["total_ms_mean"],
                "phase1_latency_saved_pct": round(p1_latency_saved_pct, 2),
                "phase3_latency_saved_pct": round(latency_saved_pct, 2),
                "llm_core_hours_saved_per_day": round(llm_core_hours_saved_day, 6),
                "egress_gb_saved_per_day": round(egress_gb_saved_day, 6),
                "metadata_overhead_bytes_per_epoch": p3["metadata_overhead_bytes"],
                "delta_legacy_usd_day": round(delta_legacy_usd, 6),
                "delta_builders_usd_day": round(delta_builders_usd, 6),
                "delta_caches_usd_day": round(delta_caches_net, 6),
                "delta_p2p_usd_day": round(delta_p2p_usd, 6),
                "delta_maintainers_usd_day": round(delta_maintainers_usd, 6),
                "kaldor_hicks_net_usd_day": round(net_welfare_usd, 6),
                "kaldor_hicks_positive": net_welfare_usd > 0.0,
            }
        )
    return kh_rows


def write_csv(path: Path, rows: list[dict[str, Any]]) -> None:
    if not rows:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = list(rows[0].keys())
    with path.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.DictWriter(fh, fieldnames=fieldnames, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def main() -> int:
    parser = argparse.ArgumentParser(description="Hardware-calibrated NAR-MS-SMT scale simulator")
    parser.add_argument("--microbench", type=Path, default=DEFAULT_MICROBENCH)
    parser.add_argument("--out-json", type=Path, default=DEFAULT_OUTPUT_JSON)
    parser.add_argument("--trials", type=int, default=30, help="Monte Carlo trials per cell")
    parser.add_argument("--seed", type=int, default=42)
    args = parser.parse_args()

    hw = load_calibrated_hardware(args.microbench)
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)

    # ------------------------------------------------------------------
    # 1. Scale & Crossover Sweep: 8 KB -> 50 GB x 3 networks x 5 churn rates (H = 16, symmetric)
    #    Use base_compile_ms = 0.0 for pure protocol scaling & clean crossover detection!
    # ------------------------------------------------------------------
    scale_rows: list[dict[str, Any]] = []
    for net in NETWORK_PROFILES:
        for churn in CHURN_RATES:
            for size_label, size_bytes in SCALE_SIZES:
                cell = run_cell(
                    archive_bytes=size_bytes,
                    num_hosts=16,
                    churn_rate=churn,
                    net=net,
                    regime="symmetric",
                    hw=hw,
                    trials=max(10, args.trials // 2),
                    seed=args.seed + size_bytes % 997,
                    base_compile_ms=0.0,
                )
                for m in MODES:
                    cm = cell[m]
                    scale_rows.append(
                        {
                            "network": net.key,
                            "network_label": net.label,
                            "churn_rate": churn,
                            "size_label": size_label,
                            "archive_bytes": size_bytes,
                            "num_hosts": 16,
                            "mode": m,
                            "total_ms_mean": cm["total_ms"]["mean"],
                            "total_ms_p50": cm["total_ms"]["p50"],
                            "total_ms_p95": cm["total_ms"]["p95"],
                            "total_ms_p99": cm["total_ms"]["p99"],
                            "post_straggler_ms_mean": cm["post_straggler_ms"]["mean"],
                            "ttfvb_ms_mean": cm["ttfvb_ms"]["mean"],
                            "network_bytes": cm["network_bytes"],
                            "builder_cpu_tax_ms": cm["builder_cpu_tax_ms"],
                            "metadata_overhead_bytes": cm["metadata_overhead_bytes"],
                        }
                    )

    # Exact break-even crossover tables (where Legacy-NAR still beats NarSmt on tiny archives!):
    # (a) Primary: piggybacked epoch-diff dispatch (0 extra RTT, matching fleet_bench.py)
    # (b) Secondary: cold stateless 1-RTT SyncRoots pull (uniform 1 RTT across ALL churn rates)
    crossovers: list[dict[str, Any]] = []
    cold_1rtt_crossovers: list[dict[str, Any]] = []
    for net in NETWORK_PROFILES:
        for churn in [0.10, 0.25, 0.50, 1.00]:
            crossovers.append(
                find_breakeven_bytes(
                    num_hosts=16,
                    churn_rate=churn,
                    net=net,
                    hw=hw,
                    mode_candidate="NarSmt-Phase3-Native",
                    extra_sync_rtt_ms=0.0,
                )
            )
            cold_1rtt_crossovers.append(
                find_breakeven_bytes(
                    num_hosts=16,
                    churn_rate=churn,
                    net=net,
                    hw=hw,
                    mode_candidate="NarSmt-Phase3-Native",
                    extra_sync_rtt_ms=net.rtt_ms,
                )
            )

    # ------------------------------------------------------------------
    # 2. Host Scaling & Straggler Regime Sweep: H in {4, 8, 16, 32, 64, 128}
    #    at 1 GB archive, Cross-Region WAN, 10% churn, 250 ms realistic LLM build checkpoint
    # ------------------------------------------------------------------
    host_rows: list[dict[str, Any]] = []
    wan_net = NETWORK_BY_KEY["cross_region_wan"]
    one_gb = 1 * 1024 * 1024 * 1024
    fleet_compile_ms = 250.0
    for regime in STRAGGLER_REGIMES:
        for h in HOST_COUNTS:
            cell = run_cell(
                archive_bytes=one_gb,
                num_hosts=h,
                churn_rate=0.10,
                net=wan_net,
                regime=regime,
                hw=hw,
                trials=args.trials,
                seed=args.seed + 1000 + h,
                base_compile_ms=fleet_compile_ms,
            )
            for m in MODES:
                cm = cell[m]
                host_rows.append(
                    {
                        "archive_bytes": one_gb,
                        "network": wan_net.key,
                        "churn_rate": 0.10,
                        "regime": regime,
                        "num_hosts": h,
                        "mode": m,
                        "total_ms_mean": cm["total_ms"]["mean"],
                        "total_ms_p50": cm["total_ms"]["p50"],
                        "total_ms_p95": cm["total_ms"]["p95"],
                        "total_ms_p99": cm["total_ms"]["p99"],
                        "total_ms_ci95": cm["total_ms"]["ci95"],
                        "post_straggler_ms_mean": cm["post_straggler_ms"]["mean"],
                        "post_straggler_ms_p95": cm["post_straggler_ms"]["p95"],
                        "ttfvb_ms_mean": cm["ttfvb_ms"]["mean"],
                        "verified_before_straggler_frac": cm["verified_before_straggler_frac"],
                        "network_bytes": cm["network_bytes"],
                        "builder_cpu_tax_ms": cm["builder_cpu_tax_ms"],
                    }
                )

    # ------------------------------------------------------------------
    # 3. Periodic Dispatch Cadence & Queue Stability Sweep (ΔT_epoch)
    #    1 GB archive, 16 hosts, Cross-Region WAN, 10% churn, adversarial_lex_first
    #    Automatically span from tight overload through the separation window to slack!
    # ------------------------------------------------------------------
    ref_cell = run_cell(
        archive_bytes=one_gb,
        num_hosts=16,
        churn_rate=0.10,
        net=wan_net,
        regime="adversarial_lex_first",
        hw=hw,
        trials=20,
        seed=args.seed + 555,
        base_compile_ms=fleet_compile_ms,
    )
    leg_ref_ms = ref_cell["Legacy-NAR"]["total_ms"]["mean"]
    p3_ref_ms = ref_cell["NarSmt-Phase3-Native"]["total_ms"]["mean"]
    # Pick 9 clean dispatch periods spanning [0.75 * p3, 1.35 * leg] including separation midpoints
    periods_ms = sorted(
        {
            round(p3_ref_ms * 0.75, -1),
            round(p3_ref_ms * 1.15, -1),
            round(p3_ref_ms * 1.50, -1),
            round(0.35 * leg_ref_ms + 0.65 * p3_ref_ms, -1),
            round(0.55 * leg_ref_ms + 0.45 * p3_ref_ms, -1),
            round(0.75 * leg_ref_ms, -1),
            round(0.90 * leg_ref_ms, -1),
            round(1.10 * leg_ref_ms, -1),
            round(1.35 * leg_ref_ms, -1),
        }
    )
    periods_ms = [max(50.0, p) for p in periods_ms]
    # Pick canonical separation period where ρ_NarSmt < 0.75 and ρ_Legacy > 1.25
    sep_period = round(0.55 * leg_ref_ms + 0.45 * p3_ref_ms, -1)
    if sep_period not in periods_ms:
        periods_ms.append(sep_period)
        periods_ms.sort()

    queue_result = simulate_queue_cadence(
        archive_bytes=one_gb,
        num_hosts=16,
        churn_rate=0.10,
        net=wan_net,
        regime="adversarial_lex_first",
        hw=hw,
        periods_ms=periods_ms,
        num_epochs=40,
        seed=args.seed + 2026,
        base_compile_ms=fleet_compile_ms,
    )
    queue_result["featured_separation_period_ms"] = sep_period

    # ------------------------------------------------------------------
    # 4. Empirical Kaldor-Hicks Stakeholder Surplus
    # ------------------------------------------------------------------
    kh_rows = compute_kaldor_hicks_empirical(scale_rows)

    # Write CSV exports
    write_csv(RESULTS_DIR / "scale_sweep.csv", scale_rows)
    write_csv(RESULTS_DIR / "host_scaling.csv", host_rows)
    write_csv(RESULTS_DIR / "queue_cadence.csv", queue_result["rows"])
    write_csv(RESULTS_DIR / "kaldor_hicks_surplus.csv", kh_rows)

    output = {
        "schema_version": "1.0",
        "kind": "hardware_calibrated_discrete_event_simulation",
        "calibration": {
            "source_file": hw.source_file,
            "sha256_single_core_mb_s": round(hw.sha256_mb_s, 3),
            "sha256_parallel_aggregate_mb_s": round(hw.sha256_parallel_mb_s, 3),
            "sha256_parallel_workers": hw.sha256_parallel_workers,
            "nar_serialize_mixed_mb_s": round(hw.nar_ser_mb_s, 3),
            "nar_serialize_small_mb_s": round(hw.nar_ser_small_mb_s, 3),
            "pwrite_buffered_64mb_mb_s": round(hw.pwrite_mb_s, 3),
            "pwrite_fsync_64mb_mb_s": round(hw.pwrite_fsync_mb_s, 3),
            "mssmt_branch_hash_us": round(hw.mssmt_branch_hash_us, 4),
            "mssmt_compact_insert_us_n64": round(hw.mssmt_insert_us_n64, 4),
            "mssmt_compact_insert_us_n4096": round(hw.mssmt_insert_us_n4096, 4),
            "mssmt_compact_prefix_merge_us_n64": round(hw.mssmt_prefix_merge_us_n64, 4),
            "mssmt_compact_prefix_merge_us_n4096": round(hw.mssmt_prefix_merge_us_n4096, 4),
            "mssmt_compact_proof_extract_us_n64": round(hw.mssmt_proof_extract_us_n64, 4),
            "mssmt_compact_proof_verify_us_n64": round(hw.mssmt_proof_verify_us_n64, 4),
            "mssmt_compact_proof_wire_bytes_n64": round(hw.mssmt_proof_wire_bytes_n64, 2),
            "mssmt_compact_proof_wire_bytes_n4096": round(hw.mssmt_proof_wire_bytes_n4096, 2),
            "hardware_metadata": hw.raw_hardware,
        },
        "fleet_named_prefix": NAMED_FLEET_PREFIX,
        "modes": MODES,
        "network_profiles": [
            {
                "key": p.key,
                "label": p.label,
                "bandwidth_gbps": p.bandwidth_gbps,
                "bandwidth_mb_s": p.bandwidth_mb_s,
                "rtt_ms": p.rtt_ms,
            }
            for p in NETWORK_PROFILES
        ],
        "breakeven_crossovers": crossovers,
        "cold_stateless_1rtt_crossovers": cold_1rtt_crossovers,
        "scale_sweep": scale_rows,
        "host_scaling": host_rows,
        "queue_cadence": queue_result,
        "kaldor_hicks_surplus": kh_rows,
    }
    args.out_json.parent.mkdir(parents=True, exist_ok=True)
    args.out_json.write_text(json.dumps(output, indent=2) + "\n", encoding="utf-8")

    print(f"[scale_sim] Calibrated from {hw.source_file}:")
    print(
        f"  SHA-256={hw.sha256_mb_s:.1f} MB/s | NAR-ser={hw.nar_ser_mb_s:.1f} MB/s | "
        f"pwrite={hw.pwrite_mb_s:.1f} MB/s | SMT-insert(n64)={hw.mssmt_insert_us_n64:.2f} us | "
        f"SMT-merge(n64)={hw.mssmt_prefix_merge_us_n64:.2f} us"
    )
    print(f"[scale_sim] Wrote {len(scale_rows)} scale rows, {len(host_rows)} host-scaling rows, "
          f"{len(queue_result['rows'])} queue-cadence rows, {len(kh_rows)} Kaldor-Hicks rows.")
    for c in crossovers:
        if c["churn_rate"] in (0.10, 1.00):
            print(
                f"  Crossover [{c['network']}, churn={int(c['churn_rate']*100)}%]: "
                f"{c['breakeven_kb']} KB (Legacy wins at 8 KB: {c['legacy_wins_at_8kb']})"
            )
    return 0


if __name__ == "__main__":
    sys.exit(main())
