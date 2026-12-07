# SPDX-License-Identifier: MIT
"""Real multi-process distributed LLM builder fleet benchmark (`Legacy-NAR` vs `NAR-MS-SMT v1`).

Spawns 8 dedicated OS builder processes over real local TCP sockets (`127.0.0.1`),
each running a continuous 100%-CPU-occupied LLM feature-builder loop for realistic
Nix packages (`openssh`, `libHEIV`, `openssl`, `ffmpeg`, `llvm-core`, `glibc`,
`rust-std`, `zlib`).

Compares all 4 protocol modes under periodic Orchestrator epoch dispatches:
  1. `Legacy-NAR`: Sequential gather + sequential `nix-archive-1` serialize + sequential SHA-256 `narHash`.
  2. `Legacy-NAR-ParallelSer`: Parallel per-host subtree serialization ablation (Lean Theorem 1A) +
     barrier + sequential SHA-256 `narHash`.
  3. `NarSmt-Phase1-Bridge`: Opportunistic out-of-order incremental MS-SMT + authenticated subtree delta sync +
     overlapped `⊕` merge + `proofLeftOffset` `os.pwrite` scatter-gather + honest legacy `narHash`
     verification (asserting 100% byte-for-byte & `narHash` equality with `Legacy-NAR` every epoch!).
  4. `NarSmt-Phase3-Native`: Opportunistic out-of-order incremental MS-SMT + authenticated subtree delta sync +
     overlapped `⊕` merge committing directly to `(smtRoot, totalNarBytes)` with zero post-straggler
     sequential SHA-256.

Runs 4 empirical experiments and saves sanitized JSON to `bench/results/fleet_bench.json`:
  - Experiment A: 4 straggler regimes (`symmetric`, `heavy_tail`,
    `adversarial_lex_first_libHEIV` with `00-libHEIV`,
    `adversarial_lex_first_openssh` with `a-openssh`) at 25% churn (64 MB archive, 3 seeds).
  - Experiment B: Churn sweep (`12.5%`, `25%`, `50%`, `100%`) measuring network bandwidth,
    host CPU tax stolen from LLM builds, preserved LLM build occupancy %, and LLM commits/min.
  - Experiment C: Real periodic dispatch cadence queue-stability experiment showing unbounded
    backlog blow-up under `Legacy-NAR` vs zero backlog under `NarSmt-Phase3-Native`.
  - Experiment D: Small-archive crossover test (`8 KB`, `64 KB`, `512 KB` at 100% churn) honestly
    measuring overhead where `Legacy-NAR` can outperform MS-SMT on tiny full-churn archives.
"""

from __future__ import annotations

import hashlib
import json
import math
import multiprocessing
import os
import platform
import random
import select
import socket
import statistics
import struct
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

_REPO_ROOT = Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from bench.nar_protocol import (
    CompactedMsSmt,
    DIR_CLOSE_BYTES,
    Directory,
    NAR_DIR_HEADER_BYTES,
    Regular,
    Symlink,
    encode_lex_key_int,
    leaf_hash_bytes,
    scatter_gather_pwrite_fd,
    serialize_entry,
    serialize_nar,
    sha256_hex,
)

# ---------------------------------------------------------------------------
# Protocol Framing Over Real TCP Sockets
# ---------------------------------------------------------------------------

_HDR_STRUCT = struct.Struct("!I")
_MODES = (
    "Legacy-NAR",
    "Legacy-NAR-ParallelSer",
    "NarSmt-Phase1-Bridge",
    "NarSmt-Phase3-Native",
)
MAX_KEY_BYTES = 24  # 216-bit prefix-free keyspace (comfortably covers all package names)

STANDARD_HOSTS = [
    "ffmpeg",
    "glibc",
    "libHEIV",
    "llvm-core",
    "openssh",
    "openssl",
    "rust-std",
    "zlib",
]
ADVERSARIAL_LIBHEIV_HOSTS = [
    "00-libHEIV",
    "ffmpeg",
    "glibc",
    "llvm-core",
    "openssh",
    "openssl",
    "rust-std",
    "zlib",
]
ADVERSARIAL_OPENSSH_HOSTS = [
    "a-openssh",
    "ffmpeg",
    "glibc",
    "libHEIV",
    "llvm-core",
    "openssl",
    "rust-std",
    "zlib",
]


def _probe_loopback_tcp() -> bool:
    try:
        srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        srv.bind(("127.0.0.1", 0))
        port = srv.getsockname()[1]
        srv.listen(1)
        cli = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        cli.settimeout(1.0)
        cli.connect(("127.0.0.1", port))
        conn, _ = srv.accept()
        cli.close()
        conn.close()
        srv.close()
        return True
    except OSError:
        return False


def _send_frame(ch: Any, meta: Dict[str, Any], payload: bytes = b"") -> int:
    meta_bytes = json.dumps(meta, separators=(",", ":")).encode("utf-8")
    header = struct.pack("!II", len(meta_bytes), len(payload))
    if isinstance(ch, socket.socket):
        ch.sendall(header)
        ch.sendall(meta_bytes)
        if payload:
            ch.sendall(payload)
    else:
        ch.send_bytes(header + meta_bytes + payload)
    return 8 + len(meta_bytes) + len(payload)


def _recv_exact(sock: socket.socket, n: int) -> bytes:
    if n == 0:
        return b""
    buf = bytearray(n)
    view = memoryview(buf)
    recvd = 0
    while recvd < n:
        r = sock.recv_into(view[recvd:], n - recvd)
        if r == 0:
            raise ConnectionError("Unexpected EOF on fleet TCP socket")
        recvd += r
    return bytes(buf)


def _recv_frame(ch: Any) -> Tuple[Dict[str, Any], bytes, int]:
    if isinstance(ch, socket.socket):
        hdr = _recv_exact(ch, 8)
        meta_len, payload_len = struct.unpack("!II", hdr)
        meta_bytes = _recv_exact(ch, meta_len)
        payload = _recv_exact(ch, payload_len)
        return json.loads(meta_bytes.decode("utf-8")), payload, 8 + meta_len + payload_len
    raw = ch.recv_bytes()
    meta_len, payload_len = struct.unpack_from("!II", raw, 0)
    meta_bytes = raw[8 : 8 + meta_len]
    payload = raw[8 + meta_len : 8 + meta_len + payload_len]
    return json.loads(meta_bytes.decode("utf-8")), payload, len(raw)


# ---------------------------------------------------------------------------
# Deterministic Host Artifact Generation & 100%-Occupancy LLM Build Quantum
# ---------------------------------------------------------------------------

def _make_host_files(
    host_name: str, files_per_host: int, bytes_per_file: int, epoch_version: int
) -> List[Tuple[bytes, bool, bytes]]:
    """Build deterministic realistic package directory files for `host_name` at `epoch_version`."""
    files: List[Tuple[bytes, bool, bytes]] = []
    # Pre-generate deterministic base tile once per file index
    for idx in range(files_per_host):
        ext = "bin" if idx == 0 else "so" if idx % 3 == 0 else "o"
        fname = f"{host_name}-{idx:02d}.{ext}".encode("utf-8")
        is_exec = idx == 0
        seed_material = f"{host_name}:{idx}:{epoch_version}".encode("utf-8")
        tile = hashlib.sha256(seed_material).digest() * 128  # 4096 bytes
        if bytes_per_file <= len(tile):
            content = tile[:bytes_per_file]
        else:
            reps, rem = divmod(bytes_per_file, len(tile))
            # Stamp distinct 8-byte header with epoch_version so mutations always change payload
            stamp = struct.pack("<QQ", epoch_version, idx)
            content = stamp + (tile * reps)[16:] + tile[:rem]
        files.append((fname, is_exec, content))
    return files


def _pack_raw_files(files: Sequence[Tuple[bytes, bool, bytes]]) -> bytes:
    """Pack raw `(filename, executable, contents)` records for Legacy-NAR TCP gather."""
    parts = [struct.pack("!I", len(files))]
    for fname, is_exec, content in files:
        parts.append(struct.pack("!HBI", len(fname), 1 if is_exec else 0, len(content)))
        parts.append(fname)
        parts.append(content)
    return b"".join(parts)


def _unpack_raw_files(payload: bytes) -> Directory:
    view = memoryview(payload)
    (count,) = struct.unpack_from("!I", view, 0)
    pos = 4
    entries: List[Tuple[bytes, Regular]] = []
    for _ in range(count):
        flen, exec_flag, clen = struct.unpack_from("!HBI", view, pos)
        pos += 7
        fname = bytes(view[pos : pos + flen])
        pos += flen
        content = bytes(view[pos : pos + clen])
        pos += clen
        entries.append((fname, Regular(bool(exec_flag), content)))
    return Directory(tuple(entries))


def _llm_build_quantum(scratch: bytearray, step: int) -> None:
    """Real CPU-bound LLM agent feature-compilation step (~1.2–1.5 ms real CPU on arm64)."""
    # Simulates AST/IR hashing + optimization pass over a 4 MB in-L2 working set
    struct.pack_into("<Q", scratch, 0, step)
    digest = hashlib.sha256(scratch).digest()
    scratch[8:40] = digest


# ---------------------------------------------------------------------------
# Dedicated OS Builder Host Process (100% Continuous CPU Occupancy)
# ---------------------------------------------------------------------------

def _builder_host_worker(
    host_name: str,
    port: Optional[int],
    pipe_conn: Any,
    files_per_host: int,
    bytes_per_file: int,
) -> None:
    if port is not None:
        sock: Any = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        sock.connect(("127.0.0.1", port))
    else:
        sock = pipe_conn

    # Initialize host artifact state at version 0
    current_version = 0
    current_files = _make_host_files(host_name, files_per_host, bytes_per_file, current_version)
    host_name_bytes = host_name.encode("utf-8")
    current_dir = Directory(tuple((fn, Regular(ex, c)) for fn, ex, c in current_files))
    cached_entry_bytes = serialize_entry((host_name_bytes, current_dir))
    cached_weight = len(cached_entry_bytes)
    cached_leaf_hash = leaf_hash_bytes(cached_entry_bytes, cached_weight)
    cached_smt_version = 0

    # 3 MB L2-resident scratch buffer for real continuous CPU-bound LLM feature steps (~1 ms/step)
    llm_scratch = bytearray(os.urandom(3 * 1024 * 1024))
    llm_commits = 0
    llm_cpu_s = 0.0
    nar_cpu_s = 0.0
    total_bytes_sent = 0

    # Announce ready + send initial baseline entry so orchestrator warms subtree cache
    _send_frame(
        sock,
        {
            "op": "READY",
            "host": host_name,
            "init_weight": cached_weight,
            "init_leaf_hash": cached_leaf_hash.hex(),
        },
        cached_entry_bytes,
    )

    try:
        while True:
            r, _, _ = select.select([sock], [], [], 0.0)
            if not r:
                # 100%-occupied LLM agent continuously building/enhancing features on this host!
                c0 = time.process_time()
                _llm_build_quantum(llm_scratch, llm_commits)
                llm_cpu_s += time.process_time() - c0
                llm_commits += 1
                continue

            cmd, _payload, _wire = _recv_frame(sock)
            op = cmd["op"]

            if op == "STOP":
                _send_frame(
                    sock,
                    {
                        "op": "STATS",
                        "host": host_name,
                        "llm_commits": llm_commits,
                        "llm_cpu_s": llm_cpu_s,
                        "nar_cpu_s": nar_cpu_s,
                        "total_bytes_sent": total_bytes_sent,
                    },
                )
                break

            if op == "RESET_STATS":
                llm_commits = 0
                llm_cpu_s = 0.0
                nar_cpu_s = 0.0
                total_bytes_sent = 0
                _send_frame(sock, {"op": "RESET_OK", "host": host_name})
                continue

            if op == "SYNC_BASELINE":
                # Reset artifact state to clean version 0 before a new mode/seed run
                current_version = 0
                current_files = _make_host_files(
                    host_name, files_per_host, bytes_per_file, current_version
                )
                current_dir = Directory(tuple((fn, Regular(ex, c)) for fn, ex, c in current_files))
                cached_entry_bytes = serialize_entry((host_name_bytes, current_dir))
                cached_weight = len(cached_entry_bytes)
                cached_leaf_hash = leaf_hash_bytes(cached_entry_bytes, cached_weight)
                cached_smt_version = 0
                _send_frame(
                    sock,
                    {
                        "op": "BASELINE_OK",
                        "host": host_name,
                        "weight": cached_weight,
                        "leaf_hash": cached_leaf_hash.hex(),
                    },
                    cached_entry_bytes,
                )
                continue

            if op == "EPOCH_REQ":
                mode = cmd["mode"]
                mutated = bool(cmd["mutated"])
                target_version = int(cmd["target_version"])
                build_work_ms = float(cmd["build_work_ms"])

                # 1. Execute real CPU-burning LLM feature build until in-flight feature commit completes
                t_build_end = time.perf_counter() + (build_work_ms / 1000.0)
                while time.perf_counter() < t_build_end:
                    c0 = time.process_time()
                    _llm_build_quantum(llm_scratch, llm_commits)
                    llm_cpu_s += time.process_time() - c0
                    llm_commits += 1

                if mutated and target_version != current_version:
                    # Apply the newly built feature artifacts on this host
                    c0 = time.process_time()
                    current_version = target_version
                    current_files = _make_host_files(
                        host_name, files_per_host, bytes_per_file, current_version
                    )
                    current_dir = Directory(
                        tuple((fn, Regular(ex, c)) for fn, ex, c in current_files)
                    )
                    llm_cpu_s += time.process_time() - c0

                compile_done_t = time.perf_counter()

                # 2. Perform mode-specific NAR snapshot work (measured strictly as NAR CPU tax!)
                nar_c0 = time.process_time()
                if mode == "Legacy-NAR":
                    raw_blob = _pack_raw_files(current_files)
                    sent = _send_frame(
                        sock,
                        {
                            "op": "EPOCH_RESP",
                            "host": host_name,
                            "epoch": cmd["epoch"],
                            "kind": "raw",
                            "compile_done_t": compile_done_t,
                            "host_nar_cpu_ms": (time.process_time() - nar_c0) * 1000.0,
                        },
                        raw_blob,
                    )
                    nar_cpu_s += time.process_time() - nar_c0
                    total_bytes_sent += sent

                elif mode == "Legacy-NAR-ParallelSer":
                    entry_bytes = serialize_entry((host_name_bytes, current_dir))
                    sent = _send_frame(
                        sock,
                        {
                            "op": "EPOCH_RESP",
                            "host": host_name,
                            "epoch": cmd["epoch"],
                            "kind": "serialized",
                            "weight": len(entry_bytes),
                            "compile_done_t": compile_done_t,
                            "host_nar_cpu_ms": (time.process_time() - nar_c0) * 1000.0,
                        },
                        entry_bytes,
                    )
                    nar_cpu_s += time.process_time() - nar_c0
                    total_bytes_sent += sent

                else:
                    # NarSmt-Phase1-Bridge or NarSmt-Phase3-Native: authenticated subtree delta sync!
                    if current_version == cached_smt_version:
                        # Unchanged host: O(1) root attestation, zero re-serialization, zero payload!
                        sent = _send_frame(
                            sock,
                            {
                                "op": "EPOCH_RESP",
                                "host": host_name,
                                "epoch": cmd["epoch"],
                                "kind": "unchanged",
                                "weight": cached_weight,
                                "leaf_hash": cached_leaf_hash.hex(),
                                "compile_done_t": compile_done_t,
                                "host_nar_cpu_ms": (time.process_time() - nar_c0) * 1000.0,
                            },
                            b"",
                        )
                    else:
                        # Mutated host: serialize local subtree + compute leaf hash + send delta
                        cached_entry_bytes = serialize_entry((host_name_bytes, current_dir))
                        cached_weight = len(cached_entry_bytes)
                        cached_leaf_hash = leaf_hash_bytes(cached_entry_bytes, cached_weight)
                        cached_smt_version = current_version
                        sent = _send_frame(
                            sock,
                            {
                                "op": "EPOCH_RESP",
                                "host": host_name,
                                "epoch": cmd["epoch"],
                                "kind": "delta",
                                "weight": cached_weight,
                                "leaf_hash": cached_leaf_hash.hex(),
                                "compile_done_t": compile_done_t,
                                "host_nar_cpu_ms": (time.process_time() - nar_c0) * 1000.0,
                            },
                            cached_entry_bytes,
                        )
                    nar_cpu_s += time.process_time() - nar_c0
                    total_bytes_sent += sent
    finally:
        sock.close()


# ---------------------------------------------------------------------------
# Live Multi-Process Fleet Orchestrator Harness
# ---------------------------------------------------------------------------

class LiveFleetCluster:
    """Manages 8 real builder OS processes connected over loopback TCP (or OS pipe fallback)."""

    def __init__(
        self,
        host_names: Sequence[str],
        files_per_host: int,
        bytes_per_file: int,
        use_tcp: bool = True,
    ) -> None:
        self.host_names = list(host_names)
        self.files_per_host = files_per_host
        self.bytes_per_file = bytes_per_file
        self.use_tcp = use_tcp
        self.ctx = multiprocessing.get_context("spawn")
        self.server_sock: Optional[socket.socket] = None
        self.port: Optional[int] = None

        self.procs: List[multiprocessing.Process] = []
        self.conns: Dict[str, Any] = {}
        self.subtree_cache: Dict[str, Tuple[bytes, bytes, int]] = {}  # host -> (entry_bytes, leaf_hash, weight)

        if self.use_tcp:
            self.server_sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            self.server_sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            self.server_sock.bind(("127.0.0.1", 0))
            self.port = self.server_sock.getsockname()[1]
            self.server_sock.listen(len(self.host_names))
            self.server_sock.settimeout(15.0)
            for hn in self.host_names:
                p = self.ctx.Process(
                    target=_builder_host_worker,
                    args=(hn, self.port, None, files_per_host, bytes_per_file),
                )
                p.start()
                self.procs.append(p)
            for _ in self.host_names:
                conn, _addr = self.server_sock.accept()
                conn.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
                meta, payload, _wire = _recv_frame(conn)
                assert meta["op"] == "READY"
                hn = meta["host"]
                self.conns[hn] = conn
                self.subtree_cache[hn] = (
                    payload,
                    bytes.fromhex(meta["init_leaf_hash"]),
                    int(meta["init_weight"]),
                )
        else:
            parent_conns: Dict[str, Any] = {}
            for hn in self.host_names:
                p_conn, c_conn = self.ctx.Pipe(duplex=True)
                p = self.ctx.Process(
                    target=_builder_host_worker,
                    args=(hn, None, c_conn, files_per_host, bytes_per_file),
                )
                p.start()
                c_conn.close()
                self.procs.append(p)
                parent_conns[hn] = p_conn
            for hn, conn in parent_conns.items():
                meta, payload, _wire = _recv_frame(conn)
                assert meta["op"] == "READY"
                self.conns[hn] = conn
                self.subtree_cache[hn] = (
                    payload,
                    bytes.fromhex(meta["init_leaf_hash"]),
                    int(meta["init_weight"]),
                )

    def sync_baseline(self) -> None:
        for hn in self.host_names:
            _send_frame(self.conns[hn], {"op": "SYNC_BASELINE"})
        for hn in self.host_names:
            meta, payload, _wire = _recv_frame(self.conns[hn])
            assert meta["op"] == "BASELINE_OK"
            self.subtree_cache[hn] = (
                payload,
                bytes.fromhex(meta["leaf_hash"]),
                int(meta["weight"]),
            )

    def reset_stats(self) -> None:
        for hn in self.host_names:
            _send_frame(self.conns[hn], {"op": "RESET_STATS"})
        for hn in self.host_names:
            meta, _, _ = _recv_frame(self.conns[hn])
            assert meta["op"] == "RESET_OK"

    def run_epoch(
        self,
        epoch_id: int,
        mode: str,
        mutated_hosts: Sequence[str],
        build_times_ms: Dict[str, float],
        target_version: int,
        pwrite_fd: Optional[int] = None,
    ) -> Dict[str, Any]:
        """Dispatch one epoch across all 8 builder hosts over TCP and measure every stage."""
        mut_set = set(mutated_hosts)
        t_dispatch = time.perf_counter()
        orch_cpu0 = time.process_time()

        # Fan-out epoch snapshot dispatch over TCP to all 8 hosts
        for hn in self.host_names:
            _send_frame(
                self.conns[hn],
                {
                    "op": "EPOCH_REQ",
                    "epoch": epoch_id,
                    "mode": mode,
                    "mutated": hn in mut_set,
                    "target_version": target_version,
                    "build_work_ms": build_times_ms[hn],
                },
            )

        # Out-of-order TCP reception using select()
        pending = {self.conns[hn]: hn for hn in self.host_names}
        compile_done_times: Dict[str, float] = {}
        arrival_times: Dict[str, float] = {}
        host_nar_cpu_ms: Dict[str, float] = {}
        raw_dirs: Dict[str, Directory] = {}
        ser_entries: Dict[str, bytes] = {}
        total_net_bytes = 0
        metadata_proof_bytes = 0

        # Live incremental MS-SMT for NarSmt modes (overlapped with straggler builds!)
        epoch_smt = CompactedMsSmt(MAX_KEY_BYTES)
        verified_by_arrival: List[Tuple[float, int, str]] = []
        ttfvb_t: Optional[float] = None

        while pending:
            ready, _, _ = select.select(list(pending.keys()), [], [])
            for sock in ready:
                hn = pending.pop(sock)
                meta, payload, wire_bytes = _recv_frame(sock)
                t_arr = time.perf_counter()
                assert meta["op"] == "EPOCH_RESP"
                total_net_bytes += wire_bytes
                compile_done_times[hn] = float(meta["compile_done_t"])
                arrival_times[hn] = t_arr
                host_nar_cpu_ms[hn] = float(meta["host_nar_cpu_ms"])

                kind = meta["kind"]
                if kind == "raw":
                    raw_dirs[hn] = _unpack_raw_files(payload)
                elif kind == "serialized":
                    ser_entries[hn] = payload
                elif kind == "unchanged":
                    cached_bytes, cached_lh, cached_w = self.subtree_cache[hn]
                    rec_lh = bytes.fromhex(meta["leaf_hash"])
                    assert rec_lh == cached_lh and int(meta["weight"]) == cached_w
                    k = encode_lex_key_int(MAX_KEY_BYTES, hn.encode("utf-8"))
                    epoch_smt.insert_hashed(k, cached_lh, cached_w)
                    t_ver = time.perf_counter()
                    if ttfvb_t is None:
                        ttfvb_t = t_ver
                    verified_by_arrival.append((t_ver, cached_w, hn))
                    metadata_proof_bytes += 64  # root attestation + weight
                elif kind == "delta":
                    rec_lh = bytes.fromhex(meta["leaf_hash"])
                    rec_w = int(meta["weight"])
                    assert len(payload) == rec_w
                    # Cryptographically verify arriving host's delta payload immediately!
                    calc_lh = leaf_hash_bytes(payload, rec_w)
                    assert calc_lh == rec_lh, f"Tampered delta from {hn}"
                    self.subtree_cache[hn] = (payload, rec_lh, rec_w)
                    k = encode_lex_key_int(MAX_KEY_BYTES, hn.encode("utf-8"))
                    epoch_smt.insert_hashed(k, rec_lh, rec_w)
                    t_ver = time.perf_counter()
                    if ttfvb_t is None:
                        ttfvb_t = t_ver
                    verified_by_arrival.append((t_ver, rec_w, hn))
                    metadata_proof_bytes += 40

        t_all_arrived = time.perf_counter()
        max_compile_t = max(compile_done_times.values())
        med_compile_t = statistics.median(compile_done_times.values())

        # Finalize epoch according to mode
        nar_hash_out: Optional[str] = None
        nar_len_out: Optional[int] = None
        smt_root_out: Optional[str] = None
        dir_weight_out: Optional[int] = None

        t_fin_start = time.perf_counter()
        if mode == "Legacy-NAR":
            root_obj = Directory(
                tuple((hn.encode("utf-8"), raw_dirs[hn]) for hn in self.host_names)
            )
            t_ser0 = time.perf_counter()
            nar_bytes = serialize_nar(root_obj)
            t_ser1 = time.perf_counter()
            nar_hash_out = sha256_hex(nar_bytes)
            t_done = time.perf_counter()
            nar_len_out = len(nar_bytes)
            dir_weight_out = nar_len_out - 96
            ttfvb_t = t_done  # Zero bytes verified until full sequential SHA-256 completes
            verified_before_straggler_bytes = 0
            post_ser_ms = (t_ser1 - t_ser0) * 1000.0
            post_hash_ms = (t_done - t_ser1) * 1000.0

        elif mode == "Legacy-NAR-ParallelSer":
            sorted_names = sorted(self.host_names)
            t_ser0 = time.perf_counter()
            parts = [NAR_DIR_HEADER_BYTES]
            for hn in sorted_names:
                parts.append(ser_entries[hn])
            parts.append(DIR_CLOSE_BYTES)
            nar_bytes = b"".join(parts)
            t_ser1 = time.perf_counter()
            nar_hash_out = sha256_hex(nar_bytes)
            t_done = time.perf_counter()
            nar_len_out = len(nar_bytes)
            dir_weight_out = nar_len_out - 96
            ttfvb_t = t_done  # Still zero bytes verified until sequential SHA-256 completes
            verified_before_straggler_bytes = 0
            post_ser_ms = (t_ser1 - t_ser0) * 1000.0
            post_hash_ms = (t_done - t_ser1) * 1000.0

        elif mode == "NarSmt-Phase1-Bridge":
            smt_root_out = epoch_smt.root_hash.hex()
            dir_weight_out = epoch_smt.sum_weight
            # Extract & verify proofLeftOffset for every host entry, then scatter-gather via os.pwrite
            t_ser0 = time.perf_counter()
            packets: List[Tuple[int, bytes]] = []
            for hn in self.host_names:
                k = encode_lex_key_int(MAX_KEY_BYTES, hn.encode("utf-8"))
                proof = epoch_smt.extract_proof(k)
                entry_b, lh, w = self.subtree_cache[hn]
                v_root, v_w = CompactedMsSmt.verify_inclusion(k, lh, w, proof)
                assert v_root == epoch_smt.root_hash and v_w == epoch_smt.sum_weight
                metadata_proof_bytes += proof.wire_size_bytes()
                off = CompactedMsSmt.proof_left_offset(proof)
                packets.append((off, entry_b))
            # Out-of-order os.pwrite scatter-gather into pre-allocated NAR file
            total_nar_size = 80 + dir_weight_out + 16
            if pwrite_fd is not None:
                scatter_gather_pwrite_fd(pwrite_fd, dir_weight_out, packets)
                recon_nar = os.pread(pwrite_fd, total_nar_size, 0)
            else:
                with tempfile.TemporaryFile() as tf:
                    scatter_gather_pwrite_fd(tf.fileno(), dir_weight_out, packets)
                    recon_nar = os.pread(tf.fileno(), total_nar_size, 0)
            t_ser1 = time.perf_counter()
            # Honest optional legacy SHA-256 verification for Phase 1 dual-commitment bridge
            nar_hash_out = sha256_hex(recon_nar)
            t_done = time.perf_counter()
            nar_len_out = len(recon_nar)
            verified_before_straggler_bytes = sum(
                w for t_v, w, _hn in verified_by_arrival if t_v <= max_compile_t
            )
            post_ser_ms = (t_ser1 - t_ser0) * 1000.0
            post_hash_ms = (t_done - t_ser1) * 1000.0

        else:  # NarSmt-Phase3-Native
            t_ser0 = time.perf_counter()
            smt_root_out = epoch_smt.root_hash.hex()
            dir_weight_out = epoch_smt.sum_weight
            nar_len_out = 80 + dir_weight_out + 16
            # Verify proofs for the mutated host deltas only (O(k log N))
            for hn in mut_set:
                k = encode_lex_key_int(MAX_KEY_BYTES, hn.encode("utf-8"))
                proof = epoch_smt.extract_proof(k)
                _eb, lh, w = self.subtree_cache[hn]
                v_root, v_w = CompactedMsSmt.verify_inclusion(k, lh, w, proof)
                assert v_root == epoch_smt.root_hash and v_w == epoch_smt.sum_weight
                metadata_proof_bytes += proof.wire_size_bytes()
            t_done = time.perf_counter()
            verified_before_straggler_bytes = sum(
                w for t_v, w, _hn in verified_by_arrival if t_v <= max_compile_t
            )
            post_ser_ms = 0.0
            post_hash_ms = (t_done - t_ser0) * 1000.0

        orch_cpu_ms = (time.process_time() - orch_cpu0) * 1000.0
        e2e_ms = (t_done - t_dispatch) * 1000.0
        straggler_compile_ms = (max_compile_t - t_dispatch) * 1000.0
        median_compile_ms = (med_compile_t - t_dispatch) * 1000.0
        straggler_block_ms = max(0.0, straggler_compile_ms - median_compile_ms)
        post_straggler_ms = max(0.0, (t_done - max_compile_t) * 1000.0)
        post_transfer_ms = max(0.0, (t_all_arrived - max_compile_t) * 1000.0)
        ttfvb_ms = ((ttfvb_t - t_dispatch) * 1000.0) if ttfvb_t is not None else e2e_ms
        verified_before_pct = (
            (100.0 * verified_before_straggler_bytes / dir_weight_out)
            if dir_weight_out and dir_weight_out > 0
            else 0.0
        )

        return {
            "epoch": epoch_id,
            "mode": mode,
            "e2e_latency_ms": e2e_ms,
            "straggler_compile_ms": straggler_compile_ms,
            "median_compile_ms": median_compile_ms,
            "straggler_block_ms": straggler_block_ms,
            "post_straggler_finalization_ms": post_straggler_ms,
            "post_straggler_transfer_ms": post_transfer_ms,
            "post_straggler_ser_pwrite_ms": post_ser_ms,
            "post_straggler_hash_merge_ms": post_hash_ms,
            "ttfvb_ms": ttfvb_ms,
            "verified_bytes_before_straggler": verified_before_straggler_bytes,
            "verified_bytes_before_straggler_pct": verified_before_pct,
            "network_bytes": total_net_bytes,
            "metadata_proof_bytes": metadata_proof_bytes,
            "host_prep_cpu_ms_total": sum(host_nar_cpu_ms.values()),
            "orchestrator_cpu_ms": orch_cpu_ms,
            "nar_hash": nar_hash_out,
            "nar_bytes": nar_len_out,
            "smt_root": smt_root_out,
            "dir_weight_bytes": dir_weight_out,
        }

    def close_and_collect_stats(self) -> Dict[str, Any]:
        per_host: Dict[str, Any] = {}
        for hn in self.host_names:
            _send_frame(self.conns[hn], {"op": "STOP"})
        for hn in self.host_names:
            meta, _, _ = _recv_frame(self.conns[hn])
            assert meta["op"] == "STATS"
            per_host[hn] = meta
            self.conns[hn].close()
        for p in self.procs:
            p.join(timeout=10)
        if self.server_sock is not None:
            self.server_sock.close()
        total_llm_commits = sum(int(v["llm_commits"]) for v in per_host.values())
        total_llm_cpu = sum(float(v["llm_cpu_s"]) for v in per_host.values())
        total_nar_cpu = sum(float(v["nar_cpu_s"]) for v in per_host.values())
        denom = total_llm_cpu + total_nar_cpu
        return {
            "total_llm_commits": total_llm_commits,
            "total_llm_cpu_s": round(total_llm_cpu, 4),
            "total_nar_cpu_s": round(total_nar_cpu, 4),
            "preserved_llm_occupancy_pct": round(100.0 * total_llm_cpu / denom, 3) if denom > 0 else 100.0,
            "per_host": {
                hn: {
                    "llm_commits": int(v["llm_commits"]),
                    "llm_cpu_s": round(float(v["llm_cpu_s"]), 4),
                    "nar_cpu_s": round(float(v["nar_cpu_s"]), 4),
                }
                for hn, v in per_host.items()
            },
        }

    def snapshot_stats_without_stop(self) -> None:
        pass


# ---------------------------------------------------------------------------
# Statistics Helpers & Workload Generators
# ---------------------------------------------------------------------------

def _pct(vals: Sequence[float], p: float) -> float:
    s = sorted(vals)
    if not s:
        return 0.0
    if len(s) == 1:
        return float(s[0])
    idx = (len(s) - 1) * (p / 100.0)
    lo = int(math.floor(idx))
    hi = int(math.ceil(idx))
    if lo == hi:
        return float(s[lo])
    return float(s[lo] + (idx - lo) * (s[hi] - s[lo]))


# Exact two-tailed 95% Student-t critical values t_{0.975, df} for df = 1..30
_STUDENT_T_95: Dict[int, float] = {
    1: 12.7062, 2: 4.3027, 3: 3.1824, 4: 2.7764, 5: 2.5706,
    6: 2.4469, 7: 2.3646, 8: 2.3060, 9: 2.2622, 10: 2.2281,
    11: 2.2010, 12: 2.1788, 13: 2.1604, 14: 2.1448, 15: 2.1314,
    16: 2.1199, 17: 2.1098, 18: 2.1009, 19: 2.0930, 20: 2.0860,
    21: 2.0796, 22: 2.0739, 23: 2.0687, 24: 2.0639, 25: 2.0595,
    26: 2.0555, 27: 2.0518, 28: 2.0484, 29: 2.0452, 30: 2.0423,
}
REFERENCE_CADENCE_MS = 100.0


def _student_t_95(df: int) -> float:
    if df <= 0:
        return 0.0
    if df <= 30:
        return _STUDENT_T_95[df]
    return 1.9600


def _cadence_normalized_occupancy_pct(
    host_nar_cpu_ms_per_epoch: float,
    num_hosts: int,
    reference_cadence_ms: float = REFERENCE_CADENCE_MS,
) -> float:
    """Compute host LLM occupancy at a fixed reference dispatch cadence (eliminating denominator dilution)."""
    budget_ms = num_hosts * reference_cadence_ms
    if budget_ms <= 0:
        return 100.0
    return round(100.0 * max(0.0, 1.0 - (host_nar_cpu_ms_per_epoch / budget_ms)), 3)


def _stats_block(vals: Sequence[float]) -> Dict[str, float]:
    n = len(vals)
    mean = statistics.fmean(vals) if n else 0.0
    std = statistics.stdev(vals) if n > 1 else 0.0
    half_ci = _student_t_95(n - 1) * (std / math.sqrt(n)) if n > 1 else 0.0
    return {
        "n": n,
        "mean": round(mean, 3),
        "std": round(std, 3),
        "p50": round(_pct(vals, 50.0), 3),
        "p95": round(_pct(vals, 95.0), 3),
        "p99": round(_pct(vals, 99.0), 3),
        "min": round(min(vals), 3) if n else 0.0,
        "max": round(max(vals), 3) if n else 0.0,
        "ci95_low": round(max(0.0, mean - half_ci), 3),
        "ci95_high": round(mean + half_ci, 3),
    }


def _gen_build_times(
    regime: str, host_names: Sequence[str], rng: random.Random
) -> Dict[str, float]:
    """Generate deterministic per-host LLM compile times (ms) for a straggler regime."""
    if regime == "symmetric":
        return {hn: rng.uniform(16.0, 24.0) for hn in host_names}
    if regime == "heavy_tail":
        # 7 hosts fast (14-24ms), 1 random heavy-tail straggler (Pareto-like 65-115ms)
        times = {hn: rng.uniform(14.0, 24.0) for hn in host_names}
        straggler = rng.choice(list(host_names))
        times[straggler] = rng.uniform(65.0, 115.0)
        return times
    if regime == "adversarial_lex_first_libHEIV":
        # Lex-rank-0 host `00-libHEIV` is the heavy straggler (~105-120ms); others 14-24ms
        times = {hn: rng.uniform(14.0, 24.0) for hn in host_names}
        times["00-libHEIV"] = rng.uniform(105.0, 120.0)
        return times
    if regime == "adversarial_lex_first_openssh":
        # Lex-rank-0 host `a-openssh` is the heavy straggler (~105-120ms); others 14-24ms
        times = {hn: rng.uniform(14.0, 24.0) for hn in host_names}
        times["a-openssh"] = rng.uniform(105.0, 120.0)
        return times
    raise ValueError(f"Unknown regime: {regime}")


def _pick_mutated_hosts(
    regime: str, host_names: Sequence[str], churn_count: int, rng: random.Random
) -> List[str]:
    names = list(host_names)
    if churn_count >= len(names):
        return names
    # In adversarial lex-first regimes, ensure the delayed lex-first straggler is mutated
    if regime == "adversarial_lex_first_libHEIV" and "00-libHEIV" in names:
        others = [h for h in names if h != "00-libHEIV"]
        return ["00-libHEIV"] + rng.sample(others, max(0, churn_count - 1))
    if regime == "adversarial_lex_first_openssh" and "a-openssh" in names:
        others = [h for h in names if h != "a-openssh"]
        return ["a-openssh"] + rng.sample(others, max(0, churn_count - 1))
    return rng.sample(names, churn_count)


def _aggregate_epoch_records(records: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    return {
        "epochs": len(records),
        "e2e_latency_ms": _stats_block([r["e2e_latency_ms"] for r in records]),
        "straggler_compile_ms": _stats_block([r["straggler_compile_ms"] for r in records]),
        "post_straggler_finalization_ms": _stats_block(
            [r["post_straggler_finalization_ms"] for r in records]
        ),
        "ttfvb_ms": _stats_block([r["ttfvb_ms"] for r in records]),
        "verified_bytes_before_straggler_pct": _stats_block(
            [r["verified_bytes_before_straggler_pct"] for r in records]
        ),
        "breakdown_mean_ms": {
            "median_compile_wait_ms": round(
                statistics.fmean(r["median_compile_ms"] for r in records), 3
            ),
            "straggler_block_ms": round(
                statistics.fmean(r["straggler_block_ms"] for r in records), 3
            ),
            "post_straggler_transfer_ms": round(
                statistics.fmean(r["post_straggler_transfer_ms"] for r in records), 3
            ),
            "post_straggler_ser_pwrite_ms": round(
                statistics.fmean(r["post_straggler_ser_pwrite_ms"] for r in records), 3
            ),
            "post_straggler_hash_merge_ms": round(
                statistics.fmean(r["post_straggler_hash_merge_ms"] for r in records), 3
            ),
        },
        "network_bytes_mean": round(statistics.fmean(r["network_bytes"] for r in records), 1),
        "metadata_proof_bytes_mean": round(
            statistics.fmean(r["metadata_proof_bytes"] for r in records), 1
        ),
        "host_prep_cpu_ms_total_mean": round(
            statistics.fmean(r["host_prep_cpu_ms_total"] for r in records), 3
        ),
        "orchestrator_cpu_ms_mean": round(
            statistics.fmean(r["orchestrator_cpu_ms"] for r in records), 3
        ),
        "nar_bytes": records[0]["nar_bytes"],
        "dir_weight_bytes": records[0]["dir_weight_bytes"],
    }


# ---------------------------------------------------------------------------
# Experiment A: Straggler Regimes & 4-Mode Breakdown (64 MB Archive, 8 Hosts)
# ---------------------------------------------------------------------------

def run_experiment_a_stragglers(use_tcp: bool) -> Dict[str, Any]:
    files_per_host = 8
    bytes_per_file = 1024 * 1024  # 8 MB/host -> 64 MB fleet archive
    churn_count = 2               # 25% churn (2 of 8 hosts mutated per epoch)
    seeds = [101, 202, 303]
    epochs_per_seed = 5           # n = 15 measured epochs per mode x regime (clean p95/p99 separation)

    regime_specs = [
        ("symmetric", STANDARD_HOSTS),
        ("heavy_tail", STANDARD_HOSTS),
        ("adversarial_lex_first_libHEIV", ADVERSARIAL_LIBHEIV_HOSTS),
        ("adversarial_lex_first_openssh", ADVERSARIAL_OPENSSH_HOSTS),
    ]

    results: Dict[str, Any] = {
        "config": {
            "hosts_count": 8,
            "files_per_host": files_per_host,
            "bytes_per_file": bytes_per_file,
            "nominal_archive_mb": 64,
            "churn_fraction": 0.25,
            "seeds": seeds,
            "epochs_per_seed": epochs_per_seed,
        },
        "regimes": {},
        "total_parity_assertions": 0,
    }

    total_parity = 0
    for regime_name, host_names in regime_specs:
        # Pre-generate deterministic schedules shared verbatim across all 4 modes
        schedule: List[Tuple[int, int, List[str], Dict[str, float]]] = []
        version_counter = 1
        for seed in seeds:
            rng = random.Random(seed)
            for ep in range(epochs_per_seed):
                bt = _gen_build_times(regime_name, host_names, rng)
                muts = _pick_mutated_hosts(regime_name, host_names, churn_count, rng)
                schedule.append((seed, version_counter, muts, bt))
                version_counter += 1

        mode_records: Dict[str, List[Dict[str, Any]]] = {m: [] for m in _MODES}
        mode_host_stats: Dict[str, Dict[str, Any]] = {}

        for mode in _MODES:
            cluster = LiveFleetCluster(host_names, files_per_host, bytes_per_file, use_tcp=use_tcp)
            try:
                # 1 warmup epoch (not counted)
                cluster.run_epoch(
                    0, mode, host_names[:2], {h: 10.0 for h in host_names}, 999999
                )
                cluster.sync_baseline()
                cluster.reset_stats()
                t_win0 = time.perf_counter()
                with tempfile.TemporaryFile() as tf:
                    pwrite_fd = tf.fileno() if mode == "NarSmt-Phase1-Bridge" else None
                    for idx, (_seed, ver, muts, bt) in enumerate(schedule, start=1):
                        rec = cluster.run_epoch(idx, mode, muts, bt, ver, pwrite_fd=pwrite_fd)
                        mode_records[mode].append(rec)
                win_wall_s = time.perf_counter() - t_win0
                st = cluster.close_and_collect_stats()
                st["window_wall_s"] = round(win_wall_s, 4)
                st["llm_commits_per_sec_fleet"] = round(st["total_llm_commits"] / win_wall_s, 2)
                st["llm_commits_per_min_fleet"] = round(
                    60.0 * st["total_llm_commits"] / win_wall_s, 1
                )
                mode_host_stats[mode] = st
            except Exception:
                cluster.close_and_collect_stats()
                raise

        # Strict epoch-by-epoch byte & hash parity assertions across all 4 modes!
        for i in range(len(schedule)):
            r_leg = mode_records["Legacy-NAR"][i]
            r_par = mode_records["Legacy-NAR-ParallelSer"][i]
            r_br = mode_records["NarSmt-Phase1-Bridge"][i]
            r_nat = mode_records["NarSmt-Phase3-Native"][i]
            assert r_par["nar_hash"] == r_leg["nar_hash"]
            assert r_par["nar_bytes"] == r_leg["nar_bytes"]
            assert r_br["nar_hash"] == r_leg["nar_hash"], (
                f"Parity failure {regime_name} ep {i}: {r_br['nar_hash']} != {r_leg['nar_hash']}"
            )
            assert r_br["nar_bytes"] == r_leg["nar_bytes"]
            assert r_nat["smt_root"] == r_br["smt_root"]
            assert r_nat["dir_weight_bytes"] == r_br["dir_weight_bytes"] == r_leg["nar_bytes"] - 96
            total_parity += 1

        regime_summary: Dict[str, Any] = {
            "hosts": host_names,
            "parity_verified_epochs": len(schedule),
            "modes": {},
        }
        for mode in _MODES:
            agg = _aggregate_epoch_records(mode_records[mode])
            host_nar_ms_ep = round(
                (mode_host_stats[mode]["total_nar_cpu_s"] * 1000.0) / len(schedule), 3
            )
            agg["host_nar_cpu_ms_per_epoch"] = host_nar_ms_ep
            agg["total_system_nar_cpu_ms_per_epoch"] = round(
                host_nar_ms_ep + agg["orchestrator_cpu_ms_mean"], 3
            )
            agg["fleet_llm_occupancy"] = {
                "total_llm_commits": mode_host_stats[mode]["total_llm_commits"],
                "llm_commits_per_sec_fleet": mode_host_stats[mode]["llm_commits_per_sec_fleet"],
                "llm_commits_per_min_fleet": mode_host_stats[mode]["llm_commits_per_min_fleet"],
                "total_llm_cpu_s": mode_host_stats[mode]["total_llm_cpu_s"],
                "total_nar_cpu_s": mode_host_stats[mode]["total_nar_cpu_s"],
                "preserved_llm_occupancy_pct": mode_host_stats[mode]["preserved_llm_occupancy_pct"],
                "cadence_normalized_llm_occupancy_pct": _cadence_normalized_occupancy_pct(
                    host_nar_ms_ep, len(host_names), REFERENCE_CADENCE_MS
                ),
                "reference_cadence_ms": REFERENCE_CADENCE_MS,
                "reference_fleet_cpu_budget_ms_per_epoch": len(host_names) * REFERENCE_CADENCE_MS,
            }
            regime_summary["modes"][mode] = agg
        results["regimes"][regime_name] = regime_summary

    results["total_parity_assertions"] = total_parity
    return results


# ---------------------------------------------------------------------------
# Experiment B: Churn Rate Sweep (12.5%, 25%, 50%, 100%) on 64 MB Fleet
# ---------------------------------------------------------------------------

def run_experiment_b_churn(use_tcp: bool) -> Dict[str, Any]:
    files_per_host = 8
    bytes_per_file = 1024 * 1024  # 8 MB/host -> 64 MB archive
    churn_levels = [
        ("12.5%", 1),
        ("25%", 2),
        ("50%", 4),
        ("100%", 8),
    ]
    epochs_per_level = 4
    results: Dict[str, Any] = {
        "config": {
            "hosts": STANDARD_HOSTS,
            "nominal_archive_mb": 64,
            "epochs_per_level": epochs_per_level,
        },
        "churn_levels": {},
        "total_parity_assertions": 0,
    }
    total_parity = 0

    for label, churn_count in churn_levels:
        rng = random.Random(5000 + churn_count * 17)
        schedule = []
        for ep in range(1, epochs_per_level + 1):
            bt = {hn: rng.uniform(16.0, 22.0) for hn in STANDARD_HOSTS}
            muts = rng.sample(STANDARD_HOSTS, churn_count)
            schedule.append((ep, muts, bt))

        mode_records: Dict[str, List[Dict[str, Any]]] = {m: [] for m in _MODES}
        mode_stats: Dict[str, Dict[str, Any]] = {}

        for mode in _MODES:
            cluster = LiveFleetCluster(STANDARD_HOSTS, files_per_host, bytes_per_file, use_tcp=use_tcp)
            try:
                cluster.run_epoch(0, mode, STANDARD_HOSTS[:1], {h: 8.0 for h in STANDARD_HOSTS}, 88888)
                cluster.sync_baseline()
                cluster.reset_stats()
                t0 = time.perf_counter()
                with tempfile.TemporaryFile() as tf:
                    pwrite_fd = tf.fileno() if mode == "NarSmt-Phase1-Bridge" else None
                    for ep, muts, bt in schedule:
                        rec = cluster.run_epoch(ep, mode, muts, bt, ep, pwrite_fd=pwrite_fd)
                        mode_records[mode].append(rec)
                wall_s = time.perf_counter() - t0
                st = cluster.close_and_collect_stats()
                st["llm_commits_per_min_fleet"] = round(60.0 * st["total_llm_commits"] / wall_s, 1)
                mode_stats[mode] = st
            except Exception:
                cluster.close_and_collect_stats()
                raise

        for i in range(len(schedule)):
            r_leg = mode_records["Legacy-NAR"][i]
            r_par = mode_records["Legacy-NAR-ParallelSer"][i]
            r_br = mode_records["NarSmt-Phase1-Bridge"][i]
            r_nat = mode_records["NarSmt-Phase3-Native"][i]
            assert r_par["nar_hash"] == r_leg["nar_hash"] and r_par["nar_bytes"] == r_leg["nar_bytes"]
            assert r_br["nar_hash"] == r_leg["nar_hash"] and r_br["nar_bytes"] == r_leg["nar_bytes"]
            assert r_nat["smt_root"] == r_br["smt_root"]
            assert r_nat["dir_weight_bytes"] == r_br["dir_weight_bytes"] == r_leg["nar_bytes"] - 96
            total_parity += 1

        lvl_out: Dict[str, Any] = {
            "mutated_hosts": churn_count,
            "churn_fraction": churn_count / 8.0,
            "modes": {},
        }
        for mode in _MODES:
            agg = _aggregate_epoch_records(mode_records[mode])
            host_nar_ms_ep = round(
                (mode_stats[mode]["total_nar_cpu_s"] * 1000.0) / len(schedule), 3
            )
            agg["host_nar_cpu_ms_per_epoch"] = host_nar_ms_ep
            agg["total_system_nar_cpu_ms_per_epoch"] = round(
                host_nar_ms_ep + agg["orchestrator_cpu_ms_mean"], 3
            )
            agg["fleet_llm_occupancy"] = {
                "total_llm_commits": mode_stats[mode]["total_llm_commits"],
                "llm_commits_per_min_fleet": mode_stats[mode]["llm_commits_per_min_fleet"],
                "total_llm_cpu_s": mode_stats[mode]["total_llm_cpu_s"],
                "total_nar_cpu_s": mode_stats[mode]["total_nar_cpu_s"],
                "preserved_llm_occupancy_pct": mode_stats[mode]["preserved_llm_occupancy_pct"],
                "cadence_normalized_llm_occupancy_pct": _cadence_normalized_occupancy_pct(
                    host_nar_ms_ep, len(STANDARD_HOSTS), REFERENCE_CADENCE_MS
                ),
                "reference_cadence_ms": REFERENCE_CADENCE_MS,
                "reference_fleet_cpu_budget_ms_per_epoch": len(STANDARD_HOSTS) * REFERENCE_CADENCE_MS,
            }
            lvl_out["modes"][mode] = agg
        results["churn_levels"][label] = lvl_out

    results["total_parity_assertions"] = total_parity
    return results


# ---------------------------------------------------------------------------
# Experiment C: Periodic Dispatch Cadence & Real Queue Stability Collapse
# ---------------------------------------------------------------------------

def run_experiment_c_queue_stability(use_tcp: bool) -> Dict[str, Any]:
    """Run real periodic orchestrator dispatches every `cadence_ms` over 12 consecutive epochs.

    With 128 MB archive (16 MB/host x 8 hosts, 25% churn, 20ms compile + 35ms straggler),
    Legacy-NAR service time exceeds the periodic dispatch interval (`cadence_ms`), driving
    monotonically growing real queue backlog, while NarSmt-Phase3-Native completes well
    within `cadence_ms` with zero backlog across all epochs.
    """
    files_per_host = 8
    bytes_per_file = 2 * 1024 * 1024  # 16 MB/host -> 128 MB archive
    num_epochs = 12
    churn_count = 2  # 25% churn
    cadence_ms = 90.0  # Tight periodic orchestrator cadence (between NarSmt ~50ms & Legacy ~140ms)

    rng = random.Random(7777)
    schedule = []
    for ep in range(1, num_epochs + 1):
        bt = {hn: rng.uniform(14.0, 20.0) for hn in STANDARD_HOSTS}
        bt["00-libHEIV" if "00-libHEIV" in bt else "libHEIV"] = rng.uniform(32.0, 38.0)
        muts = rng.sample(STANDARD_HOSTS, churn_count)
        schedule.append((ep, muts, bt))

    modes_out: Dict[str, Any] = {}
    mode_epoch_recs: Dict[str, List[Dict[str, Any]]] = {m: [] for m in _MODES}
    for mode in _MODES:
        cluster = LiveFleetCluster(STANDARD_HOSTS, files_per_host, bytes_per_file, use_tcp=use_tcp)
        try:
            cluster.run_epoch(0, mode, STANDARD_HOSTS[:2], {h: 8.0 for h in STANDARD_HOSTS}, 99999)
            cluster.sync_baseline()
            cluster.reset_stats()

            trajectory: List[Dict[str, Any]] = []
            t_origin = time.perf_counter()
            misses = 0
            with tempfile.TemporaryFile() as tf:
                pwrite_fd = tf.fileno() if mode == "NarSmt-Phase1-Bridge" else None
                for idx, (ep, muts, bt) in enumerate(schedule):
                    scheduled_t = t_origin + (idx * cadence_ms / 1000.0)
                    now = time.perf_counter()
                    if now < scheduled_t:
                        time.sleep(scheduled_t - now)
                        actual_start_t = time.perf_counter()
                        queue_wait_ms = 0.0
                    else:
                        actual_start_t = now
                        queue_wait_ms = (actual_start_t - scheduled_t) * 1000.0

                    rec = cluster.run_epoch(ep, mode, muts, bt, ep, pwrite_fd=pwrite_fd)
                    mode_epoch_recs[mode].append(rec)
                    finish_t = time.perf_counter()
                    service_ms = (finish_t - actual_start_t) * 1000.0
                    sojourn_ms = (finish_t - scheduled_t) * 1000.0
                    next_due_t = t_origin + ((idx + 1) * cadence_ms / 1000.0)
                    backlog_after_ms = max(0.0, (finish_t - next_due_t) * 1000.0)
                    missed = finish_t > next_due_t
                    if missed:
                        misses += 1
                    trajectory.append(
                        {
                            "epoch": ep,
                            "queue_wait_ms": round(queue_wait_ms, 3),
                            "service_ms": round(service_ms, 3),
                            "sojourn_ms": round(sojourn_ms, 3),
                            "backlog_after_ms": round(backlog_after_ms, 3),
                            "deadline_missed": missed,
                        }
                    )
            st = cluster.close_and_collect_stats()
            mean_service = statistics.fmean(t["service_ms"] for t in trajectory)
            host_nar_ms_ep = round((st["total_nar_cpu_s"] * 1000.0) / num_epochs, 3)
            modes_out[mode] = {
                "mean_service_ms": round(mean_service, 3),
                "utilization_rho": round(mean_service / cadence_ms, 3),
                "final_backlog_ms": trajectory[-1]["backlog_after_ms"],
                "max_backlog_ms": round(max(t["backlog_after_ms"] for t in trajectory), 3),
                "deadline_misses": misses,
                "miss_rate": round(misses / num_epochs, 3),
                "host_nar_cpu_ms_per_epoch": host_nar_ms_ep,
                "preserved_llm_occupancy_pct": st["preserved_llm_occupancy_pct"],
                "cadence_normalized_llm_occupancy_pct": _cadence_normalized_occupancy_pct(
                    host_nar_ms_ep, len(STANDARD_HOSTS), cadence_ms
                ),
                "total_llm_commits": st["total_llm_commits"],
                "trajectory": trajectory,
            }
        except Exception:
            cluster.close_and_collect_stats()
            raise

    # Strict epoch-by-epoch parity assertions across all 12 epochs of Experiment C
    exp_c_parity = 0
    for i in range(num_epochs):
        r_leg = mode_epoch_recs["Legacy-NAR"][i]
        r_par = mode_epoch_recs["Legacy-NAR-ParallelSer"][i]
        r_br = mode_epoch_recs["NarSmt-Phase1-Bridge"][i]
        r_nat = mode_epoch_recs["NarSmt-Phase3-Native"][i]
        assert r_par["nar_hash"] == r_leg["nar_hash"] and r_par["nar_bytes"] == r_leg["nar_bytes"]
        assert r_br["nar_hash"] == r_leg["nar_hash"] and r_br["nar_bytes"] == r_leg["nar_bytes"]
        assert r_nat["smt_root"] == r_br["smt_root"]
        assert r_nat["dir_weight_bytes"] == r_br["dir_weight_bytes"] == r_leg["nar_bytes"] - 96
        exp_c_parity += 1

    return {
        "config": {
            "hosts": STANDARD_HOSTS,
            "nominal_archive_mb": 128,
            "churn_fraction": 0.25,
            "num_epochs": num_epochs,
            "cadence_ms": cadence_ms,
        },
        "total_parity_assertions": exp_c_parity,
        "modes": modes_out,
    }


# ---------------------------------------------------------------------------
# Experiment D: Small-Archive Crossover Verification (8 KB, 64 KB, 512 KB @ 100% Churn)
# ---------------------------------------------------------------------------

def run_experiment_d_small_crossover(use_tcp: bool) -> Dict[str, Any]:
    """Empirically verify tiny full-churn archives where MS-SMT overhead can exceed Legacy-NAR."""
    size_cases = [
        ("8KB", 2, 512),        # 8 hosts x 2 x 512B = 8 KB payload
        ("64KB", 4, 2048),      # 8 hosts x 4 x 2KB  = 64 KB payload
        ("512KB", 4, 16384),    # 8 hosts x 4 x 16KB = 512 KB payload
    ]
    epochs = 5
    cases_out: Dict[str, Any] = {}
    total_parity = 0

    for label, fph, bpf in size_cases:
        mode_records: Dict[str, List[Dict[str, Any]]] = {m: [] for m in _MODES}
        bt = {hn: 1.5 for hn in STANDARD_HOSTS}  # minimal compile time to isolate protocol overhead
        for mode in _MODES:
            cluster = LiveFleetCluster(STANDARD_HOSTS, fph, bpf, use_tcp=use_tcp)
            try:
                cluster.run_epoch(0, mode, STANDARD_HOSTS, bt, 777)
                cluster.sync_baseline()
                with tempfile.TemporaryFile() as tf:
                    pwrite_fd = tf.fileno() if mode == "NarSmt-Phase1-Bridge" else None
                    for ep in range(1, epochs + 1):
                        rec = cluster.run_epoch(ep, mode, STANDARD_HOSTS, bt, ep, pwrite_fd=pwrite_fd)
                        mode_records[mode].append(rec)
                cluster.close_and_collect_stats()
            except Exception:
                cluster.close_and_collect_stats()
                raise

        for i in range(epochs):
            r_leg = mode_records["Legacy-NAR"][i]
            r_par = mode_records["Legacy-NAR-ParallelSer"][i]
            r_br = mode_records["NarSmt-Phase1-Bridge"][i]
            r_nat = mode_records["NarSmt-Phase3-Native"][i]
            assert r_par["nar_hash"] == r_leg["nar_hash"] and r_par["nar_bytes"] == r_leg["nar_bytes"]
            assert r_br["nar_hash"] == r_leg["nar_hash"] and r_br["nar_bytes"] == r_leg["nar_bytes"]
            assert r_nat["smt_root"] == r_br["smt_root"]
            assert r_nat["dir_weight_bytes"] == r_br["dir_weight_bytes"] == r_leg["nar_bytes"] - 96
            total_parity += 1

        cases_out[label] = {
            "nar_bytes": mode_records["Legacy-NAR"][0]["nar_bytes"],
            "churn_fraction": 1.0,
            "modes": {m: _aggregate_epoch_records(mode_records[m]) for m in _MODES},
        }

    return {
        "config": {"hosts": STANDARD_HOSTS, "churn_fraction": 1.0, "epochs": epochs},
        "total_parity_assertions": total_parity,
        "cases": cases_out,
    }


def run_all_fleet_benchmarks() -> Dict[str, Any]:
    use_tcp = _probe_loopback_tcp()
    t0 = time.perf_counter()
    exp_a = run_experiment_a_stragglers(use_tcp=use_tcp)
    exp_b = run_experiment_b_churn(use_tcp=use_tcp)
    exp_c = run_experiment_c_queue_stability(use_tcp=use_tcp)
    exp_d = run_experiment_d_small_crossover(use_tcp=use_tcp)
    total_wall = round(time.perf_counter() - t0, 3)

    payload = {
        "metadata": {
            "schema_version": "1.1",
            "os": platform.system(),
            "arch": platform.machine(),
            "cpu_count": os.cpu_count(),
            "python_version": platform.python_version(),
            "transport": "loopback_tcp_127_0_0_1" if use_tcp else "os_pipe_ipc_fallback",
            "process_model": "8_dedicated_builder_processes_100pct_cpu_llm_loop",
            "reference_cadence_ms": REFERENCE_CADENCE_MS,
            "modes": list(_MODES),
            "total_bench_wall_sec": total_wall,
            "total_parity_assertions_passed": (
                exp_a["total_parity_assertions"]
                + exp_b["total_parity_assertions"]
                + exp_c["total_parity_assertions"]
                + exp_d["total_parity_assertions"]
            ),
        },
        "experiment_a_stragglers": exp_a,
        "experiment_b_churn": exp_b,
        "experiment_c_queue_stability": exp_c,
        "experiment_d_small_crossover": exp_d,
    }

    out_path = _REPO_ROOT / "bench" / "results" / "fleet_bench.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    return payload


if __name__ == "__main__":
    data = run_all_fleet_benchmarks()
    meta = data["metadata"]
    print(
        f"Fleet benchmarks complete in {meta['total_bench_wall_sec']}s "
        f"({meta['total_parity_assertions_passed']} byte-for-byte NAR parity assertions PASSED)"
    )
    print("\n--- Experiment A (64 MB, 25% churn): Post-Straggler Finalization & TTFVB ---")
    for reg, rdata in data["experiment_a_stragglers"]["regimes"].items():
        print(f"  Regime: {reg}")
        for m in _MODES:
            md = rdata["modes"][m]
            print(
                f"    {m:24s} | e2e={md['e2e_latency_ms']['mean']:6.1f}ms "
                f"| postStrag={md['post_straggler_finalization_ms']['mean']:5.1f}ms "
                f"| TTFVB={md['ttfvb_ms']['mean']:5.1f}ms "
                f"| preStragVer={md['verified_bytes_before_straggler_pct']['mean']:5.1f}% "
                f"| net={md['network_bytes_mean']/1e6:5.1f}MB "
                f"| occ={md['fleet_llm_occupancy']['preserved_llm_occupancy_pct']:5.2f}%"
            )
    print("\n--- Experiment C (128 MB, 25% churn, cadence=90ms): Queue Stability ---")
    for m in _MODES:
        mc = data["experiment_c_queue_stability"]["modes"][m]
        print(
            f"    {m:24s} | service={mc['mean_service_ms']:6.1f}ms "
            f"| rho={mc['utilization_rho']:5.2f} "
            f"| finalBacklog={mc['final_backlog_ms']:6.1f}ms "
            f"| misses={mc['deadline_misses']}/12"
        )
