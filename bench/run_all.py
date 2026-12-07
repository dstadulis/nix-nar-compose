#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Single reproducible entrypoint for the distributed NAR benchmark suite.

Executes the full empirical pipeline in order, verifying exit codes and
output artifact integrity at every stage:
  1. Wire-parity self-test (`bench/nar_protocol.py` vs Lean 4 `nar-sim` digests)
  2. Real host microbenchmarks (`bench/microbench.py` -> `microbench.json`)
  3. Real multi-process LLM builder fleet benchmark (`bench/fleet_bench.py` -> `fleet_bench.json`)
  4. Hardware-calibrated discrete-event scale simulator (`bench/scale_sim.py` -> `scale_sim.json` + CSVs)
  5. Pure-Python publication SVG chart generator (`bench/report_charts.py` -> 5 verified SVGs)
"""

from __future__ import annotations

import json
import subprocess
import sys
import time
import xml.etree.ElementTree as ET
from pathlib import Path


ROOT_DIR = Path(__file__).resolve().parent.parent
BENCH_DIR = ROOT_DIR / "bench"
RESULTS_DIR = BENCH_DIR / "results"
CHARTS_DIR = BENCH_DIR / "charts"

REQUIRED_JSONS = [
    RESULTS_DIR / "microbench.json",
    RESULTS_DIR / "fleet_bench.json",
    RESULTS_DIR / "scale_sim.json",
]

REQUIRED_CSVS = [
    RESULTS_DIR / "scale_sweep.csv",
    RESULTS_DIR / "host_scaling.csv",
    RESULTS_DIR / "queue_cadence.csv",
    RESULTS_DIR / "kaldor_hicks_surplus.csv",
]

REQUIRED_SVGS = [
    CHARTS_DIR / "01_latency_breakdown.svg",
    CHARTS_DIR / "02_tail_latency_straggler.svg",
    CHARTS_DIR / "03_epoch_queue_backlog.svg",
    CHARTS_DIR / "04_bandwidth_and_llm_occupancy.svg",
    CHARTS_DIR / "05_global_scale_crossover.svg",
]


def run_step(label: str, cmd: list[str]) -> float:
    print("=" * 72)
    print(f"[run_all] STEP: {label}")
    print(f"[run_all] CMD : {' '.join(cmd)}")
    print("=" * 72, flush=True)
    t0 = time.perf_counter()
    proc = subprocess.run(cmd, cwd=str(ROOT_DIR))
    elapsed = time.perf_counter() - t0
    if proc.returncode != 0:
        print(
            f"[run_all] FAIL: '{label}' exited with code {proc.returncode} after {elapsed:.2f}s",
            file=sys.stderr,
        )
        sys.exit(proc.returncode)
    print(f"[run_all] PASS: '{label}' completed in {elapsed:.2f}s\n", flush=True)
    return elapsed


def verify_artifacts() -> None:
    print("=" * 72)
    print("[run_all] STEP: Artifact Integrity & Well-Formedness Verification")
    print("=" * 72)

    for jp in REQUIRED_JSONS:
        if not jp.exists():
            raise FileNotFoundError(f"Missing required JSON output: {jp}")
        data = json.loads(jp.read_text(encoding="utf-8"))
        if not isinstance(data, dict) or not data:
            raise ValueError(f"JSON output is empty or invalid object: {jp}")
        print(f"  [OK] JSON {jp.relative_to(ROOT_DIR)} ({jp.stat().st_size:,} B)")

    for cp in REQUIRED_CSVS:
        if not cp.exists():
            raise FileNotFoundError(f"Missing required CSV output: {cp}")
        lines = cp.read_text(encoding="utf-8").strip().splitlines()
        if len(lines) < 2:
            raise ValueError(f"CSV output has no data rows: {cp}")
        print(f"  [OK] CSV  {cp.relative_to(ROOT_DIR)} ({len(lines) - 1} data rows)")

    for sp in REQUIRED_SVGS:
        if not sp.exists():
            raise FileNotFoundError(f"Missing required SVG chart: {sp}")
        raw = sp.read_text(encoding="utf-8")
        root = ET.fromstring(raw)
        if not root.tag.endswith("svg"):
            raise ValueError(f"SVG root element invalid in {sp}: {root.tag}")
        if "SPDX-License-Identifier: MIT" not in raw:
            raise ValueError(f"Missing SPDX header in {sp}")
        print(f"  [OK] SVG  {sp.relative_to(ROOT_DIR)} ({sp.stat().st_size:,} B, valid XML)")


def main() -> int:
    py = sys.executable
    t_total = time.perf_counter()

    steps = [
        ("1/5 Wire-Parity Self-Test (nar_protocol.py vs Lean 4 nar-sim)", [py, "bench/nar_protocol.py"]),
        ("2/5 Host Microbenchmarks (microbench.py)", [py, "bench/microbench.py"]),
        ("3/5 Multi-Process LLM Fleet Benchmark (fleet_bench.py)", [py, "bench/fleet_bench.py"]),
        ("4/5 Hardware-Calibrated Scale DES Simulator (scale_sim.py)", [py, "bench/scale_sim.py"]),
        ("5/5 Publication SVG Chart Generation (report_charts.py)", [py, "bench/report_charts.py"]),
    ]

    timings: list[tuple[str, float]] = []
    for label, cmd in steps:
        dt = run_step(label, cmd)
        timings.append((label, dt))

    verify_artifacts()

    total_dt = time.perf_counter() - t_total
    print("\n" + "=" * 72)
    print(f"[run_all] ALL 5 PIPELINE STAGES & ARTIFACT CHECKS PASSED in {total_dt:.2f}s")
    for label, dt in timings:
        print(f"  - {label}: {dt:.2f}s")
    print("=" * 72)
    return 0


if __name__ == "__main__":
    sys.exit(main())
