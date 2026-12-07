---
name: Bug report
about: Report a defect in the Lean 4 proofs, protocol spec, or benchmark harness
title: "[bug] "
labels:
  - bug
assignees: ""
---
<!-- SPDX-License-Identifier: MIT -->

## Summary
A concise description of the bug or discrepancy.

## Component
- [ ] Lean 4 formalization (`NarDistributed/*.lean`, `Main.lean`)
- [ ] Protocol specification (`DESIGN.md`)
- [ ] Benchmark & simulator suite (`bench/*.py`, `BENCHMARKS.md`)
- [ ] Build / CI (`Makefile`, `.github/workflows/ci.yml`)

## Reproduction Steps
1. Command executed (e.g. `lake build`, `lake exe nar-sim`, `python3 bench/run_all.py`)
2. Observed output
3. Expected output

## Environment
- OS & architecture:
- Lean toolchain (`lean --version`):
- Python version (`python3 --version`):
