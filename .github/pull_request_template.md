<!-- SPDX-License-Identifier: MIT -->
## Summary
Describe the changes introduced by this pull request and link any relevant issue in this repository's Issues.

## Verification Checklist
- [ ] `make lint` passes (Python syntax, comment-stripped Lean proof hygiene, SPDX headers, valid SVG XML)
- [ ] `make test` passes (Python–Lean wire parity + negative cryptographic checks + dataset integrity)
- [ ] `lake build` and `lake exe nar-sim` pass with zero errors and zero warnings
- [ ] `make verify-axioms` confirms only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
- [ ] No personal paths, workstation hostnames, or non-noreply emails introduced
- [ ] `DESIGN.md` / `BENCHMARKS.md` / `CHANGELOG.md` updated if public theorems or benchmark numbers changed
