<!-- SPDX-License-Identifier: MIT -->

# Changelog

All notable changes to `nix-nar-compose` are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [0.1.0] - 2026-12-07

### Added
- **Lean 4.36.0 Zero-Dependency Formal Verification Suite (`NarDistributed/`, 285 verified theorems, 0 `sorry`, 0 custom axioms, 0 `native_decide`):**
  - `NarDistributed/NarSpec.lean`: Exact byte-level `nix-archive-1` specification, 8-byte alignment, strict entry/archive lower bounds, unsigned-byte lexicographic total order, verified streaming decoder `parseNar`, canonical round-trip `parseNar_serializeNar`, and archive wire injectivity (`serializeNar_injective`).
  - `NarDistributed/FunctionalAnalysis.lean`: Complete Q1 functional-analytic dichotomy — free-monoid sharded serialization (`parallel_shard_serialization`), discrete Volterra offset operator & unbounded strictly-sorted Fréchet perturbation mass (`perturbation_mass_unbounded`, `open_world_offset_uncomputable`), constructive pigeonhole & bijective Davies–Meyer non-factorizability (`md_no_combiner_of_entanglement`, `bijective_davies_meyer_no_combiner`), 8B/64B phase misalignment, and exponential tree-reduction span vs. Merkle–Damgård serial depth bounds (`exponential_span_gap`, `pram_sharded_span_bound`).
  - `NarDistributed/MsSmt.lean`: Canonical Merkle-Sum Sparse Merkle Tree (Axioms I, III, IV), sequencing-independent `buildSmt_perm_invariant`, disjoint Abelian monoid `merge`, inclusion & non-inclusion soundness and `CollisionFree` completeness (`symHashSpec_collisionFree`), full-tree non-equivocation (`rootHash_injective`, `rootHash_tamper_evident`), and `proofLeftOffset_eq_strictlySmallerSum`.
  - `NarDistributed/LexOrderBridge.lean`: 9-bit prefix-free lexicographic key isomorphism (`encodeLexKey_strict_mono`, `encodeLexKey_injective`), exact legacy NAR weight & byte-stream equivalence, out-of-order untrusted scatter-gather reconstruction (`scatterGatherVerified_reconstructs_exact_nar`), and arbitrary-depth multi-level nested directory offset composition (`nestedProofLeftOffset_nar_slice`, `verifiedNestedProof_nar_drop_take`).
  - `NarDistributed/Sha256.lean`: Prime-derived pure-Lean FIPS 180-4 SHA-256 kernel-verified via `decide` on official NIST test vectors (`""`, `"abc"`, 448-bit).
  - `NarDistributed/KaldorHicks.lean`: Constructive budget-balanced Kaldor–Hicks $\iff$ Pareto equivalence (`kaldorHicks_to_pareto_via_compensation`), zero-breaking additive `.narinfo` extension thresholds (`softFork_zero_legacy_loss`, `softFork_maintainer_grant_is_pareto`), small-artifact overhead honesty (`smallArtifact_not_kaldorHicks`), and concrete 100 MB closure witness (`realisticNixUpgrade_pareto_via_grant`).
  - `NarDistributed/FleetQueueing.lean`: Distributed full-occupancy LLM builder fleet theorems — `legacy_epoch_latency_lower_bound`, `legacy_streaming_lex_first_lower_bound`, multi-host $\lceil \log_2 M \rceil$ tree-reduction speedup (`narsmt_tree_reduction_strictly_faster_than_legacy`), adversarial `00-libHEIV` / `a-openssh` Head-of-Line blocking witness (`lex_first_openssh_libHEIV_witness`), unconditional heavy-tail Lindley burst bounds (`traceBacklog_ge_total_excess`, `heavy_tail_burst_unbounded`), partial-churn CPU-tax reduction (`occupancy_cpu_tax_reduction`), and 100%-churn crossover (`full_churn_crossover_legacy_wins`).
- **Executable Distributed Simulator (`Main.lean`, `lake exe nar-sim`):**
  - Verifies 4-host scrambled-order merge topologies, inclusion/non-inclusion/tamper checks, out-of-order scatter-gather reconstruction matching real SHA-256 `narHash`, 2-level nested directory byte slices, `parseNar` round-trip, and Kaldor–Hicks additive-extension maintainer grant.
- **Cryptographic Protocol Specification (`DESIGN.md`):**
  - Full `NAR-MS-SMT v1` specification grounded in Axioms I–V (domain-separated tagged hashes, 9-bit prefix-free key codec, compressed wire proofs, nested directory & sub-file chunk offset composition, `NarSync` delta-sync RPCs, Dolev–Yao threat model, 1-to-1 Lean cross-reference table, and 4-phase Kaldor–Hicks Nix upstreaming roadmap).
- **Empirical Distributed Fleet Benchmark Suite (`bench/`, `BENCHMARKS.md`):**
  - `bench/nar_protocol.py`: Bit-exact Python `nix-archive-1` & `NAR-MS-SMT v1` implementation passing Lean 4 parity + 12 negative cryptographic security assertions (64-bit overflow, non-monotonic split levels, tampering).
  - `bench/microbench.py`, `bench/fleet_bench.py`, `bench/scale_sim.py`, `bench/report_charts.py`, `bench/run_all.py`: Tier 1 host hardware calibration (exact Student-$t$ CIs), Tier 2 real 8-process loopback TCP 100%-CPU LLM fleet benchmarks (`103/103` dynamic parity assertions, cadence-normalized occupancy), Tier 3 hardware-calibrated global scale DES (`8 KB → 50 GB`, `4 → 128` hosts, strictly monotonic 0-RTT & 1-RTT crossovers, unclamped signed Kaldor–Hicks surplus), and 5 pure-Python SVG charts.
- **Public FOSS Governance & Supply-Chain Hardening:**
  - `README.md`, `LICENSE` (MIT), `CONTRIBUTING.md`, `CODE_OF_CONDUCT.md` (Contributor Covenant v2.1), `SECURITY.md`, `CHANGELOG.md`, POSIX-safe `Makefile`, `.gitignore`, `.gitattributes`, SHA-pinned GitHub Actions CI, Dependabot, and issue/PR templates.
