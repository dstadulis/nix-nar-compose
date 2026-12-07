<!-- SPDX-License-Identifier: MIT -->

# nix-nar-compose

> **Distributed Nix Archive (`nix-archive-1`) Composition via `NAR-MS-SMT v1`**  
> *Zero-Dependency Lean 4.36.0 Formal Proofs, Cryptographic Protocol Specification, Executable SHA-256 Simulator, and Full-Occupancy Fleet Benchmarks*

`nix-nar-compose` investigates two foundational systems and cryptography questions for the Nix Archive wire format (`nix-archive-1`, `doc/manual/source/protocols/nix-archive/index.md`):

1. **Q1 — Lexicographic & Cryptographic Distribution Limits:** *Does lexicographic ordering functionally constrain sub-functions of NAR generation from being distributed outside a single core or CPU?*
2. **Q2 — Merkle-Sum Sparse Merkle Tree Composition:** *Does composing archive elements inside a Sparse Merkle Tree enable sequencing-independent, opportunistic distributed NAR composition across heterogeneous compute?*

Every mathematical claim is machine-checked in pure Lean 4.36.0 (**7 modules, 285 public theorems, 0 `sorry`, 0 custom axioms, 0 `native_decide`**), cross-verified bit-for-bit against an independent Python wire engine, and stress-tested on a real multi-process 100%-CPU LLM builder fleet (`openssh`, `libHEIV`, `openssl`, `ffmpeg`, `llvm-core`, `glibc`, `rust-std`, `zlib`).

---

## Executive Summary

### Answer to Q1: Exact Functional-Analytic Dichotomy

- **Subtree NAR byte serialization ($\varphi$) is embarrassingly parallel:** Directory-entry serialization is a **free-monoid homomorphism** (`serializeDirEntries (xs ++ ys) = serializeDirEntries xs ++ serializeDirEntries ys`), so independent files, shards, and subtrees serialize across arbitrary cores or hosts with zero coordination (`parallel_shard_serialization`).
- **Two strict sequential barriers remain in legacy `nix-archive-1`:**
  1. **Open-World Lexicographic Byte Offsets ($\operatorname{off}_D$):** Computing canonical entry offsets is a non-local **discrete Volterra prefix-sum operator** with unbounded linear discrete Fréchet perturbation mass ($\ge 160m$ bytes per prepended minimal entry). No local predictor can determine final NAR offsets before global directory closure (`open_world_offset_uncomputable`).
  2. **Legacy Integrity Hashing (`narHash = SHA256(NAR)`):** SHA-256 is a **Merkle–Damgård left-fold** over a Davies–Meyer compression function. By finite pigeonhole non-injectivity and state-message entanglement (compounded by 8-byte NAR vs. 64-byte SHA-256 block phase misalignment), **no associative binary combiner exists** (`md_no_combiner_of_entanglement`, `bijective_davies_meyer_no_combiner`), locking legacy `narHash` to a single $\Theta(N)$ sequential chain.

### Answer to Q2: `NAR-MS-SMT v1` — Five Axioms from First Principles

Rather than starting from an ad-hoc tree format, `NAR-MS-SMT v1` is uniquely forced by **five concrete systems and algebraic axioms** (detailed in [`DESIGN.md`](DESIGN.md) §1.2 & §3):

1. **Axiom I — Order-Independent Composition (Abelian Partial Monoid):** Asynchronous multi-host assembly without a global sort barrier requires a commutative, associative disjoint merge $(\mathcal{T}, \oplus, \varnothing)$, selecting a deterministic key-indexed sparse/radix Merkle tree over insertion-order-sensitive trees (`buildSmt_perm_invariant`, `merge_comm`, `merge_assoc`).
2. **Axiom II — Lexicographic Order Isomorphism (9-Bit Prefix-Free Radix Keying):** Hash-keyed SMTs destroy `nix-archive-1` entry order; encoding bounded filenames via `encodeLexKey` (`true :: bits8MSB(b)` with `false` padding) preserves strict unsigned-byte lexicographic order so tree traversal equals exact `nix-archive-1` order (`encodeLexKey_strict_mono`, `mssmt_inorder_eq_nar_dir_bytes`).
3. **Axiom III — Additive Byte-Mass Conservation & Offset Algebra (Discrete Volterra Inversion):** Because `nix-archive-1` places entry $k$ at prefix-sum byte offset $C_{\mathrm{hdr}} + \sum_{k' <_{\mathrm{lex}} k} |\mathrm{entry}(k')|$, binding exact additive byte weights $w(L,R) = w(L) + w(R)$ into every branch digest $H(h_L \mathbin{\Vert} h_R \mathbin{\Vert} \mathrm{u64be}(w_L + w_R))$ simultaneously yields (a) pre-download `NarSize` conservation preventing archive bombs (`rootHash_injective`, `rootHash_tamper_evident`) and (b) $O(D)$ proof-derived byte offsets (`proofLeftOffset`) for out-of-order `os.pwrite` reconstruction of byte-exact legacy NARs (`proofLeftOffset_eq_strictlySmallerSum`, `scatterGatherVerified_reconstructs_exact_nar`, `verifiedNestedProof_nar_drop_take`).
4. **Axiom IV — Explicit Empty-Subtree Completeness (Authenticated Set Reconciliation):** Canonical empty-subtree digests yield compact $O(D)$ non-inclusion proofs alongside inclusion proofs (`verifyProof_complete_inclusion`, `verifyProof_complete_non_inclusion`), turning epoch synchronization between builders, orchestrators, and binary caches into $O(k \log N)$ **authenticated subtree delta sync** rather than $O(N)$ full-archive transfers.
5. **Axiom V — Zero-Breaking Additive Deployment (Kaldor–Hicks-to-Pareto Bridge):** Optional `.narinfo` fields ignored by unmodified `libstore/nar-info.cc` clients guarantee $\Delta U_{\mathrm{legacy}} = 0$, converting aggregate distributed efficiency gains into a non-disruptive phased Nix upgrade path (`softFork_zero_legacy_loss`, `softFork_maintainer_grant_is_pareto`).

> **Honest Cryptographic Boundary:** No tree commitment can bypass the single linear `SHA-256` pass needed to produce a legacy flat `narHash`. `NAR-MS-SMT v1` decouples distributed build composition, delta transfer, and out-of-order disk placement immediately (Phases 0–2) and retires the sequential `narHash` pass cleanly via an opt-in RFC 0062 content-addressing mode (Phase 3).

For the complete formal analysis, wire specification, `NarSync` delta-sync RPCs, and threat model, see **[`DESIGN.md`](DESIGN.md)**.

---

## Lean 4.36.0 Formal Proof Suite (285 Verified Theorems)

All proofs compile with zero external dependencies (`Init`/`Std` only, **no Mathlib**), **0 `sorry`**, **0 custom axioms** (audited via `#print axioms` to use exclusively `[Classical.choice, Quot.sound, propext]`), and **0 `native_decide`**:

| Module | Scope & Flagship Verified Theorems |
| :--- | :--- |
| [`NarDistributed/NarSpec.lean`](NarDistributed/NarSpec.lean) | Exact `nix-archive-1` byte framing (`24/56/16` B), 8-byte alignment, strict `≥ 160` B entry bound, `byteListLt` total order, verified streaming decoder `parseNar`, round-trip `parseNar_serializeNar`, and canonical wire injectivity (`serializeNar_injective`). |
| [`NarDistributed/FunctionalAnalysis.lean`](NarDistributed/FunctionalAnalysis.lean) | Q1 dichotomy: free-monoid sharded serialization (`parallel_shard_serialization`), discrete Volterra offset & unbounded Fréchet sensitivity (`perturbation_mass_unbounded`, `open_world_offset_uncomputable`), constructive pigeonhole & bijective Davies–Meyer non-factorizability (`md_no_combiner_of_entanglement`, `bijective_davies_meyer_no_combiner`), 8B/64B phase shift, and exponential tree-span vs. serial-depth gap (`exponential_span_gap`, `pram_sharded_span_bound`). |
| [`NarDistributed/MsSmt.lean`](NarDistributed/MsSmt.lean) | Canonical `Smt` with `mkBranch`, sequencing-independent `buildSmt_perm_invariant`, Abelian monoid `merge` (`merge_comm`, `merge_assoc`, `sumWeight_merge`), inclusion/non-inclusion soundness & `CollisionFree` completeness (`symHashSpec_collisionFree`), full-tree non-equivocation (`rootHash_injective`, `rootHash_tamper_evident`), and `proofLeftOffset_eq_strictlySmallerSum`. |
| [`NarDistributed/LexOrderBridge.lean`](NarDistributed/LexOrderBridge.lean) | 9-bit prefix-free lexicographic order isomorphism (`encodeLexKey_strict_mono`, `encodeLexKey_injective`), exact NAR weight & inorder equivalence, out-of-order untrusted scatter-gather reconstruction (`scatterGatherVerified_reconstructs_exact_nar`), and arbitrary-depth nested directory offset composition (`nestedProofLeftOffset_nar_slice`, `verifiedNestedProof_nar_drop_take`). |
| [`NarDistributed/Sha256.lean`](NarDistributed/Sha256.lean) | Pure-Lean prime-derived FIPS 180-4 SHA-256 (`first64Primes_valid`) verified against official NIST vectors (`""`, `"abc"`, 448-bit) by kernel `decide`. |
| [`NarDistributed/KaldorHicks.lean`](NarDistributed/KaldorHicks.lean) | Constructive budget-balanced Kaldor–Hicks $\iff$ Pareto equivalence (`kaldorHicks_to_pareto_via_compensation`), zero-breaking additive `.narinfo` extension thresholds (`softFork_zero_legacy_loss`, `softFork_maintainer_grant_is_pareto`), small-artifact overhead honesty (`smallArtifact_not_kaldorHicks`), and concrete 100 MB closure witness (`realisticNixUpgrade_pareto_via_grant`). |
| [`NarDistributed/FleetQueueing.lean`](NarDistributed/FleetQueueing.lean) | Distributed fleet queueing & Head-of-Line formalization: `legacy_epoch_latency_lower_bound`, `legacy_streaming_lex_first_lower_bound`, multi-host $\lceil \log_2 M \rceil$ tree-reduction speedup (`narsmt_tree_reduction_strictly_faster_than_legacy`), `lex_first_openssh_libHEIV_witness`, unconditional heavy-tail Lindley burst bounds (`traceBacklog_ge_total_excess`, `heavy_tail_burst_unbounded`), `occupancy_cpu_tax_reduction`, and `full_churn_crossover_legacy_wins`. |
| [`Main.lean`](Main.lean) | Executable `nar-sim` proving 4-host scrambled-order merge invariance, inclusion/non-inclusion/tamper checks, out-of-order scatter-gather legacy NAR parity, 2-level nested directory byte-slice extraction, and `parseNar` round-trip with real FIPS 180-4 SHA-256. |

---

## Distributed Full-Occupancy LLM Builder Fleet Benchmarks

We benchmark a fleet of **100%-CPU-occupied LLM feature-builder hosts** (`openssh`, `libHEIV`, `openssl`, `ffmpeg`, `llvm-core`, `glibc`, `rust-std`, `zlib`) receiving periodic NAR epoch snapshot dispatches across both **real 8-process loopback TCP execution** (`103/103` dynamic byte-for-byte NAR & `narHash` parity assertions passed; `12/12` negative overflow/tamper security checks passed) and **hardware-calibrated discrete-event scale projections** (`8 KB → 50 GB`, `4 → 128` hosts).

| Metric | Workload | `Legacy-NAR` | `NarSmt-Phase1-Bridge` | `NarSmt-Phase3-Native` |
| :--- | :--- | :---: | :---: | :---: |
| **Adv. Lex-First Straggler (`00-libHEIV`)** | Real 8-proc TCP, 64 MB, 25% churn ($n=15$) | `146.40 ms` (`0.0%` pre-strag) | `151.06 ms` (`87.5%` pre-strag, `17.14 ms` TTFVB) | **`122.10 ms`** (`9.25 ms` post-strag, **`17.02 ms` TTFVB**) |
| **Unchanged Heavy-Tail Straggler** | Real 8-proc TCP, 64 MB, 25% churn ($n=15$) | `33.70 ms` post-strag | `28.95 ms` post-strag | **`0.20 ms` post-strag (`168.5×` faster)** |
| **Periodic Queue Stability (`ΔT = 90 ms`)** | Real 8-proc TCP, 128 MB, 12 epochs | $\rho = 1.498$, **`538.21 ms` backlog** (`100%` miss) | $\rho = 1.154$, `166.25 ms` backlog (`100%` miss) | **$\rho = 0.545$, `0.00 ms` backlog (`0%` miss)** |
| **Low-Churn Wire & LLM Velocity (`12.5%`)** | Real 8-proc TCP, 64 MB | `67.11 MB`, `97.93%` norm. LLM occ | **`8.39 MB`** (`8×` $\downarrow$), **`99.22%`** norm. occ | **`8.39 MB`**, **`99.28%`** norm. occ (`5.04×` less CPU) |
| **Hyperscale WAN Projection (`1 GB` / `50 GB`)** | Calibrated DES, 16 hosts, 1 Gbps/45 ms, 10% churn | `9.10 s` / `452.57 s` | `0.93 s` / `44.23 s` (`10×` less egress) | **`0.91 s` (`9.96×`) / `43.16 s` (`10.48×`, `+$967/d`)** |
| **Honest Crossover Where `Legacy-NAR` Wins** | Tiny / 100%-churn workloads | **Wins at `8–64 KB` loopback** & `< 81 KB` DC / `< 12.6 KB` WAN (0-RTT) | Overhead dominates `< 512 KB` | Strictly monotonic break-even in churn; bypass below `128 KB` |

![Epoch Latency Breakdown](bench/charts/01_latency_breakdown.svg)

![Periodic Epoch Queue Backlog](bench/charts/03_epoch_queue_backlog.svg)

![Global Scale Sweep and Break-Even Crossover](bench/charts/05_global_scale_crossover.svg)

Full methodology, exact Student-$t$ confidence intervals, adversarial `a-openssh` / `00-libHEIV` straggler sweeps, Piggybacked 0-RTT vs. Cold Stateless 1-RTT crossovers, and signed Kaldor–Hicks stakeholder surplus tables are documented in **[`BENCHMARKS.md`](BENCHMARKS.md)**.

---

## Quickstart & Reproducibility

### Prerequisites
- **Lean 4.36.0** (pinned in [`lean-toolchain`](lean-toolchain); install via `elan`)
- **Python 3.10+** (standard library only — **zero external pip packages**)

### Run Everything Locally

```bash
# 0. Clone the repository
git clone https://github.com/dstadulis/nix-nar-compose.git
cd nix-nar-compose

# 1. Build all 7 Lean 4 modules (0 sorry, 0 warnings)
lake build

# 2. Execute the verified FIPS 180-4 SHA-256 distributed NAR / MS-SMT simulator
lake exe nar-sim

# 3. Run full Python wire-parity + 12 security checks, microbenchmarks,
#    8-process TCP fleet benchmarks, calibrated DES sweeps, and SVG chart generation
python3 bench/run_all.py

# 4. Run the unified verification & hygiene suite (lint + parity tests + Lean axiom audit)
make audit
```

### `Makefile` Targets

| Target | Action |
| :--- | :--- |
| `make build` | Compile all 7 Lean 4 modules and `nar-sim` (`lake build`) |
| `make sim` | Run `lake exe nar-sim` end-to-end verification |
| `make verify-axioms` | `build` + `#print axioms` audit across all 285 public theorems in all 7 modules (standard axioms only) |
| `make test-proto` | Run `bench/nar_protocol.py` (bit-for-bit Lean wire parity & 12 negative cryptographic security checks) |
| `make lint` | Python `py_compile`, comment-stripping Lean forbidden-construct scan, SVG XML well-formedness, and SPDX header verification |
| `make test` | `test-proto` plus tracked JSON/CSV benchmark dataset integrity checks |
| `make audit` | Full local pre-publication verification (`lint`, `test`, `build`, `sim`, `verify-axioms`) |
| `make bench` | Re-run full reproducible benchmark & SVG pipeline (`python3 bench/run_all.py`) |
| `make clean` | Remove build caches (`.lake/`, `bench/__pycache__/`) while preserving tracked datasets/charts |

---

## Kaldor–Hicks 4-Phase Zero-Breaking Nix Upstreaming Plan

Rather than proposing a breaking replacement of `nix-archive-1`, [`DESIGN.md`](DESIGN.md) (§7) specifies an **additive, backwards-compatible extension path** ($\Delta U_{\mathrm{legacy}} = 0$, Axiom V) turning ecosystem-wide surplus into a strict Pareto improvement:

- **Phase 0 — Shadow `.narinfo` Extension & Static Authenticated Index:** Append optional `NarSmtSpec`, `NarSmtRoot`, `NarSmtURL`, and `NarSmtSig` (Ed25519 over v2 fingerprint) to `.narinfo`. Unmodified Nix `libstore/nar-info.cc` clients ignore unknown fields verbatim ($\Delta U_{\mathrm{legacy}} = 0$).
- **Phase 1 — Dual-Commitment Opportunistic Scatter-Gather:** Upgraded substituters fetch entries/chunks out-of-order from P2P peers/CDNs, verify compressed MS-SMT proofs, `pwrite` via `proofLeftOffset`, and verify legacy `NarHash`.
- **Phase 2 — Authenticated $O(k \log N)$ Subtree Delta Sync & Snix/Tvix `castore` Bridge:** Binary caches and CI fleets reconcile only changed subtrees via `NarSync` RPCs and serve legacy NARs, `NAR-MS-SMT v1` proofs, and `castore` gRPC from one deduplicated blob store.
- **Phase 3 — Upstream Nix RFC (RFC 0062 Extension):** Add opt-in `recursive-ms-smt-v1` CA ingestion mode alongside `flat` and `recursive`, retiring the $\Theta(N)$ sequential `narHash` bottleneck for new CA derivations while preserving legacy FODs indefinitely.

---

## Repository Layout

```text
.
├── DESIGN.md                        # Formal functional analysis, NAR-MS-SMT v1 spec, threat model & Nix RFC plan
├── BENCHMARKS.md                    # Real 8-process fleet measurements, DES scale sweeps & Lean theorem mapping
├── lean-toolchain                   # Pinned Lean 4.36.0 toolchain
├── lakefile.toml                    # Zero-dependency Lake package config (v0.1.0)
├── NarDistributed.lean              # Root Lean library re-exporting all 7 modules
├── Main.lean                        # Executable SHA-256 distributed NAR / MS-SMT simulator (nar-sim)
├── NarDistributed/
│   ├── NarSpec.lean                 # Byte-level nix-archive-1 spec, parseNar decoder & wire injectivity
│   ├── FunctionalAnalysis.lean      # Q1 dichotomy: free-monoid, Volterra/Frechet, Davies-Meyer & span gap
│   ├── MsSmt.lean                   # Canonical MS-SMT, Abelian merge, tamper resistance & proofLeftOffset
│   ├── LexOrderBridge.lean          # 9-bit lex isomorphism, scatter-gather & multi-level nested dir offsets
│   ├── Sha256.lean                  # Kernel-verified pure-Lean FIPS 180-4 SHA-256
│   ├── KaldorHicks.lean             # Constructive Kaldor-Hicks <-> Pareto & additive-extension economics
│   └── FleetQueueing.lean           # Straggler HoL, multi-host tree reduction, Lindley queue & CPU tax
├── bench/
│   ├── nar_protocol.py              # Bit-exact Python nix-archive-1 & NAR-MS-SMT v1 + 12 security checks
│   ├── microbench.py                # Tier 1 host hardware microbenchmarks (exact Student-t CIs)
│   ├── fleet_bench.py               # Tier 2 real 8-process TCP + 100%-CPU LLM builder fleet benchmark
│   ├── scale_sim.py                 # Tier 3 calibrated DES global scale & Kaldor-Hicks simulator
│   ├── report_charts.py             # Pure-Python publication SVG chart generator
│   ├── run_all.py                   # Single reproducible end-to-end benchmark orchestrator
│   ├── results/                     # Live JSON calibration/fleet/scale datasets & 4 summary CSVs
│   └── charts/                      # 5 publication SVG charts embedded in README.md & BENCHMARKS.md
├── Makefile                         # POSIX-safe build, lint, test, axiom-audit & benchmark targets
├── LICENSE                          # MIT License
├── CONTRIBUTING.md                  # Proof hygiene, benchmark integrity & contribution guidelines
├── CODE_OF_CONDUCT.md               # Contributor Covenant v2.1
├── SECURITY.md                      # Private disclosure process & cryptographic threat-model scope
└── CHANGELOG.md                     # Release history (Keep a Changelog v1.1.0, aligned to v0.1.0)
```

---

## Governance, Security & License

- **Contributing:** See [`CONTRIBUTING.md`](CONTRIBUTING.md) for Lean 4 axiom rules, benchmark reproducibility standards, and PR expectations.
- **Code of Conduct:** Governed by the Contributor Covenant v2.1 — see [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md).
- **Security Policy:** Report cryptographic or protocol vulnerabilities privately via this repository's GitHub Security Advisories — see [`SECURITY.md`](SECURITY.md).
- **Changelog:** See [`CHANGELOG.md`](CHANGELOG.md).
- **License:** Released under the **MIT License** — see [`LICENSE`](LICENSE).
