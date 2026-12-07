<!-- SPDX-License-Identifier: MIT -->

# Security Policy

## Supported Versions

This repository is a cryptographic protocol research specification, Lean 4 formal verification suite, and reference benchmark implementation. Security fixes and protocol advisories apply to the current release line:

| Version | Supported |
| :--- | :---: |
| `0.1.x` | Yes |
| `< 0.1.0` | No |

---

## Reporting a Vulnerability

**Please do NOT report security vulnerabilities, cryptographic flaws, or proof-soundness bypasses in public Issues or pull requests.**

Instead, please submit a private report through **this repository's GitHub Security Advisories** ("Security" tab $\to$ "Report a vulnerability").

When reporting an issue, please include:
1. Affected component (`DESIGN.md` specification, `NarDistributed/*.lean` formalization, `Main.lean`, `bench/nar_protocol.py`, or CI/build tooling).
2. A concise reproduction case, counterexample proof, malformed wire proof vector, or threat scenario.
3. Expected vs. observed behavior and estimated security impact.

Maintainers aim to acknowledge private advisories within **3 business days** and coordinate disclosure responsibly once a fix, specification clarification, or regression proof is ready.

---

## Cryptographic & Protocol Threat-Model Scope

Security reports in the following areas are explicitly **in scope** (see [`DESIGN.md`](DESIGN.md) §5 for the complete Dolev–Yao threat model):

- **Merkle-Sum Integer Overflow & NAR-Bomb Bypasses:** Any proof or tree construction bypassing checked unsigned 64-bit `sumWeight` conservation (`0 <= w < 2^64`) or `sumWeight + framing == NarSize` pre-download validation.
- **Proof-Verification Soundness & Structural Confusion:** Malformed `CompactedMsSmt` proofs (e.g., non-monotonic or out-of-bounds `split_level`, out-of-range keys, leaf/branch domain-tag confusion, or second-preimage ambiguities across `empty`, `leaf`, `branch`, `dir`, and `chunk-leaf` tags).
- **Offset-Extraction & Scatter-Gather Integrity:** Any discrepancy between `proofLeftOffset` / `nestedNarOffset` and canonical `nix-archive-1` wire offsets, or out-of-bounds / overlapping slice writes during scatter-gather reconstruction.
- **`.narinfo` Downgrade & Unsigned Extension Substitution:** Attacks bypassing `NarSmtSig` v2 fingerprint binding or Phase 1 legacy `NarHash` defense-in-depth checks.
- **Formal Proof Soundness & Axiom Leakage:** Any vacuous theorem, hidden custom axiom, `sorryAx`, `native_decide`, or discrepancy between the Lean 4 `nix-archive-1` formalization and the official Nix Archive wire grammar.
- **CI & Supply-Chain Integrity:** Unpinned external actions, workflow script injection, or unsafe `Makefile` evaluation paths.

### Out of Scope
- Denial-of-service against local single-host benchmark harnesses (`bench/fleet_bench.py`, `bench/microbench.py`) outside the protocol wire verifier.
- Theoretical attacks requiring breaks in FIPS 180-4 SHA-256 collision resistance or Ed25519 signature unforgeability.
