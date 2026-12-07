<!-- SPDX-License-Identifier: MIT -->

# Contributing

Contributions that strengthen the formal proofs, protocol specification, wire-format conformance tests, or empirical benchmarks are warmly welcome.

Please review our [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md) before participating in this repository's Issues or pull requests. For potential cryptographic or security vulnerabilities, follow [`SECURITY.md`](SECURITY.md) rather than opening a public issue.

---

## Core Engineering & Proof Standards

### 1. Lean 4 Formal Verification (`NarDistributed/*.lean`, `Main.lean`)
- **Zero External Dependencies:** Keep the Lean suite strictly on pure Lean 4.36.0 (`Init`/`Std` only, pinned in [`lean-toolchain`](lean-toolchain)) with no Mathlib dependency.
- **Zero Proof Shortcuts:** Every pull request MUST compile with `lake build` producing **0 errors and 0 warnings**, and MUST pass `make verify-axioms`:
  - **Forbidden:** `sorry`, `admit`, `sorryAx`, custom `axiom` declarations, `native_decide`, `unsafe`, `partial`, `extern`, `implemented_by`, `skipKernelTC`, and unverified metaprogramming shortcuts.
  - **Allowed Axioms:** Only standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`) verified via `#print axioms`.
- **Non-Vacuity:** Any theorem parameterized by cryptographic assumptions (such as `CollisionFree H`) must preserve constructive non-vacuity witnesses and realistic preconditions (e.g., guarding division bounds).

### 2. Protocol Implementation & Benchmarks (`bench/*.py`)
- **Zero External Python Dependencies:** Keep `bench/` strictly on the Python 3 standard library (`hashlib`, `multiprocessing`, `socket`, `os`, `json`, `csv`, `xml.etree.ElementTree`, etc.).
- **Bit-for-Bit Parity & Security Checks:** Any modification to `bench/nar_protocol.py` must preserve exact byte-for-byte parity against Lean 4 (`lake exe nar-sim`) and pass all negative cryptographic security tests (64-bit unsigned sum overflow, non-monotonic split levels, key bounds, tamper rejection).
- **Empirical Honesty:** Never fabricate measurements, hide overhead regimes, or clamp negative welfare deltas. Clearly separate direct host measurements from calibrated discrete-event projections, and keep `BENCHMARKS.md` synchronized verbatim with `bench/results/*.json`.

### 3. Documentation, Licensing & OPSEC Hygiene
- **SPDX License Headers:** Include `-- SPDX-License-Identifier: MIT` (Lean), `# SPDX-License-Identifier: MIT` (Python/Makefile/YAML), or `<!-- SPDX-License-Identifier: MIT -->` (Markdown/SVG) on every new file.
- **Relative Links & Repo-Name Agnosticism:** Use relative Markdown links (`DESIGN.md`, `BENCHMARKS.md`, `bench/charts/...`) so documentation works identically across forks and repository renames.
- **Zero PII / Local Environment Paths:** Never commit personal filesystem paths, workstation hostnames, personal email addresses, or scratch directories.

---

## Local Verification Before Opening a Pull Request

Run the local verification suite before submitting changes:

```bash
# Full build, Lean simulator, Python wire-parity & security checks, SVG & SPDX lint, and axiom audit
make audit
```

If your changes affect benchmark logic or charts, also re-run the full end-to-end benchmark pipeline and confirm updated JSON/CSV/SVG artifacts remain consistent with `BENCHMARKS.md`:

```bash
python3 bench/run_all.py
```

---

## Commit Hygiene & Pull Requests

- Keep commits atomic, focused, and **individually bisectable** (every commit should build and pass verification without referencing files introduced in later commits).
- Write concise, descriptive commit titles and informative bodies explaining *why* the change is needed.
- Use the pull request template when opening a PR to this repository, and reference any related issues or theorem/benchmark updates.
- By contributing, you agree that your contributions will be licensed under the repository's [`LICENSE`](LICENSE) (MIT License).
