<!-- SPDX-License-Identifier: MIT -->

# Distributed Nix Archive (`nix-archive-1`) Composition via Merkle-Sum Sparse Merkle Trees (`NAR-MS-SMT v1`)

> **A Formal Functional-Analytic, Cryptographic Protocol, and Kaldor–Hicks Welfare Engineering Specification (`nix-nar-compose`)**
>
> **Target Specification:** Nix Archive Format `nix-archive-1` (`doc/manual/source/protocols/nix-archive/index.md`)  
> **Design Basis:** First-Principles Axiomatic Derivation (`Axioms I–V`: Abelian Partial Monoid Merge, 9-Bit Prefix-Free Order Isomorphism, Additive Byte-Mass Offset Algebra, Empty-Subtree Completeness, Additive Zero-Breaking Deployment)  
> **Formal Verification Artifact:** Zero-dependency Lean 4.36.0 proof suite (`NarDistributed/*.lean`) & executable distributed simulator (`Main.lean`)

---

## Abstract

The Nix Archive format (`nix-archive-1`, or **NAR**) is the canonical deterministic filesystem serialization underlying Nix, NixOS, Lix, Guix-interop bridges, and Snix/Tvix binary caches. Its determinism rests on two structural invariants: (i) canonical **unsigned-byte lexicographic ordering** of directory entries, and (ii) a flat **Merkle–Damgård SHA-256 commitment** (`narHash`) over the resulting byte stream.

As software artifacts scale to multi-gigabyte ML toolchains, monorepo closures, and globally distributed build farms, a fundamental architectural question arises: *does NAR's lexicographic ordering mathematically prevent distributing archive construction across cores and hosts, and can Sparse Merkle Tree (SMT) composition restore sequencing-independent, opportunistic distributed assembly?*

This specification provides a rigorous, Lean 4–verified answer from first principles of functional analysis, cryptographic hash constructions, authenticated data-structure design, and welfare economics:

1. **Exact Q1 Dichotomy (Functional Analysis):** Subtree NAR byte serialization is an embarrassingly parallel **free-monoid homomorphism**. However, NAR construction faces **two orthogonal sequential barriers**: (a) *open-world lexicographic byte-offset calculation* is a non-local discrete Volterra prefix-sum operator with unbounded linear $\ell^1$ discrete Fréchet perturbation mass ($\ge 160m$ bytes per minimal prepended entry), making local byte-offset commitment impossible prior to global directory closure; and (b) *canonical legacy hashing* (`narHash = SHA256(NAR)`) is a Merkle–Damgård left-fold over a Davies–Meyer compression function with 8-byte NAR vs. 64-byte SHA-256 phase misalignment, admitting **no associative combiner** and locking `narHash` to a strict $\Theta(N)$ single-chain critical path.
2. **Exact Q2 Breakthrough (`NAR-MS-SMT v1`, Derived from Axioms I–V):** Rather than adopting an ad-hoc tree format, `NAR-MS-SMT v1` is forced directly by five systems and algebraic axioms: an **order-preserving, 9-bit prefix-free Merkle-Sum Sparse Merkle Tree** where every leaf commits to its exact serialized NAR entry byte length (`sumWeight = nar_byte_len`) yields:
   - **Sequencing-independent Abelian monoid merge ($\oplus$)** across arbitrary arrival orders and distributed reduction topologies (**Axiom I**);
   - **Strict unsigned-byte lexicographic isomorphism** matching `nix-archive-1` order verbatim (**Axiom II**);
   - **Pre-download NAR-bomb prevention** via checked 64-bit byte-mass conservation AND **proof-derived legacy byte-offset extraction (`proofLeftOffset`)**, enabling untrusted, out-of-order, opportunistic scatter-gather `pwrite` assembly of **100% byte-for-byte identical legacy `nix-archive-1` archives** (**Axiom III**);
   - **$O(D)$ inclusion & non-inclusion proofs** plus **$O(k \log N)$ authenticated subtree delta sync** (**Axiom IV**).
3. **Honest Cryptographic Boundary & Kaldor–Hicks Additive Upgrade Path (Axiom V):** No tree structure can bypass the single linear SHA-256 pass required to compute a legacy `narHash` from raw bytes. Rather than forcing a breaking format replacement, we design a **4-phase additive, backwards-compatible extension** (Shadow `.narinfo` metadata $\to$ Dual-commitment opportunistic scatter-gather $\to$ Authenticated subtree delta sync & `castore` interop $\to$ RFC 0062 `recursive-ms-smt` CA ingestion mode) that converts aggregate distributed efficiency gains into a **strict Pareto improvement** with zero cost ($\Delta U_{\mathrm{legacy}} = 0$) to unmodified legacy Nix clients.

---

## Table of Contents

1. [Executive Verdict on Questions 1 & 2](#1-executive-verdict-on-questions-1--2)
2. [Formal Mathematical Functional Analysis of `nix-archive-1`](#2-formal-mathematical-functional-analysis-of-nix-archive-1)
3. [Cryptographic Architecture Comparison: Flat SMT vs. Order-Preserving MS-SMT vs. Nested MS-SMT](#3-cryptographic-architecture-comparison-flat-smt-vs-order-preserving-ms-smt-vs-nested-ms-smt)
4. [Wire & Cryptographic Protocol Specification (`NAR-MS-SMT v1`)](#4-wire--cryptographic-protocol-specification-nar-ms-smt-v1)
5. [Adversarial Threat Model & Cryptographic Mitigations](#5-adversarial-threat-model--cryptographic-mitigations)
6. [Lean 4 Formalization Cross-Reference Table](#6-lean-4-formalization-cross-reference-table)
7. [Kaldor–Hicks Welfare Analysis, Implementation & Nix Upstreaming Plan](#7-kaldorhicks-welfare-analysis-implementation--nix-upstreaming-plan)

---

## 1. Executive Verdict on Questions 1 & 2

### 1.1 Question 1: Does Lexicographic Ordering Constrain NAR Generation to a Single Core/CPU?

> **Question 1:** *Does the Lexicographic order functionally constrain sub-functions of the NAR-file-generation-algo from being distributed outside of one core or CPU?*

**Verdict: Strictly NO for subtree byte serialization; Strictly YES for open-world streaming byte-offset commitment and canonical legacy `narHash` computation.**

A sloppy analysis conflates *sorting*, *serialization*, *layout*, and *hashing*. Decomposing the `nix-archive-1` pipeline into its four canonical sub-operators exposes an exact mathematical partition:

| Sub-Function of NAR Generation | Mathematical Structure | Distributable Across Cores / Hosts? | Critical-Path Span (for size $N$, entries $M$, workers $P$) | Governing Obstruction / Property |
| :--- | :--- | :--- | :--- | :--- |
| **1. Subtree Serialization** ($\varphi$) | Free-monoid homomorphism $(\mathcal{E}^*, \mathbin{\Vert}) \to (\mathbb{B}^*_8, \mathbin{\Vert})$ | **YES — Embarrassingly Parallel** | $\Theta(N / P)$ | Complete subtree independence; zero cross-worker coordination required. |
| **2. Closed-World Sorting** ($\mathrm{sort}_{<_{\mathrm{lex}}}$) | Comparison sort over total order $(<_{\mathrm{lex}})$ | **YES — Parallelizable (Closed World)** | $O(\frac{M \log M}{P} + \log^2 M)$ | Requires a global membership barrier (closure) before emitting rank $0$. |
| **3. Open-World Byte Offset** ($\operatorname{off}_D$) | Non-local **discrete Volterra prefix-sum** over $(<_{\mathrm{lex}})$ | **NO — Blocked Until Global Closure** | Barrier $\ge$ slowest producer | Unbounded linear discrete Fréchet perturbation mass: prepending 1 entry shifts $m$ entries by $\ge 160m$ bytes; no local predictor exists. |
| **4. Legacy Integrity Hash** (`narHash`) | **Merkle–Damgård left-fold** (`SHA-256`, Davies–Meyer) | **NO — Strictly Sequential Single Chain** | $\Theta(N)$ ($\lceil N/64 \rceil$ serial compressions) | Pigeonhole + Davies–Meyer state-message entanglement forbids any associative combiner $\oplus$; 8-byte NAR vs. 64-byte SHA-256 misalignment shifts downstream block phases. |

```mermaid
flowchart LR
    subgraph Parallel["Parallelizable Sub-Functions (Free-Monoid Layer)"]
        W1["Worker 1: Serialize Subtree A"] --> FragA["Bytes phi(A)"]
        W2["Worker 2: Serialize Subtree B"] --> FragB["Bytes phi(B)"]
        W3["Worker 3: Serialize Subtree C"] --> FragC["Bytes phi(C)"]
    end

    subgraph Barrier1["Barrier 1: Lexicographic Global Closure"]
        FragA --> Sort["Global Lexicographic Sort & Volterra Prefix Sum"]
        FragB --> Sort
        FragC --> Sort
    end

    subgraph Barrier2["Barrier 2: Merkle-Damgard Serial Chain"]
        Sort --> MD["SHA-256 Left-Fold (Theta(N) Serial Depth)"]
        MD --> Hash["Legacy narHash (Single 32B Digest)"]
    end
```

**Precision Takeaway for Protocol Engineers:**
- You **can** distribute file reading, metadata framing, 8-byte zero-padding, and subtree byte generation across 1,000 cores or 100 cloud hosts with zero loss of determinism.
- You **cannot** assign final byte offsets or begin computing a canonical `narHash` opportunistically as workers finish out of order: a single late-arriving entry named `"!"` (byte `0x21`) invalidates the byte offset of *every* previously serialized entry and shifts the 64-byte SHA-256 block phase of the entire remaining archive.
- Even *after* global closure is reached, the legacy `narHash` cannot be composed from independently hashed shards (`SHA256(A)` and `SHA256(B)` cannot produce `SHA256(A || B)`). The final commitment step collapses all distributed compute back onto a single sequential SHA-256 compression chain.

---

### 1.2 Question 2: Does Composing Elements in an SMT Enable Sequencing-Independent, Opportunistic Distributed NAR Composition?

> **Question 2:** *Would composing the elements stored in an SMT aid NAR-file-composition across distributed compute in a sequencing-independent and opportunistic manner?*

**Verdict: YES — decisively — PROVIDED the tree is derived from five concrete systems and algebraic axioms (`Axioms I–V`): (1) deterministic key-indexed sparsity for commutative/associative merge, (2) an order-preserving 9-bit prefix-free radix key encoding (`encodeLexKey`) rather than a raw path hash, and (3) additive Merkle-Sum byte weights (`sumWeight = nar_byte_len`) bound into every branch digest.**

A vanilla hashed SMT (`key = SHA256(path)`) gives sequencing-independent set commitments and $O(\log N)$ inclusion/non-inclusion proofs, **but destroys lexicographic order**, making it blind to where each entry belongs in a legacy `nix-archive-1` stream.

#### First-Principles Axiomatic Derivation of `NAR-MS-SMT v1` (`Axioms I–V`)

Instead of bolting an external protocol onto Nix, every structural component of **`NAR-MS-SMT v1`** follows uniquely from five explicit distributed-systems requirements:

1. **Axiom I — Order-Independent Composition (Abelian Partial Monoid):**  
   Asynchronous multi-host assembly without a global sort barrier requires a commutative, associative disjoint merge $(\mathcal{T}, \oplus, \varnothing)$ (`A ⊕ B = B ⊕ A`, `(A ⊕ B) ⊕ C = A ⊕ (B ⊕ C)`). Insertion-order-sensitive trees (e.g., standard balanced BSTs or append-only Merkle logs) fail this axiom; it uniquely selects a **canonical, key-indexed sparse/radix Merkle tree** where every reduction topology — left-linear `((A ⊕ B) ⊕ C) ⊕ D`, balanced `(A ⊕ B) ⊕ (C ⊕ D)`, or opportunistic asynchronous gossip — converges to the **exact same `rootHash` and `sumWeight`**.
2. **Axiom II — Lexicographic Order Isomorphism (9-Bit Prefix-Free Radix Keying):**  
   Hash-keyed SMTs destroy `nix-archive-1` entry ordering. Encoding bounded filenames via `encodeLexKey` (`true :: bits8MSB(b)` with trailing `false` padding) preserves strict unsigned-byte lexicographic order (`byteListLt s t ↔ bitKeyLt (encodeLexKey s) (encodeLexKey t)`), ensuring in-order tree traversal equals canonical `nix-archive-1` order verbatim.
3. **Axiom III — Additive Byte-Mass Conservation & Offset Algebra (Discrete Volterra Inversion):**  
   Because `nix-archive-1` places entry $k$ at prefix-sum byte offset $C_{\mathrm{hdr}} + \sum_{k' <_{\mathrm{lex}} k} |\mathrm{entry}(k')|$, binding exact additive serialized byte weights $w(L, R) = w(L) + w(R)$ into every branch digest $H(h_L \mathbin{\Vert} h_R \mathbin{\Vert} \mathrm{u64be}(w_L + w_R))$ simultaneously provides:
   - **Pre-download `NarSize` conservation (anti-archive-bomb):** a verifier detects an inflated or truncated archive *before downloading a single payload byte* (`sumWeight(root) + framing == NarSize`); and
   - **Proof-derived legacy byte-offset extraction (`proofLeftOffset` — The Bridge Theorem):** because `encodeLexKey` is order-isomorphic to `byteListLt`, every leaf strictly preceding key $k$ lies in a *left sibling subtree* at some level where $k$'s bit is `1`. Summing `sibWeight` along those exact left siblings directly from the verified inclusion proof yields:
     $$\operatorname{proofLeftOffset}(k, \pi) = \sum_{k' <_{\mathrm{bit}} k} w(k') = \operatorname{entryOffset}(\mathrm{sort}(D), e)$$
     An untrusted worker, CDN edge, or peer can deliver `(entryBytes, proof)` in **any arbitrary order**; the receiver verifies the proof against the root in $O(D)$ hash operations, computes the exact legacy byte offset locally from the proof alone, and issues a direct lock-free **`pwrite(fd, entryBytes, headerLen + offset)`** into a pre-allocated sparse buffer — reconstructing a **100% byte-for-byte identical legacy `nix-archive-1` archive** without global buffering or sorting!
4. **Axiom IV — Explicit Empty-Subtree Completeness (Authenticated Set Reconciliation):**  
   Canonical precomputed empty-subtree digests (`emptyHash h`, weight `0`) yield compact $O(D)$ **non-inclusion proofs** alongside inclusion proofs (preventing omission attacks by untrusted peers), and turn epoch synchronization between builders, orchestrators, and binary caches into $O(k \log N)$ **authenticated subtree delta sync** (`DiffSubtree`) rather than $O(N)$ full-archive transfers.
5. **Axiom V — Zero-Breaking Additive Deployment (Kaldor–Hicks-to-Pareto Bridge):**  
   Appending optional `.narinfo` metadata fields ignored by unmodified `libstore/nar-info.cc` clients guarantees $\Delta U_{\mathrm{legacy}} = 0$, converting aggregate distributed efficiency gains into a strictly non-disruptive phased Nix upgrade path.

> **Honest Cryptographic Boundary — What an SMT CANNOT Bypass:**  
> An MS-SMT does **not** eliminate the sequential $\Theta(N)$ SHA-256 pass required if a legacy protocol consumer insists on verifying the legacy flat `narHash = SHA256(Φ_NAR(T))`. By our Merkle–Damgård non-factorizability theorem, no parallel tree structure can compute a single flat SHA-256 digest without touching the ordered byte stream sequentially at least once.  
> What `NAR-MS-SMT v1` **does** accomplish is:
> - **Today (Phases 0–2):** Fully parallelizes distributed build composition, incremental cache sync, deduplicated storage, DoS-resistant verification, and out-of-order P2P scatter-gather assembly of legacy NARs, confining legacy `narHash` to either a single final local verification scan (or delegated cache attestation via `NarSmtSig`).
> - **Tomorrow (Phase 3, RFC 0062 Extension):** Retires sequential `narHash` entirely for new content-addressed derivations by making the MS-SMT root itself a first-class Nix content address (`recursive-ms-smt`), achieving true $O(\log P + D)$ end-to-end parallel commitment.

---

## 2. Formal Mathematical Functional Analysis of `nix-archive-1`

This section formalizes the official Nix Archive grammar (`doc/manual/source/protocols/nix-archive/index.md`) in the language of algebraic monoids, ultrametric spaces, linear/nonlinear integral operators, and finite cryptographic state machines. Every core claim corresponds 1-to-1 with a machine-checked Lean 4 theorem in [Section 6](#6-lean-4-formalization-cross-reference-table).

### 2.1 Byte-Level Wire Framing & Exact Length Invariants

Let $\mathbb{B} = \{0, \dots, 255\} = \mathrm{UInt8}$ denote the byte alphabet, $\mathbb{B}^*$ the free monoid of finite byte strings under concatenation $\mathbin{\Vert}$ with empty string $\varepsilon$, and $\mathbb{B}^*_8 = \{ x \in \mathbb{B}^* \mid 8 \mid |x| \}$ the **8-byte aligned submonoid**.

Define the NAR alignment padding function, 64-bit little-endian integer encoder, and length-prefixed string framing operator:

$$\operatorname{padLen}(n) \triangleq (8 - (n \bmod 8)) \bmod 8 \in \{0, \dots, 7\}$$
$$\operatorname{u64le}(n) \triangleq \left[ \left\lfloor \frac{n}{2^{8k}} \right\rfloor \bmod 256 \right]_{k=0}^{7} \in \mathbb{B}^8$$
$$\operatorname{narStr}(s) \triangleq \operatorname{u64le}(|s|) \mathbin{\Vert} s \mathbin{\Vert} 0^{\operatorname{padLen}(|s|)}$$

**Immediate Structural Invariants:**
1. **8-Byte Alignment:** $\forall s \in \mathbb{B}^*,\; 8 \mid |\operatorname{narStr}(s)|$ and $|\operatorname{narStr}(s)| = 8 + |s| + \operatorname{padLen}(|s|) \ge 8$.
2. **Prefix-Free & Full-Archive Canonical Wire Injectivity:** Because `u64le(|s|)` commits explicitly to the unpadded length $|s|$ and the padding bytes are fixed to `0x00`, $\operatorname{narStr} : \mathbb{B}^* \hookrightarrow \mathbb{B}^*_8$ is injective (`narStr_injective`). Lifting this recursively with a verified streaming decoder (`parseNar`) yields full canonical round-trip soundness (`parseNar_serializeNar`) and archive-level uniqueness (`serializeNar_injective`, `serializeObj_injective`, `serializeEntry_injective`): distinct canonical `NarObj` trees never collide on the `nix-archive-1` wire.

#### Exact Official Grammar (`nix-archive-1`) & Token Byte Lengths

The inductive filesystem object algebra $\mathcal{T}$ (`NarObj`) has three constructors:
$$\mathcal{T} ::= \mathrm{regular}(\mathrm{exec} \in \mathbb{B}_{\mathrm{bool}},\; c \in \mathbb{B}^*) \;\mid\; \mathrm{symlink}(t \in \mathbb{B}^*) \;\mid\; \mathrm{directory}(E \in (\mathbb{B}^* \times \mathcal{T})^*)$$

The serialization operators $\Phi_{\mathrm{NAR}} : \mathcal{T} \to \mathbb{B}^*_8$, $\varphi_{\mathrm{obj}} : \mathcal{T} \to \mathbb{B}^*_8$, $\varphi_{\mathrm{entry}} : (\mathbb{B}^* \times \mathcal{T}) \to \mathbb{B}^*_8$, and $\varphi_{\mathrm{dir}} : (\mathbb{B}^* \times \mathcal{T})^* \to \mathbb{B}^*_8$ are defined mutually recursively:

$$\Phi_{\mathrm{NAR}}(o) = \operatorname{narStr}(\text{"nix-archive-1"}) \mathbin{\Vert} \varphi_{\mathrm{obj}}(o)$$
$$\varphi_{\mathrm{obj}}(\mathrm{regular}(\mathrm{false}, c)) = \operatorname{narStr}(\text{"("}) \mathbin{\Vert} \operatorname{narStr}(\text{"type"}) \mathbin{\Vert} \operatorname{narStr}(\text{"regular"}) \mathbin{\Vert} \operatorname{narStr}(\text{"contents"}) \mathbin{\Vert} \operatorname{narStr}(c) \mathbin{\Vert} \operatorname{narStr}(\text{")"})$$
$$\varphi_{\mathrm{obj}}(\mathrm{regular}(\mathrm{true}, c)) = \operatorname{narStr}(\text{"("}) \mathbin{\Vert} \operatorname{narStr}(\text{"type"}) \mathbin{\Vert} \operatorname{narStr}(\text{"regular"}) \mathbin{\Vert} \operatorname{narStr}(\text{"executable"}) \mathbin{\Vert} \operatorname{narStr}(\text{""}) \mathbin{\Vert} \operatorname{narStr}(\text{"contents"}) \mathbin{\Vert} \operatorname{narStr}(c) \mathbin{\Vert} \operatorname{narStr}(\text{")"})$$
$$\varphi_{\mathrm{obj}}(\mathrm{symlink}(t)) = \operatorname{narStr}(\text{"("}) \mathbin{\Vert} \operatorname{narStr}(\text{"type"}) \mathbin{\Vert} \operatorname{narStr}(\text{"symlink"}) \mathbin{\Vert} \operatorname{narStr}(\text{"target"}) \mathbin{\Vert} \operatorname{narStr}(t) \mathbin{\Vert} \operatorname{narStr}(\text{")"})$$
$$\varphi_{\mathrm{obj}}(\mathrm{directory}(E)) = \operatorname{narStr}(\text{"("}) \mathbin{\Vert} \operatorname{narStr}(\text{"type"}) \mathbin{\Vert} \operatorname{narStr}(\text{"directory"}) \mathbin{\Vert} \varphi_{\mathrm{dir}}(E) \mathbin{\Vert} \operatorname{narStr}(\text{")"})$$
$$\varphi_{\mathrm{entry}}(s, o) = \operatorname{narStr}(\text{"entry"}) \mathbin{\Vert} \operatorname{narStr}(\text{"("}) \mathbin{\Vert} \operatorname{narStr}(\text{"name"}) \mathbin{\Vert} \operatorname{narStr}(s) \mathbin{\Vert} \operatorname{narStr}(\text{"node"}) \mathbin{\Vert} \varphi_{\mathrm{obj}}(o) \mathbin{\Vert} \operatorname{narStr}(\text{")"})$$
$$\varphi_{\mathrm{dir}}([e_0, \dots, e_{m-1}]) = \varphi_{\mathrm{entry}}(e_0) \mathbin{\Vert} \dots \mathbin{\Vert} \varphi_{\mathrm{entry}}(e_{m-1})$$

with the canonical side condition that entries $E$ in every `directory` node are strictly sorted by name under unsigned-byte lexicographic order $<_{\mathrm{lex}}$.

**Exact Framing Byte Accounting:**

| Constant / Token | Raw Length | Padded Payload | Total `narStr` / Framing Bytes |
| :--- | :---: | :---: | :---: |
| `narStr("")` | 0 | 0 | **8 bytes** |
| `narStr("(")`, `narStr(")")`, `narStr("type")`, `narStr("name")`, `narStr("node")`, `narStr("entry")`, `narStr("target")`, `narStr("regular")`, `narStr("symlink")`, `narStr("contents")` | 1–8 | 8 | **16 bytes** each |
| `narStr("directory")` (9 B), `narStr("executable")` (10 B), `narStr("nix-archive-1")` (13 B) | 9–13 | 16 | **24 bytes** each |
| `narMagicBytes` = `narStr("nix-archive-1")` | — | — | **24 bytes** |
| `dirOpenBytes` = `narStr("(") \|\| narStr("type") \|\| narStr("directory")` | — | — | **56 bytes** |
| `dirCloseBytes` = `narStr(")")` | — | — | **16 bytes** |
| Top-level directory header before entries (`narMagicBytes \|\| dirOpenBytes`) | — | — | **80 bytes** |
| Per-entry wrapper excluding `narStr(name)` and `serializeObj(node)` | — | — | **80 bytes** (`entry`, `(`, `name`, `node`, `)`) |
| Minimum `serializeObj(o)` (empty directory = `56 + 16`) | — | — | **72 bytes** (empty regular/symlink = **88 bytes**) |
| Strict lower bound on `serializeEntry(e)` | — | — | **$\ge 160$ bytes** (and strictly $\ge 88$ bytes from wrapper + name alone!) |

Every serialized entry, object, and archive satisfies $8 \mid |\varphi_{\mathrm{entry}}(e)|$, $8 \mid |\varphi_{\mathrm{obj}}(o)|$, and $8 \mid |\Phi_{\mathrm{NAR}}(o)|$.

---

### 2.2 Unsigned-Byte Lexicographic Order & The Prefix Ultrametric

Define the strict unsigned-byte lexicographic relation $<_{\mathrm{lex}}$ on $\mathbb{B}^*$:
- $\varepsilon <_{\mathrm{lex}} (b :: t)$ holds unconditionally;
- $(a :: s) <_{\mathrm{lex}} \varepsilon$ is false;
- $(a :: s) <_{\mathrm{lex}} (b :: t) \iff (a <_{\mathrm{u8}} b) \lor (a = b \land s <_{\mathrm{lex}} t)$.

$( \mathbb{B}^*, <_{\mathrm{lex}} )$ is a **strict total order** (irreflexive, asymmetric, transitive, trichotomous).

Equip $\mathbb{B}^*$ with the **prefix ultrametric**:
$$d_{\mathrm{pref}}(x, y) \triangleq \begin{cases} 0 & \text{if } x = y, \\ 2^{-\operatorname{lcp}(x, y)} & \text{if } x \ne y, \end{cases}$$
where $\operatorname{lcp}(x, y) = \max \{ k \in \mathbb{N} \mid \forall j < k,\; x[j] = y[j] \}$ is the longest common byte-prefix length. This metric satisfies the **strong (non-Archimedean) triangle inequality**:
$$d_{\mathrm{pref}}(x, z) \le \max\!\left(d_{\mathrm{pref}}(x, y),\, d_{\mathrm{pref}}(y, z)\right).$$

**Geometric Significance for Tree Protocols:** In an ultrametric space, every point inside a ball is its center, and any two balls are either disjoint or nested. A radix/prefix tree (Trie or order-preserving SMT) is literally a **hierarchical partition of $(\mathbb{B}^*, d_{\mathrm{pref}})$ into nested ultrametric balls**. Under our 9-bit prefix-free embedding $\iota_M : \mathbb{B}^{\le M} \hookrightarrow \{0, 1\}^{9M}$ (Section 4.2), the Cantor-space ultrametric on $\{0, 1\}^{9M}$ and the byte-prefix ultrametric on $\mathbb{B}^{\le M}$ are **strictly order-isomorphic and bi-Lipschitz on exponent scale** (shared prefix of $k$ bytes maps to a shared bit prefix of at least $9k$ bits).

---

### 2.3 Part A (Positive Theorem): Free-Monoid Homomorphism & Subtree Independence

Let $\mathcal{E} = \mathbb{B}^* \times \mathcal{T}$ be the type of directory entries. The directory-entries serialization map $\varphi_{\mathrm{dir}} : \mathcal{E}^* \to \mathbb{B}^*_8$ satisfies:

$$\varphi_{\mathrm{dir}}([]) = \varepsilon, \qquad \varphi_{\mathrm{dir}}(A \mathbin{\Vert} B) = \varphi_{\mathrm{dir}}(A) \mathbin{\Vert} \varphi_{\mathrm{dir}}(B).$$

Therefore $\varphi_{\mathrm{dir}}$ is a **monoid homomorphism** from the free monoid $(\mathcal{E}^*, \mathbin{\Vert}, [])$ to $(\mathbb{B}^*_8, \mathbin{\Vert}, \varepsilon)$. Immediate corollaries:
1. **Subtree Independence:** $\varphi_{\mathrm{dir}}(\mathrm{pre} \mathbin{\Vert} [e] \mathbin{\Vert} \mathrm{post}) = \varphi_{\mathrm{dir}}(\mathrm{pre}) \mathbin{\Vert} \varphi_{\mathrm{entry}}(e) \mathbin{\Vert} \varphi_{\mathrm{dir}}(\mathrm{post})$.
2. **Sharded Parallel Serialization:** For any decomposition of entries into $P$ shards $[S_1, \dots, S_P]$ dispatched across $P$ independent CPU cores or geographically distributed build hosts,
   $$\operatorname{flatten}\!\left([S_1, \dots, S_P].\mathrm{map}(\varphi_{\mathrm{dir}})\right) = \varphi_{\mathrm{dir}}\!\left(\operatorname{flatten}([S_1, \dots, S_P])\right).$$

**Functional-Analytic Conclusion (Positive Half of Q1):** Lexicographic ordering imposes **zero functional constraint** on distributing byte serialization of individual entries, files, or subtrees. The byte-generation operator is purely local and unconditionally parallelizable.

---

### 2.4 Part B (Negative Theorem): Discrete Volterra Offset Operator & Unbounded Discrete Fréchet Sensitivity

Now analyze **byte-offset assignment** — the operator that tells a worker *where* in the canonical NAR stream an entry's bytes belong.

Given an ordered directory list $E = [e_0, e_1, \dots, e_{m-1}] \in \mathcal{E}^m$, define the **discrete Volterra prefix-sum byte-offset operator** $V : \mathcal{E}^m \to \mathbb{N}^m$:

$$\operatorname{entryOffset}(E, i) \triangleq (V(E))_i = \sum_{j=0}^{i-1} \left| \varphi_{\mathrm{entry}}(e_j) \right|.$$

Notice the analytical structure of $V$:
- Just as a continuous Volterra integral operator $(Vf)(x) = \int_0^x K(x, t) f(t)\,dt$ couples every point $x$ causally to the entire left interval $[0, x)$, the NAR offset operator couples entry $i$ to the cumulative byte mass of **every lexicographically smaller entry** $j < i$.
- Equip the offset output space $\mathbb{N}^m$ with the $\ell^1$ displacement norm. Consider an elementary open-world perturbation $\delta_{e_0}$ that inserts a single previously unseen entry $e_0$ with name $k_0 <_{\mathrm{lex}} \min_i k_i$ at index $0$:

1. **Global Non-Local Shift:** For *every* existing entry $i \in \{0, \dots, m-1\}$,
   $$\operatorname{entryOffset}(e_0 :: E,\, i+1) = \operatorname{entryOffset}(E, i) + |\varphi_{\mathrm{entry}}(e_0)| > \operatorname{entryOffset}(E, i).$$
   Because $|\varphi_{\mathrm{entry}}(e_0)| \ge 88 > 0$ (and $\ge 160$ for valid objects), **100% of downstream offsets are invalidated** by a single minimal insertion.
2. **Unbounded Linear Discrete Fréchet Perturbation Mass:** Summing the absolute displacement over all $m$ entries yields the exact discrete Fréchet sensitivity mass:
   $$\mathcal{M}_{\mathrm{pert}}(e_0, E) \triangleq \sum_{i=0}^{m-1} \left| \operatorname{entryOffset}(e_0 :: E, i+1) - \operatorname{entryOffset}(E, i) \right| = m \cdot |\varphi_{\mathrm{entry}}(e_0)|.$$
   Thus, for a unit insertion perturbation ($\Delta_{\mathrm{in}} = 1$ entry), the output displacement norm scales as $\Theta(m) \to \infty$ as directory cardinality $m \to \infty$: **the offset operator has unbounded Lipschitz constant with respect to open-world entry insertions** — witnessed over genuinely valid, strictly lexicographically sorted distinct-name directories (`strictlyGreaterEntries`, `perturbation_mass_unbounded`).
3. **Information-Theoretic Impossibility of Open-World Local Offset Prediction:**  
   There exists **no** local predictor $f : \mathcal{E} \times \mathcal{E}^* \to \mathbb{N}$ that, given an entry $e$ and any partial open-world arrival set $S$ containing $e$, always outputs $e$'s final NAR byte offset in every valid sorted completion $T \supseteq S$.  
   *Proof sketch:* Fix an entry $e$ with name $k >_{\mathrm{lex}} \varepsilon$ (e.g., `"b"`). Consider two valid sorted completions of $S = [e]$: $T_1 = [e]$ (offset $= 0$) and $T_2 = [e_0, e]$ with $k_0 <_{\mathrm{lex}} k$ (e.g., `"a"`, offset $= |\varphi_{\mathrm{entry}}(e_0)| \ge 160 > 0$). Any deterministic local function $f(e, S)$ outputs a single integer, so it must fail on at least one of $T_1$ or $T_2$.

**Functional-Analytic Conclusion (First Obstruction of Q1):** Lexicographic ordering turns byte-offset placement into a **global closure barrier**. In an open-world distributed build where workers produce files asynchronously without a pre-committed directory index, no worker can stream directly to its final NAR offset until every lexicographically smaller peer has completed and reported its exact serialized length.

---

### 2.5 Part C (Negative Theorem): Cryptographic Merkle–Damgård Sequentiality & Phase Misalignment

Even **after** global sorting closes the directory, Nix commits to a NAR file via:
$$\mathrm{narHash}(o) = \operatorname{SHA256}\!\left(\Phi_{\mathrm{NAR}}(o)\right).$$

SHA-256 is an iterated **Merkle–Damgård left-fold** over a **Davies–Meyer** compression function $F : H \times B \to H$ where $H = \{0,1\}^{256}$ (chaining state), $B = \{0,1\}^{512}$ (64-byte message block), $\mathrm{IV} \in H$ is the fixed FIPS 180-4 initial value, and
$$F(h, b) = E_b(h) \boxplus h, \qquad \mathrm{mdFold}(F, \mathrm{IV}, [b_0, \dots, b_{r-1}]) = F(\dots F(F(\mathrm{IV}, b_0), b_1) \dots, b_{r-1}).$$

We establish three rigorous obstructions blocking distributed parallel hashing of legacy `narHash`:

1. **Finite Pigeonhole Non-Injectivity:** Because $|B| = 2^{512} > 2^{256} = |H|$, for every fixed chaining state (in particular $h = \mathrm{IV}$), the map $b \mapsto F(\mathrm{IV}, b)$ cannot be injective. There exist distinct blocks $b_1 \ne b_2 \in B$ such that $F(\mathrm{IV}, b_1) = F(\mathrm{IV}, b_2)$ (indeed, each output digest has an average of $2^{256}$ distinct single-block preimages).
2. **Non-Existence of an Associative Combiner under State-Message Entanglement:**  
   Suppose there exists *any* reachable chaining state $h = \mathrm{mdFold}(F, \mathrm{IV}, xs)$ and a single-block IV-collision $(b_1, b_2)$ with $F(\mathrm{IV}, b_1) = F(\mathrm{IV}, b_2)$ that is **separated by $h$**:
   $$F(h, b_1) \ne F(h, b_2).$$
   Then **no binary combiner function** $\mathrm{combine} : H \times H \to H$ can satisfy
   $$\forall xs, ys \in B^*,\quad \mathrm{mdFold}(F, \mathrm{IV}, xs \mathbin{\Vert} ys) = \mathrm{combine}\!\left(\mathrm{mdFold}(F, \mathrm{IV}, xs),\; \mathrm{mdFold}(F, \mathrm{IV}, ys)\right).$$
   *Proof (4 lines):* Assume such a `combine` exists. Then:
   $$F(h, b_1) = \mathrm{mdFold}(F, \mathrm{IV}, xs \mathbin{\Vert} [b_1]) = \mathrm{combine}(h, F(\mathrm{IV}, b_1)) = \mathrm{combine}(h, F(\mathrm{IV}, b_2)) = \mathrm{mdFold}(F, \mathrm{IV}, xs \mathbin{\Vert} [b_2]) = F(h, b_2),$$
   contradicting $F(h, b_1) \ne F(h, b_2)$. $\blacksquare$  
   In an ideal-cipher Davies–Meyer model ($E_b$ random permutation indexed by $b$), for any colliding pair $b_1 \ne b_2$ and any $h \ne \mathrm{IV}$, $\Pr[F(h, b_1) = F(h, b_2)] = 2^{-256}$, so entanglement holds with overwhelming probability $1 - 2^{-256}$. Our Lean 4 suite constructs **two** explicit, zero-axiom witnesses: a minimal 2-bit-block to 1-bit-state compression function (`toy_davies_meyer_no_combiner`) and a genuine **bijective/involutive block-cipher Davies–Meyer** instantiation on `BitVec 2` (`dmCipher_involutive`, `bijective_davies_meyer_no_combiner`).
3. **8-Byte NAR vs. 64-Byte SHA-256 Block Phase Misalignment:**  
   Even if a hypothetical mid-state transfer were attempted across shard boundaries, NAR entries are aligned only to **8-byte** boundaries ($8 \mid |\varphi_{\mathrm{entry}}(e)|$), whereas SHA-256 ingests **64-byte** blocks. There exist valid minimal NAR entries with $|\varphi_{\mathrm{entry}}(e)| \equiv 8 \pmod{64}$ — concretely `misalignedEntry` (`name = "a"`, 9-byte regular file `"abcdefghi"`), proved to have exact length $80 + 16 + 104 = 200 \equiv 8 \pmod{64}$ (`misalignedEntry_length`, `nar_sha256_block_misalignment`). Prepending such an entry shifts the byte alignment modulo 64 of **every subsequent block** in the archive (`nar_sha256_phase_shift`), invalidating even pre-parsed message schedules!

#### Work-Span (PRAM / DAG) Complexity Summary

Let $N$ be total NAR byte size, $M$ directory entry count, $D$ tree depth, and $P$ distributed compute workers:

| Protocol Regime | Total Work $W$ | Critical-Path Span $S$ | Max Effective Parallelism $W/S$ |
| :--- | :--- | :--- | :--- |
| **Legacy `nix-archive-1` + `narHash`** | $\Theta(N + M \log M)$ | $\Theta(N)$ (single SHA-256 chain) | $O(1)$ |
| **Distributed `NAR-MS-SMT v1` Root Construction** | $\Theta(N + M \cdot D_{\mathrm{eff}})$ | $\Theta(N/P + D_{\mathrm{eff}} + \log P)$ | $\Theta(P)$ (up to $P \approx N / D_{\mathrm{eff}}$) |
| **Dual-Commitment Legacy Bridge (Phase 1)** | $\Theta(N + M \cdot D_{\mathrm{eff}})$ | $\Theta(N/P)$ transfer/layout + $1 \times$ local SHA-256 | $\Theta(P)$ network/disk I/O; single local scan |

Here $D_{\mathrm{eff}} = O(\log M)$ is the effective compacted branch depth for normal directories (and strictly bounded by $9 \cdot \mathrm{NAME\_MAX} = 2295$ even without path compaction). In `NarDistributed/FunctionalAnalysis.lean` (Part D), we formally verify this quantitative **exponential span separation** via `ReduceTree` and `balancedReduceTree`: for $2^k$ chunks/blocks, Merkle–Damgård serial depth is $2^k$ while balanced associative tree reduction span is $k$ (`exponential_span_gap`, `mdSerialDepth_vs_balancedTreeSpan`), bounded logarithmically for arbitrary $n$ (`treeSpan_le_log`, `treeSpan_lt_serial`) alongside an explicit PRAM sharded-serialization span bound (`pram_sharded_span_bound`).

---

## 3. Cryptographic Architecture Comparison: Flat SMT vs. Order-Preserving MS-SMT vs. Nested MS-SMT

From the standpoint of authenticated distributed storage and Nix binary caches (**Axioms I–IV**), *not all Sparse Merkle Trees are created equal*. Choosing the key derivation and nesting discipline determines whether an SMT merely provides set membership or actually unlocks **zero-sort legacy NAR interoperability**.

### 3.1 Candidate Architectures

#### Option A: Flat Hashed MS-SMT (`key = SHA256(full_path)`, depth 256)
- **Construction:** Every file/symlink/empty-dir in the closure is inserted into a single 256-bit MS-SMT at key $k = \mathrm{SHA256}(\text{path})$, with `sumWeight = |serializeEntry(e)|` (or raw file size).
- **Strengths:** Uniformly distributed keys $\implies$ expected depth $\approx \log_2 N$; intrinsically immune to adversarial prefix-grinding DoS; compact fixed 256-bit key space.
- **Fatal Deficit for Legacy NAR Composition:** `SHA256` acts as a pseudorandom permutation that **obliterates lexicographic order**. Two adjacent files `"bin/a"` and `"bin/b"` scatter to unrelated 256-bit quadrants. Consequently, `proofLeftOffset` sums weights of entries with smaller *hashes*, NOT smaller *lexicographic names* — yielding a meaningless number for `nix-archive-1` layout! Reconstructing a legacy NAR still requires downloading every leaf key and running a global sort.

#### Option B: Flat Order-Preserving 9-Bit Prefix-Free Radix MS-SMT (`key = encodeLexKey(full_path)`)
- **Construction:** Encode the entire relative path (up to `PATH_MAX = 4096` bytes) via the 9-bit prefix-free codec into a single global tree of logical depth $9 \times 4096 = 36{,}864$.
- **Strengths:** Preserves exact global lexicographic order and supports single-proof `proofLeftOffset`.
- **Protocol Deficits:**
  1. **Unacceptable Depth & DoS Surface:** 36,864 logical levels inflate uncompressed path verification and worst-case path-grinding cost by $16\times$ over per-component keying.
  2. **No Subdirectory Structural Sharing:** Renaming a top-level directory `lib/` to `lib64/` changes the prefix of every descendant path, forcing complete rehashing of every leaf underneath and breaking `castore`-style content-addressed directory deduplication!
  3. **Directory Framing Mismatch:** A flat path key does not cleanly model the nested `dirOpenBytes` (56 B) and `dirCloseBytes` (16 B) wrappers of intermediate directories without extra sentinel keys.

#### Option C: Nested Per-Directory Order-Preserving MS-SMT + Sub-File Chunk MS-SMT (`NAR-MS-SMT v1` — **Recommended**)
- **Construction:** Mirrors the inductive `NarObj` grammar directly:
  - Each **`directory` node** owns an **Order-Preserving 9-bit Prefix-Free MS-SMT** over its *immediate child names* (`name` bounded by POSIX `NAME_MAX = 255` bytes $\implies$ logical depth $D = 9 \times 255 = 2295$, with compressed proof bitmaps / optional radix compaction). Each leaf commits to `(name, node_type, child_commitment, exact_entry_nar_bytes)`.
  - Each **large `regular` file** ($|c| > B_{\mathrm{chunk}}$, e.g. $64\text{ KiB}$) commits to a nested **Merkle-Sum Chunk SMT** keyed by `uint64be(chunk_idx)` (fixed depth $D_{\mathrm{chunk}} = 32$ or $40$) with `sumWeight = chunk_raw_bytes`.
- **Why Option C Dominates Both A and B:**
  1. **Exact Legacy NAR Offset Composition:** Composing per-directory `proofLeftOffset` values down a path of depth $d$ plus fixed local framing constants yields the **exact byte offset in `nix-archive-1`** for every directory entry *and* every 64 KiB file chunk!
  2. **Subdirectory Content Deduplication & `castore` Isomorphism:** Identical subdirectories at different paths share the **exact same `rootHash` and `sumWeight`**, achieving structural sharing across Nix store paths and clean interop with Snix/Tvix `castore`!
  3. **Bounded Key Space:** Every directory tree is strictly scoped to `NAME_MAX = 255` bytes (never `PATH_MAX = 4096`).
  4. **Exact Cryptographic Mass Conservation:** At every directory node, `nar_obj_len(dir) = 56 + sumWeight(dirSmt) + 16 = sumWeight(dirSmt) + 72`; at every regular file node, `nar_obj_len(reg) = header_len(exec) + 8 + sumWeight(chunkSmt) + padLen(sumWeight(chunkSmt)) + 16`. Byte lengths compose inductively up to the archive root with zero ambiguity.

### 3.2 Side-by-Side Architecture Matrix

| Capability | Legacy Flat NAR + SHA-256 | Flat Hashed MS-SMT (Option A) | Flat Lex MS-SMT (Option B) | **Nested Per-Dir + Chunk MS-SMT (Option C: `NAR-MS-SMT v1`)** |
| :--- | :---: | :---: | :---: | :---: |
| Sequencing-independent Abelian merge ($\oplus$) | No | Yes | Yes | **Yes** |
| Pre-download NAR-bomb prevention (`sumWeight`) | No (`NarSize` unverified until full hash) | Yes | Yes | **Yes (per-dir + per-chunk + root)** |
| $O(D)$ Inclusion & Non-Inclusion proofs | No | Yes ($D=256$) | Yes ($D=36864$) | **Yes ($D_{\mathrm{eff}} = O(\log M)$, max 2295/level)** |
| Proof-derived legacy NAR byte offsets (`proofLeftOffset`) | N/A | **No** (order destroyed) | Partial (misses nested dir wrappers) | **Yes — 100% exact to the byte (entries & chunks)** |
| Out-of-order opportunistic `pwrite` legacy NAR assembly | No | No | Fragile | **Yes — lock-free scatter-gather** |
| Subdirectory deduplication across renames/rebuilds | No | No | No | **Yes (isomorphic to `castore` Merkle DAG)** |
| Authenticated $O(k \log N)$ subtree delta sync | No | Yes | Yes | **Yes (skips unchanged subdirs in $O(1)$!)** |
| Sub-file parallel chunking for multi-GB blobs | No | Only with extra layer | Only with extra layer | **Yes (native nested Chunk MS-SMT)** |
| Computes legacy `narHash` without serial SHA-256 pass | Baseline | No | No | **No (impossible for any tree; see §2.5)** |

---

## 4. Wire & Cryptographic Protocol Specification (`NAR-MS-SMT v1`)

`NAR-MS-SMT v1` translates **Axioms I–IV** into an exact wire format and authenticated subtree synchronization protocol for Nix Archive objects.

### 4.1 Domain-Separated Cryptographic Hashing

To eliminate cross-protocol replay, leaf/branch confusion, and second-preimage attacks, all hash invocations use **double-prefix domain-separated tagged SHA-256**:

$$\mathrm{TagHash}(T, m) \triangleq \operatorname{SHA256}\!\left(\operatorname{SHA256}(T) \mathbin{\Vert} \operatorname{SHA256}(T) \mathbin{\Vert} m\right)$$

> **Formalization Note:** The Lean 4 proof kernel in `NarDistributed/MsSmt.lean` parameterizes all algebraic, soundness, and offset theorems over an abstract `HashSpec (V Digest : Type)` (`emptyHash`, `leafHash`, `branchHash`) so proofs hold for *any* collision-resistant hash instantiation (SHA-256, BLAKE3, Poseidon). The executable simulator (`Main.lean`) instantiates `HashSpec` using kernel-verified pure-Lean FIPS 180-4 SHA-256 (`NarDistributed/Sha256.lean`) with explicit domain-separated tags and 8-byte big-endian `sumWeight` commitment.

#### Domain Tag Registry (`NAR-MS-SMT v1`)

| Tag String $T$ | Role | Exact Preimage $m$ |
| :--- | :--- | :--- |
| `"nar-mssmt-v1/empty"` | Base empty leaf digest at height $0$ | `0x00^32` (32 zero bytes) |
| `"nar-mssmt-v1/branch"` | Internal MS-SMT branch node | `leftHash (32B) \|\| rightHash (32B) \|\| u64be(sumLeft + sumRight) (8B)` |
| `"nar-mssmt-v1/leaf"` | Directory-tree MS-SMT leaf | `u8(nodeKind) \|\| u16be(len(name)) \|\| name \|\| payloadCommitment (32B) \|\| u64be(entryNarLen) (8B)` |
| `"nar-mssmt-v1/reg-inline"` | Inline small regular file ($\le B_{\mathrm{chunk}}$) | `u8(execBit) \|\| u64be(len(contents)) \|\| contents` |
| `"nar-mssmt-v1/reg-chunked"` | Chunked large regular file ($> B_{\mathrm{chunk}}$) | `u8(execBit) \|\| chunkTreeRootHash (32B) \|\| u64be(chunkTreeSumWeight) (8B)` |
| `"nar-mssmt-v1/symlink"` | Symlink node commitment | `u64be(len(target)) \|\| target` |
| `"nar-mssmt-v1/dir"` | Directory node commitment | `dirSmtRootHash (32B) \|\| u64be(dirSmtSumWeight) (8B)` |
| `"nar-mssmt-v1/chunk-leaf"` | Chunk-tree MS-SMT leaf | `rawChunkBytes \|\| u64be(len(rawChunkBytes)) (8B)` |

#### Canonical Empty Subtree Tower & Sparsity Invariant

Empty subtrees at height $h \in \{0, \dots, D\}$ have `sumWeight = 0` and precomputed deterministic digests:
$$H_{\mathrm{empty}}(0) = \mathrm{TagHash}(\text{"nar-mssmt-v1/empty"},\; 0^{32})$$
$$H_{\mathrm{empty}}(h+1) = \mathrm{TagHash}(\text{"nar-mssmt-v1/branch"},\; H_{\mathrm{empty}}(h) \mathbin{\Vert} H_{\mathrm{empty}}(h) \mathbin{\Vert} \mathrm{u64be}(0))$$

**Canonical Collapse Rule (`mkBranch`):** Whenever a branch would join two empty subtrees (`branch empty empty`), it MUST collapse canonically to `empty`. This guarantees that the tree representation is **uniquely determined by its key-value set**, independent of insertion, deletion, or merge history.

**Sum Overflow Rule (Consensus-Critical):** Every branch construction MUST enforce checked 64-bit unsigned addition:
$$w_{\mathrm{left}} + w_{\mathrm{right}} < 2^{64}.$$
Any proof or branch claiming wrapping 64-bit arithmetic MUST be rejected immediately (preventing modular-wraparound NAR bombs!).

---

### 4.2 9-Bit Prefix-Free Order-Preserving Lexicographic Key Codec (`encodeLexKey`)

#### Why 8-Bit Zero-Padding Fails Mathematically
On an arbitrary byte alphabet $\mathbb{B}^*$, padding byte strings to fixed length $M$ with trailing `0x00` bytes violates injectivity: `"a"` and `"a\x00"` map to the identical bitstring, even though `"a" <_{\mathrm{lex}} "a\x00"`. While POSIX forbids NUL bytes inside filenames, formalizing the protocol over general byte strings without hidden assumptions requires a strictly prefix-free code.

#### Exact 9-Bit Frame Encoding
For a fixed maximum byte length $M$ (in production per-directory trees, $M = \mathrm{NAME\_MAX} = 255$, giving fixed logical depth $D = 9M = 2295$ bits):
- For each byte index $j \in \{0, \dots, M-1\}$:
  - If $j < |s|$ (byte $b = s[j]$ is present): emit **`1`** followed by the **8 MSB-first bits** of $b$:
    $$\mathrm{frame}(b) = [1,\; (b \gg 7)\&1,\; (b \gg 6)\&1,\; \dots,\; b\&1] \in \{0,1\}^9.$$
  - If $j \ge |s|$ (past end of string): emit **9 zero bits**:
    $$\mathrm{padFrame} = [0, 0, 0, 0, 0, 0, 0, 0, 0] \in \{0,1\}^9.$$

**Core Properties (Formally Verified in Lean 4):**
1. **Strict Order Isomorphism:** For all $s, t \in \mathbb{B}^*$ with $|s| \le M$ and $|t| \le M$,
   $$s <_{\mathrm{lex}} t \iff \operatorname{encodeLexKey}_M(s) <_{\mathrm{bit}} \operatorname{encodeLexKey}_M(t).$$
   *Why it works:* At the first differing byte position $j$, if $s$ ended while $t$ continues, $s$ emits sentinel bit `0` while $t$ emits sentinel bit `1`, yielding $0 < 1$ (`s < t`). If both have bytes $s[j] \ne t[j]$, both emit sentinel bit `1`, and the subsequent 8 MSB-first bits compare $s[j]$ vs. $t[j]$ as unsigned integers!
2. **Strict Injectivity:** $\operatorname{encodeLexKey}_M(s) = \operatorname{encodeLexKey}_M(t) \implies s = t$ for all $|s|, |t| \le M$.

#### Compressed Wire Proofs & Path-Compaction Mitigation
A naive proof of depth $D = 2295$ transmitting all 2,295 `(sibHash, sibWeight)` pairs would consume $2295 \times 40 = 91{,}800$ bytes per entry — completely unacceptable on the wire.

Exploiting sparsity (where $> 99\%$ of sibling subtrees along any path equal the canonical precomputed empty digest $H_{\mathrm{empty}}(h)$ with weight `0`, **Axiom IV**):
- A **`CompressedSmtProof`** transmits:
  1. `bitLen : uint16be` ($= 2295$ for standard per-directory trees; smaller if negotiated per-dir `maxNameLen` is committed in the directory header);
  2. `nonEmptyLevels : RLEBitset` (sparse sorted list of `uint16be` level indices $h \in [0, D-1]$ where the sibling subtree is non-empty);
  3. `siblings : (sibHash : [32]u8, sibWeight : u64be)[]` — strictly one 40-byte entry per listed non-empty level.
- Every omitted level $h$ is reconstructed deterministically by the verifier using the precomputed table `(H_empty(h), 0)`.
- **Wire Size in Practice:** For a directory with $n = 10{,}000$ entries, expected non-empty siblings along a path is $\approx \log_2 n + 9 \cdot \bar{p}_{\mathrm{shared}}$ (typically $15\text{–}35$ siblings), producing a compressed wire proof of **$650\text{–}1{,}500$ bytes** — a **$60\times\text{–}140\times$ reduction** over naive full-depth proofs!
- **CPU Verification Optimization (Path-Compaction / Shortcut Nodes):** Computing 2,295 sequential SHA-256 compressions per proof takes $\approx 0.18\text{ ms}$ on a modern CPU with SHA-NI (or $\approx 0.9\text{ ms}$ in software) — fast for hundreds of files, but a potential CPU bottleneck for 100,000-file trees. Two complementary mitigations apply:
  1. **Batched Subtree / Multi-Proof Verification (Phase 1):** When downloading $m$ entries from the same directory, shared internal branch nodes are hashed **once** across the batch, cutting total directory verification work from $O(m \cdot D)$ to $O(m \cdot \bar{d}_{\mathrm{split}} + D)$ (typically $< 20$ hashes per file!).
  2. **Dynamic Per-Directory `keyMaxBytes` Header (Spec Parameter):** Committing `maxNameBytes = ceil_pow2(max_{e \in D} |e.name|)` (e.g., 16, 32, 64, 128, or 255 bytes) inside the `"nar-mssmt-v1/dir"` tag slashes logical depth $D = 9 \cdot \mathrm{maxNameBytes}$ by $8\times\text{–}16\times$ for 99.9% of real Nix directories (where filenames are $< 32$ bytes, giving $D = 288$ bits — comparable to a standard 256-bit hash tree!).

---

### 4.3 Proof-Derived Byte-Offset Extraction & Multi-Level Scatter-Gather Composition

#### Single-Directory Offset Formula (The Bridge Theorem)
Given key $k = [b_0, b_1, \dots, b_{D-1}] \in \{0,1\}^D$ (MSB first, where $b_0$ is the root split) and verified inclusion proof $\pi = [(h_0, w_0), \dots, (h_{D-1}, w_{D-1})]$, define:

$$\operatorname{proofLeftOffset}(k, \pi) \triangleq \sum_{\substack{0 \le i < D \\ b_i = \mathrm{true}}} w_i.$$

**Theorem (`proofLeftOffset_eq_strictlySmallerSum`, `mssmt_proof_offset_eq_nar_entry_offset`, `verifyProof_complete_offset`):**  
For every canonical MS-SMT $T$ constructed from distinct bounded-name directory entries $E$ with weights $w(e) = |\varphi_{\mathrm{entry}}(e)|$, and every $e = (s, o) \in E$ with key $k = \operatorname{encodeLexKey}_M(s)$:
1. **Verification Soundness:** $\operatorname{verifyProof}(H, H_{\mathrm{leaf}}(e, w(e)), w(e), k, \pi) = (\operatorname{rootHash}(H, T), \operatorname{sumWeight}(T))$ (and analogously for absent keys against `H.emptyHash 0`).
2. **Cryptographic Completeness / Tamper-Resistance (`CollisionFree`):** Under a collision-free `HashSpec`, *any* untrusted packet `(e', w', π')` that verifies against `(rootHash H T, sumWeight T)` MUST satisfy `lookup T k = some (e', w')` and `proofLeftOffset k π' = strictlySmallerSum T k` (`verifyProof_complete_inclusion`, `verifyProof_complete_offset`; and similarly `verifyProof_complete_non_inclusion` for empty leaves).
3. **Exact Offset Identity:** $\operatorname{proofLeftOffset}(k, \pi) = \operatorname{entryOffset}(\operatorname{sortEntries}(E), e)$ (and $+ 80$ for global offset inside a top-level NAR archive, `mssmt_proof_offset_eq_full_nar_offset`).
4. **Order-Independent Untrusted Scatter-Gather Reconstruction:** For *any* permutation $\sigma$ of the entries — including untrusted peer packets verified solely against `(rootHash, sumWeight)` under `CollisionFree` (`scatterGatherVerified_reconstructs_exact_nar`) — writing each $\varphi_{\mathrm{entry}}(e)$ into a pre-allocated byte array at its proof-derived offset produces **byte-for-byte identical** $\varphi_{\mathrm{dir}}(\operatorname{sortEntries}(E))$ (`scatterGather_reconstructs_exact_nar`) and full `serializeNar (.directory E)` (`scatterGatherNar_eq_serializeNar`).

#### Multi-Level Nested Directory & Sub-File Chunk Offset Composition
Let $o_{\mathrm{root}}$ be a top-level directory archive.
1. **Root Directory Framing:**
   $$\operatorname{GlobalDirBase}(\text{root}) = \underbrace{24}_{\text{narMagic}} + \underbrace{56}_{\text{dirOpen}} = 80.$$
   Total legacy NAR size:
   $$\operatorname{NarSize}(o_{\mathrm{root}}) = 80 + \operatorname{sumWeight}(T_{\mathrm{root}}) + \underbrace{16}_{\text{dirClose}} = \operatorname{sumWeight}(T_{\mathrm{root}}) + 96.$$
2. **Recursive Descent Into Subdirectory $s_i$:**  
   Given a parent directory's global entries base $B_{\mathrm{parent}}$, an entry named $s_i$ with verified parent proof $\pi_i$ begins at:
   $$\operatorname{EntryOffset}(s_i) = B_{\mathrm{parent}} + \operatorname{proofLeftOffset}(k_{s_i}, \pi_i).$$
   Its inner `node` begins immediately after the entry wrapper tokens `entry`, `(`, `name`, `narStr(s_i)`, `node`:
   $$\operatorname{NodeOffset}(s_i) = \operatorname{EntryOffset}(s_i) + 64 + |\operatorname{narStr}(s_i)|.$$
   - If the node is a **nested `directory`**, its children's base offset is:
     $$B_{\mathrm{child}} = \operatorname{NodeOffset}(s_i) + \underbrace{56}_{\text{dirOpen}}.$$
     Inducting along an arbitrary-depth chain of nested directories (`NestedProofPath.step` $\dots$ `NestedProofPath.leaf`) yields the exact recursive offset functional `nestedNarOffset path = 80 + nestedProofLeftOffset path` (formally verified in `NarDistributed/LexOrderBridge.lean` to extract the verbatim `serializeEntry` slice inside `serializeNar (.directory rootEntries)` for both honest extracted proofs via `nestedProofLeftOffset_nar_slice` / `nestedProofLeftOffset_nar_drop_take` and **untrusted verified proof chains** under `CollisionFree` via `verifiedNestedProof_nar_slice` / `verifiedNestedProof_nar_drop_take`).
   - If the node is a **chunked `regular` file** (with executable flag $\mathrm{exec} \in \{0,1\}$ and chunk tree $T_{\mathrm{chunk}}$), its raw content bytes begin at:
     $$\operatorname{ContentOffset}(s_i) = \operatorname{NodeOffset}(s_i) + \underbrace{48}_{\text{(, type, regular}} + \underbrace{32 \cdot \mathrm{exec}}_{\text{executable, ""}} + \underbrace{16}_{\text{contents}} + \underbrace{8}_{\text{u64le(|c|)}}.$$
     Chunk $j$ with verified chunk proof $\pi_{\mathrm{chunk}, j}$ is written directly at:
     $$\operatorname{ChunkOffset}(s_i, j) = \operatorname{ContentOffset}(s_i) + \operatorname{proofLeftOffset}(j, \pi_{\mathrm{chunk}, j}),$$
     with trailing zero padding of length $\operatorname{padLen}(\operatorname{sumWeight}(T_{\mathrm{chunk}}))$ followed by `narStr(")")` (16 B) and closing entry `narStr(")")` (16 B) written deterministically from the file's leaf metadata alone!

```mermaid
sequenceDiagram
    participant Cache as "Binary Cache / NarSync"
    participant Client as "Upgraded Nix Client"
    participant PeerA as "Peer A (Shard 2)"
    participant PeerB as "Peer B (Shard 1)"
    participant Disk as "Pre-Allocated Sparse File"

    Client->>Cache: "GET /<hash>.narinfo (verified NarSmtRoot + NarSmtSig)"
    Cache-->>Client: "NarHash, NarSize, NarSmtRoot, sumWeight, NarSmtSig"
    Note over Client: "Verify NarSmtSig & sumWeight + 96 == NarSize (NAR-bomb check)"
    Client->>Disk: "ftruncate(fd, NarSize); write fixed 80B header & 16B trailer"

    par Opportunistic Out-of-Order Fetch
        Client->>PeerA: "FetchProof(root, key_2) + payload_2"
        PeerA-->>Client: "(entryBytes_2, CompressedSmtProof_2)"
        Note over Client: "Verify proof -> rootHash; off_2 = 80 + proofLeftOffset(k_2, pi_2)"
        Client->>Disk: "pwrite(fd, entryBytes_2, off_2)"
    and
        Client->>PeerB: "FetchProof(root, key_1) + payload_1"
        PeerB-->>Client: "(entryBytes_1, CompressedSmtProof_1)"
        Note over Client: "Verify proof -> rootHash; off_1 = 80 + proofLeftOffset(k_1, pi_1)"
        Client->>Disk: "pwrite(fd, entryBytes_1, off_1)"
    end

    Note over Client,Disk: "Bit-exact legacy nix-archive-1 assembled! Optional Phase 1 local SHA-256 == NarHash"
```

---

### 4.4 Authenticated Subtree Delta Sync RPC Primitives (`NarSync` for Nix Substituters)

Directly realizing **Axiom IV**, a **Nix `NarSync` service** (stateless authenticated proof repository layered over binary caches, build farms, or peer substituters without trusting any single server) exposes five minimal, cacheable RPC primitives (bindable over HTTP/2 + Protobuf, gRPC, or libp2p/iroh streams):

```protobuf
// Conceptual NAR-MS-SMT v1 Authenticated Subtree Sync Interface (Axiom IV)
service NarSync {
  // 1. Fetch authenticated root commitments for a batch of store paths.
  rpc SyncRoots(SyncRootsRequest) returns (SyncRootsResponse);

  // 2. Fetch a bounded radix window of internal branches (minimizes RTTs on sparse trees).
  rpc FetchBranch(FetchBranchRequest) returns (FetchBranchResponse);

  // 3. Fetch inclusion proof + leaf metadata (or cryptographic non-inclusion proof) for a key path.
  rpc FetchProof(FetchProofRequest) returns (FetchProofResponse);

  // 4. Interactive / 2-round O(k log N) delta discovery between a local and remote root.
  rpc DiffSubtree(DiffSubtreeRequest) returns (DiffSubtreeResponse);

  // 5. Fetch a single verified sub-file chunk for large regular files.
  rpc FetchChunk(FetchChunkRequest) returns (FetchChunkResponse);
}
```

| RPC Primitive | Inputs | Outputs | Complexity / Purpose |
| :--- | :--- | :--- | :--- |
| **`SyncRoots`** | `storePaths[]` | `(narSmtRoot, sumWeight, narHash, narSize, narSmtSig)[]` | Authenticated root anchor mapping immutable store paths to `(rootHash, sumWeight)`. |
| **`FetchBranch`** | `(rootHash, bitPrefix, windowDepth)` | Compact branch frontier `(childHash, childSumWeight)[]` | Batches 8–16 levels per round trip; amortizes network latency. |
| **`FetchProof`** | `(rootHash, pathComponents[])` | `(LeafValue \| NonInclusionFlag, CompressedSmtProofChain)` | End-to-end cryptographic verification of presence *or* absence without trusting the server. |
| **`DiffSubtree`** | `(localRoot, remoteRoot, maxRounds)` | List of differing `(dirRoot, key)` leaves & missing chunk indices | $O(k \log N)$ incremental cache federation & rebuild upload/download sync; identical subtrees prune in $O(1)$! |
| **`FetchChunk`** | `(chunkTreeRoot, chunkIdx)` | `(rawChunkBytes, CompressedSmtProof)` | Opportunistic multi-peer striping & deduplicated blob transfer for large files. |

---

## 5. Adversarial Threat Model & Cryptographic Mitigations

We assume a **Dolev–Yao network adversary** controlling arbitrary P2P peers, mirrors, CDNs, and untrusted build-cache proxies, while the client trusts ONLY its configured Nix `trusted-public-keys` (Ed25519 signing keys of binary caches) or a content-addressed derivation hash.

| # | Threat / Attack Vector | Concrete Exploitation Mechanism | Cryptographic & Protocol Mitigation in `NAR-MS-SMT v1` |
| :-: | :--- | :--- | :--- |
| **1** | **Deep Shared-Prefix / Proof-Inflation DoS** | Adversary crafts filenames sharing 254 identical bytes (`"aaa...a1"`, `"aaa...a2"`) to force maximal split depth ($D = 2295$) and inflate proof size or verifier CPU. | (a) Nested per-directory scoping caps key length at `NAME_MAX = 255` (never `PATH_MAX = 4096`). (b) RLE-compressed wire proofs omit all empty levels. (c) Dynamic per-directory `maxNameBytes` header keeps typical trees at $D \le 288$. (d) Verifiers enforce per-peer verification work budgets & batch multi-proof hashing (hashing shared prefixes once). |
| **2** | **NAR-Bomb / Decompression & Size-Inflation DoS** | Malicious mirror serves a tiny zstd-compressed payload expanding to 100 GiB, or lies about `sumWeight` to overflow a 64-bit counter (`2^64 - 1 + 100 = 99`) and pass a small `NarSize` check. | (a) Every branch hash commits to `u64be(sumLeft + sumRight)` with **mandatory checked 64-bit addition** (reject on overflow). (b) Before downloading any payload, client verifies `sumWeight(root) + framing == NarSize` and checks `sumWeight <= localDiskQuota`. (c) Any peer sending bytes exceeding the verified leaf's `sumWeight` is aborted and banned immediately. |
| **3** | **Equivocation / Split-View & Omission Attacks** | Malicious `NarSync` peer serves a consistent-looking subset of directory entries while silently omitting a security-critical file (e.g., `/etc/policy.conf`), or serves inconsistent entries to two workers. | (a) **Non-Inclusion Proofs:** querying a path yields either its verified payload or a cryptographic proof of `emptyHash(0)` (`verifyProof_complete_non_inclusion`). (b) **Full-Tree Non-Equivocation & Tamper Evidence:** under `CollisionFree` (proved non-vacuous via `symHashSpec_collisionFree`), `rootHash` uniquely determines both the canonical tree structure and total `sumWeight` (`rootHash_injective`), and mutating or inserting any leaf strictly alters `rootHash` (`rootHash_tamper_evident`, `rootHash_insert_absent_ne`). (c) **Byte-Mass Completeness:** omitting *any* entry reduces accumulated written bytes strictly by $\ge 160$ bytes, causing total assembled mass $< \operatorname{sumWeight}(\text{root})$ and leaving uninitialized gaps detected immediately before commit. |
| **4** | **Hash Grinding, Second-Preimage & Node-Type Confusion** | Attacker tries to substitute a serialized leaf payload as a branch preimage (`64+8 = 72` bytes), or confuse an empty subtree with a zero-weight leaf, or collide a symlink with a regular file. | (a) Strict **domain-separated tagged hashes** (`empty`, `branch`, `leaf`, `reg-inline`, `reg-chunked`, `symlink`, `dir`, `chunk-leaf`) make preimage domains pairwise disjoint. (b) Canonical `mkBranch` collapses `branch empty empty` to `empty`. (c) Valid NAR entries always have `entryNarLen >= 160 > 0`, making zero-weight populated leaves invalid by construction. |
| **5** | **Stale Proofs & Mutable-Tree Race Conditions** | During concurrent subtree synchronization or incremental rebuilds, a peer replies with a valid proof anchored to an *older* root hash, causing mismatched offsets during scatter-gather assembly. | Every `FetchProof` and `FetchChunk` request pins the immutable target `rootHash` (bound to a single immutable Nix store path). The verifier checks `verifyProof(...) == (pinnedRootHash, pinnedSumWeight)` for *every* fragment; a stale proof against any other root fails instantly. |
| **6** | **Mixed Legacy / Upgraded Cache Downgrade & Unsigned Extension Substitution** | **Subtle Nix `.narinfo` Gap:** Nix's legacy Ed25519 `Sig:` signs ONLY `1;<StorePath>;<NarHash>;<NarSize>;<References>` — it does **NOT** sign unknown fields! An active MITM on an HTTP cache could inject a forged `NarSmtRoot` while keeping the valid legacy `Sig:`. | (a) **Companion Signature (`NarSmtSig:`):** Upgraded caches sign `2;<StorePath>;<NarHash>;<NarSize>;<NarSmtSpec>;<NarSmtRoot>;<References>` with their trusted Ed25519 key; upgraded clients refuse unsigned `NarSmtRoot` extensions unless configured for untrusted-P2P verify-before-commit mode. (b) **Phase 1 Defense-in-Depth:** Even if an adversary forges an unauthenticated mirror's SMT root, the client verifies `SHA256(assembledNar) == NarHash` (authenticated by legacy `Sig:`) before registering the path in `/nix/store`, reducing the attack to detectable bandwidth waste with automatic fallback to legacy `URL:`. |

---

## 6. Lean 4 Formalization Cross-Reference Table

Every foundational mathematical, cryptographic, bridging, and welfare-economic claim in this document is machine-checked in pure Lean 4.36.0 (`Init`/`Std` only, **zero Mathlib**, **zero `sorry`**, **zero custom axioms**, **zero `native_decide`** — audited via `#print axioms` to depend exclusively on standard Lean foundations `propext`, `Classical.choice`, `Quot.sound`).

| Document Claim / Protocol Invariant | Mathematical Statement | Lean 4 Module (Namespace) | Verified Theorem / Definition Identifier(s) |
| :--- | :--- | :--- | :--- |
| **NAR 8-byte alignment & framing lengths** | `padLen n < 8`, `8 ∣ (n + padLen n)`, `8 ∣ \|narStr bs\|`, `8 ∣ \|serializeNar o\|`, framing `24/56/16` B | `NarDistributed/NarSpec.lean` (`NarDistributed`) | `padLen_lt`, `add_padLen_mod_eight`, `u64le_length`, `narStr_length_mod_eight`, `narMagicBytes_length`, `dirOpenBytes_length`, `dirCloseBytes_length`, `serializeObj_length_mod_eight`, `serializeEntry_length_mod_eight`, `serializeDirEntries_length_mod_eight`, `serializeNar_length_mod_eight` |
| **Prefix-free framing & full-archive wire injectivity** | `u64le`/`narStr` injectivity; verified streaming decoder `parseNar` with round-trip & full canonical archive uniqueness (`CanonicalNarObj`) | `NarDistributed/NarSpec.lean` (`NarDistributed`) | `u64le_injective`, `narStr_injective`, `CanonicalNarObj`, `CanonicalDirEntries`, `decodeU64le`, `parseNarStr`, `parseNar`, `decodeU64le_u64le`, `parseNarStr_narStr`, `parseNar_serializeNar`, `serializeNar_injective`, `serializeObj_injective`, `serializeEntry_injective` |
| **Strict positive entry & archive lower bounds** | `\|serializeObj\| ≥ 72`, `\|serializeEntry\| ≥ 160` (and `≥ 88`, `> 0`), `\|serializeNar\| ≥ 96` | `NarDistributed/NarSpec.lean` (`NarDistributed`) | `serializeObj_length_ge_72`, `serializeEntry_length_ge_160`, `serializeEntry_length_ge_88`, `serializeEntry_length_pos`, `serializeNar_length_ge_96` |
| **Unsigned-byte lexicographic total order** | `byteListLt` is irreflexive, asymmetric, transitive, trichotomous; `byteListLe` total preorder; prefix/append laws | `NarDistributed/NarSpec.lean` (`NarDistributed`) | `byteListLt_irrefl`, `byteListLt_asym`, `byteListLt_trans`, `byteListLt_trichotomy`, `byteListLt_ne`, `byteListLt_prefix`, `byteListLt_append_left`, `byteListLe_antisymm`, `byteListLe_total`, `byteListLe_trans` |
| **Canonical deterministic directory sort** | `sortEntries es` is a unique `Perm`, `Pairwise` sorted under `byteListLt` for distinct names | `NarDistributed/NarSpec.lean` (`NarDistributed`) | `sortEntries_perm`, `sortEntries_pairwise_le`, `sortEntries_pairwise_lt`, `sortEntries_idempotent`, `pairwise_lt_perm_eq`, `sortEntries_perm_eq` |
| **Q1 Positive: Free-monoid homomorphism** | `serializeDirEntries (xs ++ ys) = serializeDirEntries xs ++ serializeDirEntries ys` | `NarDistributed/FunctionalAnalysis.lean` (`NarDistributed`) | `serializeDirEntries_nil`, `serializeDirEntries_append`, `serializeDirEntries_singleton`, `serializeDirEntries_eq_flatMap` |
| **Q1 Positive: Subtree independence & sharded assembly** | `(shards.map serializeDirEntries).flatten = serializeDirEntries shards.flatten` | `NarDistributed/FunctionalAnalysis.lean` (`NarDistributed`) | `subtree_independence`, `parallel_shard_serialization`, `parallel_nar_directory_assembly` |
| **Q1 Negative (Volterra): Prefix-sum properties & global shift** | `entryOffset (e₀ :: xs) (i + 1) ≠ entryOffset xs i`; exact filter-`<` equivalence | `NarDistributed/FunctionalAnalysis.lean` (`NarDistributed`) | `entryOffset`, `entryOffset_mod_eight`, `entryOffset_strict_mono`, `entryOffset_eq_filter_lt_sum`, `lex_insertion_global_shift` |
| **Q1 Negative (Fréchet): Unbounded linear perturbation mass** | `offsetPerturbationMass e₀ xs = xs.length * (serializeEntry e₀).length`, unbounded over strictly sorted distinct-name directories | `NarDistributed/FunctionalAnalysis.lean` (`NarDistributed`) | `offsetPerturbationMass`, `strictlyGreaterEntries`, `strictlyGreaterEntries_pairwise_lt`, `perturbation_mass_linear`, `perturbation_mass_unbounded` |
| **Q1 Negative (Open-World): No local offset predictor** | `¬ ∃ f` predicting final offset across all valid sorted completions (for any observation set) | `NarDistributed/FunctionalAnalysis.lean` (`NarDistributed`) | `open_world_offset_uncomputable`, `open_world_offset_uncomputable_for_any_obs` |
| **Q1 Negative (Crypto): Constructive pigeonhole collision** | Any `f : Fin m → Fin n` with `n < m` has `b₁ ≠ b₂` with `f b₁ = f b₂` | `NarDistributed/FunctionalAnalysis.lean` (`NarDistributed`) | `pigeonhole_not_injective`, `md_pigeonhole_iv_collision` |
| **Q1 Negative (Crypto): Merkle–Damgård & Davies–Meyer non-factorizability** | State-message entanglement $\implies \neg \exists \mathrm{combine}$; minimal & bijective involutive cipher witnesses | `NarDistributed/FunctionalAnalysis.lean` (`NarDistributed`) | `mdFold`, `mdFold_append`, `md_no_combiner_of_entanglement`, `toy_davies_meyer_no_combiner`, `dmCipher_involutive`, `bijective_davies_meyer_no_combiner` |
| **Q1 Negative (Crypto): 8-byte NAR vs. 64-byte SHA-256 misalignment** | `misalignedEntry` has length `200 ≡ 8 (mod 64)`, shifting every downstream SHA-256 phase | `NarDistributed/FunctionalAnalysis.lean` (`NarDistributed`) | `misalignedEntry`, `misalignedEntry_length`, `nar_sha256_block_misalignment`, `nar_sha256_phase_shift` |
| **Q1/Q2 Quantitative Span Gap: Parallel Tree vs. Serial MD** | Balanced associative tree span $k$ vs. $2^k$ serial MD depth; $O(\log n)$ bound & PRAM sharded serialization bound | `NarDistributed/FunctionalAnalysis.lean` (`NarDistributed`) | `ReduceTree`, `balancedReduceTree`, `mdSerialDepth`, `balancedTreeSpan`, `ceilLog2`, `maxShardBytes`, `reduceTree_eval_eq_foldl`, `balancedReduceTree_serializeDirEntries`, `exponential_span_gap`, `mdSerialDepth_vs_balancedTreeSpan`, `treeSpan_le_log`, `treeSpan_lt_serial`, `pram_sharded_span_bound` |
| **Q2 Core: Fixed-depth bit keys & canonical MS-SMT** | Strict total order on `BitKey d`; `mkBranch` canonicity, extensionality, lookup laws | `NarDistributed/MsSmt.lean` (`NarDistributed.MsSmt`) | `BitKey`, `bitKeyLt_irrefl`, `bitKeyLt_asymm`, `bitKeyLt_trans`, `bitKeyLt_trichotomous`, `HashSpec`, `HashSpec.fromEmptyLeafCached`, `Canonical`, `mkBranch_canonical`, `smt_ext`, `lookup_insert_same`, `lookup_insert_other` |
| **Q2 Core: Sequencing-independent permutation invariance** | Distinct-key `xs ~ ys` $\implies$ identical `buildSmt`, `rootHash`, and `sumWeight` | `NarDistributed/MsSmt.lean` (`NarDistributed.MsSmt`) | `insert_comm`, `insertAll_perm_invariant`, `buildSmt_perm_invariant`, `rootHash_buildSmt_perm_invariant`, `sumWeight_buildSmt_perm_invariant` |
| **Q2 Core: Abelian monoid distributed merge (`⊕`)** | Disjoint `merge` is unital, commutative, associative, conserves `sumWeight`, splits `buildSmt` | `NarDistributed/MsSmt.lean` (`NarDistributed.MsSmt`) | `merge_empty_left`, `merge_empty_right`, `lookup_merge`, `merge_comm`, `merge_assoc`, `sumWeight_merge`, `merge_buildSmt_append`, `merge_buildSmt_append_of_distinctKeys` |
| **Q2 Core: Inclusion & non-inclusion soundness + completeness** | `verifyProof` reconstructs `(rootHash, sumWeight)` (soundness) and is tamper-resistant under `CollisionFree` (completeness) | `NarDistributed/MsSmt.lean` (`NarDistributed.MsSmt`) | `CollisionFree`, `extractProof`, `verifyProof`, `verifyProof_sound_inclusion`, `verifyProof_sound_non_inclusion`, `verifyProof_complete_inclusion`, `verifyProof_complete_non_inclusion` |
| **Q2 Core: Full-tree non-equivocation, tamper evidence & non-vacuity** | Under `CollisionFree` (witnessed axiom-free by `symHashSpec`), `rootHash` uniquely determines tree + `sumWeight`; mutating/inserting alters `rootHash` | `NarDistributed/MsSmt.lean` (`NarDistributed.MsSmt`) | `rootHash_injective`, `rootHash_tamper_evident`, `rootHash_insert_absent_ne`, `SymDigest`, `symHashSpec`, `symHashSpec_collisionFree` |
| **Q2 Crown Jewel: Proof-derived left offset** | `proofLeftOffset k (extractProof H t k) = strictlySmallerSum t k` & verified-packet completeness | `NarDistributed/MsSmt.lean` (`NarDistributed.MsSmt`) | `strictlySmallerSum`, `proofLeftOffset`, `proofLeftOffset_eq_strictlySmallerSum`, `proofLeftOffset_add_weight_le`, `verifyProof_complete_offset` |
| **Q2 Bridge: 9-bit prefix-free lexicographic isomorphism** | `byteListLt s t = true ↔ bitKeyLt (encodeLexKey M s) (encodeLexKey M t) = true`, injectivity | `NarDistributed/LexOrderBridge.lean` (`NarDistributed.LexOrderBridge`) | `encodeLexKey`, `bitKeyLt_consByteMSB`, `encodeLexKey_lt_eq`, `encodeLexKey_strict_mono`, `encodeLexKey_injective` |
| **Q2 Bridge: Exact NAR weight & inorder byte equivalence** | `sumWeight` equals NAR dir byte length; `toSortedList` flattens to exact `serializeDirEntries (sortEntries entries)` | `NarDistributed/LexOrderBridge.lean` (`NarDistributed.LexOrderBridge`) | `buildNarDirSmt`, `buildNarDirSmt_perm_invariant`, `toSortedList_buildNarDirSmt_eq`, `mssmt_total_weight_eq_nar_dir_len`, `mssmt_inorder_eq_nar_dir_bytes` |
| **Q2 Bridge: Proof-derived NAR offsets & untrusted scatter-gather** | `proofLeftOffset` equals canonical `entryOffset` (`+80` full NAR); arbitrary-order scatter-gather writes reconstruct exact legacy NAR | `NarDistributed/LexOrderBridge.lean` (`NarDistributed.LexOrderBridge`) | `mssmt_proof_offset_eq_nar_entry_offset`, `mssmt_proof_offset_eq_full_nar_offset`, `writeSlice_comm`, `scatterWrite_perm_invariant`, `scatterGather_reconstructs_exact_nar`, `scatterGatherNar_eq_serializeNar`, `scatterGatherVerified_reconstructs_exact_nar` |
| **Q2 Bridge: Multi-level nested recursive directory offsets** | Arbitrary-depth `NestedProofPath` composes per-dir `proofLeftOffset` + `entryHeaderLen` + `56` to locate exact `serializeEntry` slices in `serializeNar` (both honest & untrusted verified chains) | `NarDistributed/LexOrderBridge.lean` (`NarDistributed.LexOrderBridge`) | `entryHeaderBytes`, `entryHeaderLen`, `entryHeaderBytes_length`, `serializeEntry_eq_header_obj`, `serializeEntry_directory_decomp`, `NestedProofPath`, `nestedProofLeftOffset`, `nestedNarOffset`, `ValidNestedProof`, `VerifiedNestedProof`, `nestedProofLeftOffset_dir_slice`, `nestedProofLeftOffset_nar_slice`, `nestedProofLeftOffset_nar_drop_take`, `verifiedNestedProof_to_valid`, `verifiedNestedProof_nar_slice`, `verifiedNestedProof_nar_drop_take` |
| **Kernel-verified FIPS 180-4 SHA-256** | Prime-derived pure-Lean SHA-256 (strictly ascending primes) verified on NIST vectors (`""`, `"abc"`, 448-bit) by kernel `decide` | `NarDistributed/Sha256.lean` (`NarDistributed.Sha256`) | `first64Primes_valid`, `padMessage_length_mod64`, `sha256_length`, `sha256_empty_vec`, `sha256_abc_vec`, `sha256_448bit_vec` |
| **Welfare Economics: Kaldor–Hicks $\iff$ Balanced Pareto** | Constructive budget-balanced `compensationSchedule` turns any Kaldor–Hicks surplus into strict Pareto improvement | `NarDistributed/KaldorHicks.lean` (`NarDistributed.KaldorHicks`) | `totalNetWelfare_eq_gain_sub_loss`, `totalNetWelfare_conserved`, `pareto_implies_kaldorHicks`, `zero_losers_kaldorHicks_is_pareto`, `compensationSchedule_budgetBalanced`, `kaldorHicks_to_pareto_via_compensation`, `kaldorHicks_iff_exists_balanced_pareto` |
| **Protocol Economics: Additive extension Pareto thresholds & realistic scenario** | `ΔU_legacy = 0`, `concurrency ≥ 2` soundness guard, Kaldor–Hicks threshold, direct Pareto & zero-legacy-touch maintainer grant, small-artifact honesty bound, 100 MB concrete witness | `NarDistributed/KaldorHicks.lean` (`NarDistributed.KaldorHicks`) | `NarUpgradeModel`, `narUpgrade_totalNetWelfare`, `softFork_zero_legacy_loss`, `narUpgrade_kaldorHicks_threshold`, `narUpgrade_admits_pareto_compensation`, `softFork_direct_pareto`, `softFork_direct_pareto_of_threshold`, `maintainerGrantTransfer`, `softFork_maintainer_grant_is_pareto`, `smallArtifact_not_kaldorHicks`, `realisticNixUpgrade_kaldorHicks`, `realisticNixUpgrade_pareto_via_grant` |
| **End-to-End Executable Distributed Simulation** | 4 hosts, 3 scrambled orders × 2 topologies, inclusion + non-inclusion + tamper rejection, out-of-order scatter-gather, 2-level nested directory offsets, `parseNar` round-trip, Kaldor–Hicks grant | `Main.lean` | `lake exe nar-sim` |

### 6.1 Executable End-to-End Empirical Verification (`lake exe nar-sim`)

Running `lake build && lake exe nar-sim` executes the verified Lean 4 cryptographic & NAR engine over a realistic multi-level Nix store fixture (`README.md`, `bin/{hello,worker}`, `default` symlink, `etc/config.toml`, `lib/{libnar.so,libnar.so.1}`, `run.sh`, `share/manifest.json`, `z-notes.txt`) and verifies all six protocol invariants end-to-end (cross-checked independently against a standalone Python `nix-archive-1` + SHA-256 + MS-SMT reference implementation):

1. **Canonical Legacy NAR:** Exact `3,104`-byte `nix-archive-1` stream (`3,008` B directory body + `96` B framing, `3104 % 8 = 0`), real SHA-256 `narHash = sha256:05a60e636726e2b791df288c2a0bbf78e9924bc425580c875786fad9bbd51602`.
2. **Sequencing-Independent 4-Host Merge:** All 3 scrambled arrival orders across both reduction topologies `((A ⊕ B) ⊕ C) ⊕ D` and `(A ⊕ D) ⊕ (B ⊕ C)` converge identically to MS-SMT root `334a9b7af66c77b15ab5a24225eb357e0655b5a6929516258a1e370c2c0e1d2b` and `sumWeight = 3,008` B.
3. **Inclusion, Non-Inclusion & Tamper Rejection:** Verified inclusion proofs for all 8 top-level entries, non-inclusion proof for absent `etc/shadow` (both top-level and inside nested `etc/` root `6b0cdf337f580a0a9d6c2b788d2d6e6bbf9253220bd19e99a2e5a80694dbd98e`, weight `224` B), and rejection of forged inclusion claims.
4. **Out-of-Order Opportunistic Scatter-Gather Assembly:** All 3 scrambled arrival orders write exclusively at `80 + proofLeftOffset`, reproducing the exact `3,104`-byte legacy NAR and identical SHA-256 `narHash`.
5. **Multi-Level Nested Directory Offset Composition:** Composing parent + child MS-SMT proofs via `NestedProofPath.step` + `nestedNarOffset` locates every 2-level nested entry (`bin/hello` @456/264 B, `bin/worker` @720/248 B, `etc/config.toml` @1336/224 B, `lib/libnar.so` @1728/208 B, `lib/libnar.so.1` @1936/232 B, `share/manifest.json` @2576/248 B) as a byte-for-byte exact slice inside `legacyNar`.
6. **Canonical Wire Round-Trip & Welfare Verification:** `parseNar (serializeNar sampleStoreTree) == some canonicalTree` passes verbatim, and the `100 MB` closure additive-extension model confirms `ΔU_legacy = 0`, `sum(tau) = 0`, `netWelfare = 286,986,432`, and post-grant Pareto vector `[0, 93249616, 99987072, 93749744, 0]`.

---

## 7. Kaldor–Hicks Welfare Analysis, Implementation & Nix Upstreaming Plan

In widely deployed package-distribution and storage protocols (Nix store formats, HTTP/CDN caches, content-addressed build systems), **technical optimality is necessary but insufficient**: an upgrade that delivers massive aggregate efficiency gains while breaking existing clients stalls indefinitely due to coordination failure and ecosystem fragmentation (**Axiom V**).

We apply formal **Kaldor–Hicks welfare economics** (verified in `NarDistributed/KaldorHicks.lean`) to design an upgrade path that is not merely Kaldor–Hicks efficient, but **directly Pareto-improving at every deployment phase**.

### 7.1 Welfare Economics Framework

Let $\mathcal{I}$ be the finite set of ecosystem stakeholder classes, and let $\Delta U_i \in \mathbb{Z}$ denote stakeholder $i$'s net utility change from adopting a protocol upgrade:

- **Kaldor–Hicks Improvement:** $\sum_{i \in \mathcal{I}} \Delta U_i > 0$. Aggregate gains strictly exceed aggregate losses; winners *could in principle* compensate losers and still remain strictly better off.
- **Pareto Improvement:** $(\forall i \in \mathcal{I},\; \Delta U_i \ge 0) \land (\exists j \in \mathcal{I},\; \Delta U_j > 0)$. *Nobody* is harmed, and at least one stakeholder strictly benefits.
- **Constructive Compensation Theorem (`kaldorHicks_to_pareto_via_compensation`):** Whenever $\sum_i \Delta U_i > 0$, there exists an explicit budget-balanced transfer/compatibility schedule $\tau : \mathcal{I} \to \mathbb{Z}$ ($\sum_i \tau_i = 0$) such that $\Delta U_i + \tau_i \ge 0$ for all $i$ and $\Delta U_j + \tau_j > 0$ for some $j$.

In protocol engineering, **additive, backwards-compatible extensions ARE the real-world compensation mechanism $\tau$**: instead of transferring cash, upgraded beneficiaries absorb the modest implementation/dual-commitment overhead ($\tau_{\text{upgraded}} < 0$, yet $\Delta U_{\text{upgraded}} + \tau_{\text{upgraded}} \gg 0$) so that unmodified legacy stakeholders experience **exact zero disruption** ($\Delta U_{\text{legacy}} + \tau_{\text{legacy}} = 0$).

### 7.2 Stakeholder Utility & Cost-Benefit Matrix

Compare a **Breaking Format Replacement** (immediately replacing `narHash` and `nix-archive-1`) against the **Additive, Backwards-Compatible `NAR-MS-SMT v1` Bridge**:

| Stakeholder Class | Primary Cost Drivers | Primary Benefit Drivers | Breaking Replacement ($\Delta U_i^{\mathrm{BR}}$) | **Additive Bridge ($\Delta U_i^{\mathrm{AB}}$)** | Compensation Mechanism ($\tau_i$) |
| :--- | :--- | :--- | :---: | :---: | :--- |
| **1. Legacy Nix Clients** (`nix`, `nix-daemon`, FOD lockfiles, air-gapped scripts) | Forced upgrade; broken `outputHash` / FODs; parser crashes on breaking `.narinfo` changes. | Unaffected until opting in; later faster mirrors & smaller downloads upon upgrade. | **Strongly Negative** ($\ll 0$) — ecosystem break | **Neutral $\to$ Positive** ($= 0$ in Ph 0–1, $> 0$ on opt-in) | Legacy `.narinfo` format, `Sig:`, `URL:`, and `NarHash` preserved 100% verbatim; unknown fields silently ignored. |
| **2. Distributed Build Farms** (Hydra, Garnix, Buildkite, remote builders) | Adding MS-SMT sidecar indexing ($\sim 2\text{–}5\%$ CPU/RAM overhead) during build output harvest. | Parallel multi-node artifact composition ($O(N/P)$ vs $\Theta(N)$), $O(k \log N)$ incremental upload to caches, eliminating single-core serialization stalls. | Positive (long-run), disrupted short-run | **Strongly Positive** ($\gg 0$) | Gains from CI wall-clock reduction & parallel output upload dwarf indexing cost by $10\times\text{–}50\times$. |
| **3. Binary Caches & CDNs** (`cache.nixos.org`, S3/Fastly, Cachix, Attic, Harmonia) | Storing small authenticated index sidecars ($\sim 1\text{–}3\%$ metadata overhead) + emitting `NarSmtSig` + serving `NarSync` RPCs. | Massive egress & storage savings via $O(k \log N)$ authenticated subtree delta sync, cross-store-path subdirectory/chunk dedup, and reduced origin bandwidth. | Negative (forced dual-archive migration) | **Strongly Positive** ($\gg 0$ at scale) | Caches opt in asynchronously; egress savings rapidly amortize index storage; Phase 0 sidecars are static CDN-cacheable blobs! |
| **4. P2P & Edge Substituters** (LAN caches, iroh/IPFS overlays, edge mirrors) | Implementing compressed proof verification & `proofLeftOffset` scatter-gather `pwrite`. | Trustless multi-source striping, pre-download NAR-bomb rejection, instant omission detection, out-of-order assembly of legacy NARs. | Blocked by lack of client adoption | **Strongly Positive** ($\gg 0$) | Unlocks trustless P2P substitution **immediately in Phase 1** without waiting for a Nix store-format RFC! |
| **5. Nix / Lix / Snix Core Maintainers** | RFC review, maintaining dual-hash codepaths, auditing tagged hash & overflow logic. | Unified formal specification (Lean 4 verified), clean interop with Snix/Tvix `castore`, retiring long-standing `narHash` scaling bottleneck for CA derivations. | Strongly Negative (ecosystem split) | **Non-Negative $\to$ Positive** ($\ge 0$) | Phased opt-in: Phases 0–1 require **zero** upstream Nix core changes (can ship as standalone substituter/proxy); Phase 3 reuses existing RFC 0062 CA machinery. |

**Net Economic Result (Machine-Checked in `NarDistributed/KaldorHicks.lean`):**
- Under a **Breaking Replacement**, $\sum_i \Delta U_i^{\mathrm{BR}} > 0$ (Kaldor–Hicks positive for hyperscale fleets), **yet $\Delta U_{\mathrm{legacy}}^{\mathrm{BR}} \ll 0$** blocks adoption.
- For **tiny artifacts** where `shadowHeaderCost`, `treeDepth`, and `maintenanceCost` dominate $3N$, our model honestly certifies that the upgrade is **not** Kaldor–Hicks efficient (`smallArtifact_not_kaldorHicks`), justifying an opt-in size threshold (e.g., emit MS-SMT sidecars only for store paths exceeding 128 KiB or multi-file directories).
- Under the **Additive `NAR-MS-SMT v1` Bridge** (`legacyBreakageCost = 0` $\implies$ `softFork_zero_legacy_loss`, with explicit `concurrency ≥ 2` non-degeneracy guard), whenever `2 * (treeDepth + shadowHeaderCost) < artifactSize` (and zero amortized maintenance), the bridge is **directly Pareto optimal** without transfers (`softFork_direct_pareto`, `softFork_direct_pareto_of_threshold`). For any realistic closure with non-zero maintainer engineering cost — e.g., our formally verified `realisticNixUpgrade` witness ($N = 100\text{ MB}$, $P = 16$ hosts, $k = 50$ mutated files, $D = 256$, shadow header $128\text{ B}$, amortized maintenance $500{,}000$) — the upgrade achieves strict Kaldor–Hicks surplus (`realisticNixUpgrade_kaldorHicks`), AND a targeted budget-balanced **maintainer grant** funded solely from build-farm surplus (`maintainerGrantTransfer`, leaving legacy clients completely untouched at $\tau_{\mathrm{legacy}} = 0$, $\Delta U_{\mathrm{legacy}} = 0$) achieves **strict Pareto optimality across all five stakeholder groups** (`softFork_maintainer_grant_is_pareto`, `realisticNixUpgrade_pareto_via_grant`)!

---

### 7.3 Four-Phase Zero-Breaking Additive Extension & Nix Upstreaming Roadmap

```mermaid
flowchart LR
    P0["Phase 0: Shadow .narinfo & Static Authenticated Sidecars (Zero Legacy Impact)"] --> P1["Phase 1: Dual-Commitment Scatter-Gather Assembly (proofLeftOffset -> Legacy NAR)"]
    P1 --> P2["Phase 2: O(k log N) Authenticated Subtree Delta Sync & Snix/Tvix castore Bridge"]
    P2 --> P3["Phase 3: Nix RFC 0062 Extension (recursive-ms-smt Native CA Mode)"]
```

#### Phase 0: Shadow `.narinfo` Metadata Extension & Companion Authenticated Index ($\Delta U_{\mathrm{legacy}} = 0$)
- **Wire Change:** Binary caches (Attic, Harmonia, Cachix, or a stateless proxy in front of `cache.nixos.org`) compute the `NAR-MS-SMT v1` index alongside standard NAR compression and append optional lines to `<storehash>.narinfo`:
  ```text
  StorePath: /nix/store/s66mzxpvicwk07gjbjfw9izjfa797vsw-hello-2.12.1
  URL: nar/0abc...nar.zst
  Compression: zstd
  FileHash: sha256:...
  FileSize: 48120
  NarHash: sha256:09ymwqf5i9q7d4dm7x4pjjcqqj0qrcp5lnznbh42gfsci5hcbqqm
  NarSize: 196608
  References: /nix/store/...-glibc-2.39
  Sig: cache.example.org-1:<legacy-ed25519-over-v1-fingerprint>
  NarSmtSpec: nar-mssmt-v1
  NarSmtRoot: <64-hex-root-digest>:196512
  NarSmtURL: smt/0abc...nar.smt
  NarSmtSig: cache.example.org-1:<ed25519-over-v2-fingerprint>
  ```
- **Legacy Compatibility Proof:** Nix's `src/libstore/nar-info.cc` explicitly ignores unknown key-value lines during `.narinfo` parsing, and `Sig:` verifies identically over `1;<StorePath>;<NarHash>;<NarSize>;<References>`. Legacy clients incur **zero failures, zero extra bytes of NAR download, and zero behavior changes**.
- **Security Binding:** `NarSmtSig` signs the v2 fingerprint `2;<StorePath>;<NarHash>;<NarSize>;<NarSmtSpec>;<NarSmtRoot>;<References>` under the same Ed25519 key, closing the unsigned-extension MITM vector identified in Section 5.

#### Phase 1: Dual-Commitment Opportunistic Scatter-Gather Assembly of Legacy NARs
- **Target Implementations:** Standalone Nix substituter proxy (`nix-nar-compose-proxy`), Lix/Snix experimental substituters, and CI cache uploaders.
- **Execution Flow:**
  1. Client fetches `.narinfo`, checks `NarSmtSig`, and validates `sumWeight + framing == NarSize` (instant NAR-bomb check).
  2. Client discovers missing entries/chunks (reusing any locally present files or chunks from existing `/nix/store` paths!).
  3. Client pulls missing `(entry/chunk, CompressedSmtProof)` tuples opportunistically and out-of-order from any combination of LAN peers, P2P swarm, or CDN shards.
  4. For each verified fragment, client computes `offset` via `proofLeftOffset` (§4.3) and executes lock-free `pwrite(fd, bytes, offset)` into a pre-allocated sparse archive (or unpacks directly to a staging directory).
  5. Client performs one sequential local SHA-256 pass over the assembled NAR to verify legacy `NarHash` before registering the store path in the local Nix daemon — guaranteeing **100% compatibility with unmodified `nix-daemon` trust semantics**!

#### Phase 2: Authenticated $O(k \log N)$ Subtree Delta Sync & Snix/Tvix `castore` Interoperability
- **Cache-to-Cache & CI-to-Cache Delta Replication:** Build farms and binary caches run the `NarSync` RPC service (§4.4). When a 2 GiB toolchain derivation changes 3 shared libraries ($k = 3$ out of $N = 10{,}000$ files), `DiffSubtree` identifies the 3 differing leaves in 2 round trips and transfers only the modified chunks + compressed proofs — cutting CI upload/download bandwidth by $> 99\%$.
- **Functorial Bridge to Snix/Tvix `castore`:**
  - `castore` models filesystem trees as content-addressed `Directory` protobuf nodes (sorted by name, pointing to BLAKE3-hashed files and child `Directory` digests).
  - Because `NAR-MS-SMT v1` uses **nested per-directory MS-SMTs** over the exact same sorted child names, there is a direct **structure-preserving projection** from a single deduplicated blob store to *three* views simultaneously:
    1. Legacy `nix-archive-1` stream (on-the-fly scatter-gather via `proofLeftOffset`);
    2. `NAR-MS-SMT v1` authenticated inclusion/non-inclusion & byte-mass proofs;
    3. Snix/Tvix `castore` gRPC `DirectoryService` + `BlobService`.
  - Binary cache operators store **one copy of every file chunk** while serving legacy Nix, `NAR-MS-SMT v1` P2P clients, and Snix/Tvix natively.

#### Phase 3: Upstream Nix RFC — Extending RFC 0062 (`ca-derivations`) with `recursive-ms-smt`
- **Motivation:** Phases 0–2 eliminate every distributed network, storage, and layout bottleneck, leaving only the single final sequential SHA-256 pass for `narHash`. For petabyte-scale ML/CI farms building content-addressed derivations (RFC 0062), retiring that last $\Theta(N)$ serial pass completes the transition to $O(\log P + D)$ end-to-end parallel commitment.
- **Concrete RFC Surface:**
  - Extend Nix's `ContentAddressMethod` (currently `flat` / `text` / `recursive`, plus `git` experimental) with a new ingestion mode: **`recursive-ms-smt-v1`** (`ca: "fixed:ms-smt-v1:sha256:<rootDigest>:<sumWeight>"`).
  - **Scope Discipline (Backwards-Compatibility Safety):**
    - Legacy `fixed:r:sha256:...` (`nix-archive-1` + flat SHA-256) remains supported **indefinitely** — zero existing `nixpkgs` FODs (`fetchurl`, `fetchFromGitHub`, `flake.lock`) ever break or change hash!
    - New CA derivations opting into `outputHashMode = "recursive-ms-smt"` (or build farms hashing CA outputs natively) commit directly to the `NAR-MS-SMT v1` `(rootHash, sumWeight)` pair, enabling multi-node builders to construct, commit, sign, and register store paths **without any single machine ever holding or linearly hashing the complete archive**.
  - **Standardization Checklist for Upstreaming to Nix / Lix / Snix:**
    1. Freeze test vectors for `NAR-MS-SMT v1` tagged hashes, 9-bit `encodeLexKey`, compressed proof wire encoding, and nested chunk offsets (seeded directly from this repository's kernel-verified Lean 4 test suite and `lake exe nar-sim`).
    2. Ship standalone Rust/Go reference implementation + `nix-nar-compose-proxy` (Phases 0–1) and measure real-world `nixpkgs` closure deduplication and P2P assembly throughput.
    3. Publish cross-ecosystem RFC jointly to Nix RFCs, Lix RFCs, and Snix/Tvix `castore` working groups proposing Phase 2 `.narinfo` standardization (`NarSmtSpec`, `NarSmtRoot`, `NarSmtSig`) followed by Phase 3 `recursive-ms-smt-v1` CA ingestion.

---

## 8. Summary of Core Contributions

1. **Exact Functional-Analytic Resolution of Q1:** Separated embarrassingly parallel subtree serialization (free-monoid homomorphism) from the two genuine sequential barriers — open-world lexicographic byte-offset calculation (non-local discrete Volterra operator with unbounded linear Fréchet perturbation mass) and legacy `narHash` computation (Merkle–Damgård left-fold with Davies–Meyer entanglement and 8-byte/64-byte phase misalignment).
2. **Axiomatic Protocol Resolution of Q2 (`NAR-MS-SMT v1`, Axioms I–V):** Derived a 9-bit prefix-free lexicographic key codec, additive Merkle-Sum byte weights, and nested per-directory + chunk MS-SMTs directly from five systems axioms, proving that `proofLeftOffset` extracts exact legacy `nix-archive-1` byte offsets directly from verified inclusion proofs for lock-free, out-of-order, opportunistic scatter-gather reconstruction.
3. **Formal Verification & Executable Proof-of-Concept:** Anchored every theorem in pure Lean 4.36.0 (`zero sorry`, `zero custom axioms`) with a kernel-verified FIPS 180-4 SHA-256 engine and executable multi-host distributed simulation (`lake exe nar-sim`).
4. **Pareto-Optimal Deployment Blueprint:** Applied Kaldor–Hicks welfare theory to turn a high-surplus infrastructure upgrade into a 4-phase additive, backwards-compatible extension compatible with legacy Nix clients, binary caches, P2P substituters, Snix/Tvix `castore`, and Nix RFC 0062.

> **Empirical Fleet Evaluation & Queueing Proofs:** For real multi-process 100%-occupancy LLM builder fleet benchmarks (`openssh`, `libHEIV`, etc.), hardware-calibrated global scale sweeps (`8 KB` $\to$ `50 GB`, `4` $\to$ `128` hosts), exact break-even crossover measurements, publication SVG plots (`bench/charts/*.svg`), and the companion Lean 4 queueing & Head-of-Line formalization, see [`BENCHMARKS.md`](BENCHMARKS.md) and [`NarDistributed/FleetQueueing.lean`](NarDistributed/FleetQueueing.lean).
