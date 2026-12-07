-- SPDX-License-Identifier: MIT
import NarDistributed

/-!
# `nar-sim`: Distributed MS-SMT Nix Archive (`nix-archive-1`) Prototype Simulator

Executable end-to-end verification harness demonstrating:
1. Canonical sequential `nix-archive-1` serialization and real FIPS 180-4 SHA-256 `narHash`.
2. Domain-separated `NAR-MS-SMT v1` (`ms-smt-lex-v1`) instantiation using real SHA-256
   committing to `(leftHash || rightHash || u64be(sumWeight))`.
3. Sequencing-independent distributed MS-SMT construction across 4 isolated hosts,
   3 scrambled arrival orders, and 2 distinct merge reduction topologies:
   `((A ⊕ B) ⊕ C) ⊕ D` vs `(A ⊕ D) ⊕ (B ⊕ C)`.
4. Inclusion proof verification for every present entry, non-inclusion proof verification
   for absent paths (`"etc/shadow"` at top-level and `"shadow"` inside nested `"etc"`),
   plus tamper-rejection checks.
5. Out-of-order opportunistic scatter-gather reconstruction into a pre-allocated buffer using
   ONLY `proofLeftOffset` extracted from each entry's verified MS-SMT proof, reproducing
   the 100% byte-for-byte identical legacy `nix-archive-1` NAR and identical SHA-256 `narHash`.
6. Kaldor–Hicks welfare economics & backwards-compatible bridge compensation verification
   for a realistic 100 MB Nix closure upgrade.
-/

open NarDistributed
open NarDistributed.MsSmt
open NarDistributed.LexOrderBridge
open NarDistributed.Sha256
open NarDistributed.KaldorHicks

namespace NarSim

/-- Fixed maximum filename length (bytes) for the 9-bit prefix-free MS-SMT key codec.
    `maxBytes = 16` yields a 144-bit (`9 * 16`) sparse Merkle tree depth. -/
def maxKeyBytes : Nat := 16

/-- Construct a domain-separated real FIPS 180-4 SHA-256 `HashSpec` (`ms-smt-lex-v1`)
    with an `O(1)` precomputed empty-subtree hash table up to `9 * maxKeyBytes`. -/
def mkSha256HashSpec : HashSpec NarEntry (List UInt8) :=
  let emptyLeaf := sha256 (asciiBytes "nar-ms-smt-v1:empty")
  let leafHash := fun (e : NarEntry) (w : Nat) =>
    sha256 (asciiBytes "nar-ms-smt-v1:leaf" ++ serializeEntry e ++ u64be w)
  let branchHash := fun (l r : List UInt8) (w : Nat) =>
    sha256 (asciiBytes "nar-ms-smt-v1:branch" ++ l ++ r ++ u64be w)
  HashSpec.fromEmptyLeafCached (9 * maxKeyBytes) emptyLeaf leafHash branchHash

/-- Helper to construct a named `NarEntry` from an ASCII path component string. -/
def mkEntry (name : String) (obj : NarObj) : NarEntry :=
  (asciiBytes name, obj)

/-- Helper to convert a `List UInt8` ASCII filename back to a display `String`. -/
def bytesToAscii (bs : List UInt8) : String :=
  String.ofList (bs.map (fun b => Char.ofNat b.toNat))

/-- Nested `bin/` directory containing two executable scripts. -/
def binDirEntries : List NarEntry :=
  [ mkEntry "hello" (.regular true (asciiBytes "#!/bin/sh\necho \"hello from distributed nix\"\n"))
  , mkEntry "worker" (.regular true (asciiBytes "#!/bin/sh\nexec \"$0\" --parallel\n"))
  ]

/-- Nested `etc/` directory containing a configuration file (and intentionally NO `shadow`). -/
def etcDirEntries : List NarEntry :=
  [ mkEntry "config.toml" (.regular false (asciiBytes "mode = \"ms-smt\"\nparallel = true\n"))
  ]

/-- Nested `lib/` directory containing a binary payload and a relative symlink. -/
def libDirEntries : List NarEntry :=
  [ mkEntry "libnar.so" (.symlink (asciiBytes "libnar.so.1"))
  , mkEntry "libnar.so.1" (.regular false (asciiBytes "ELF-MOCK-SHARED-OBJECT-BYTES-0123456789"))
  ]

/-- Nested `share/` directory containing metadata. -/
def shareDirEntries : List NarEntry :=
  [ mkEntry "manifest.json" (.regular false (asciiBytes "{\"format\":\"nix-archive-1\",\"smt\":\"ms-smt-lex-v1\"}\n"))
  ]

/-- Eight realistic top-level Nix store path entries (intentionally given unsorted). -/
def eReadme  : NarEntry := mkEntry "README.md" (.regular false (asciiBytes "# Distributed NAR Prototype\nVerified in Lean 4.\n"))
def eBin     : NarEntry := mkEntry "bin" (.directory binDirEntries)
def eDefault : NarEntry := mkEntry "default" (.symlink (asciiBytes "bin/hello"))
def eEtc     : NarEntry := mkEntry "etc" (.directory etcDirEntries)
def eLib     : NarEntry := mkEntry "lib" (.directory libDirEntries)
def eRunSh   : NarEntry := mkEntry "run.sh" (.regular true (asciiBytes "#!/bin/sh\n./bin/hello\n"))
def eShare   : NarEntry := mkEntry "share" (.directory shareDirEntries)
def eNotes   : NarEntry := mkEntry "z-notes.txt" (.regular false (asciiBytes "End-of-directory sentinel entry.\n"))

/-- Unsorted top-level entry list representing a realistic Nix store directory tree. -/
def sampleEntries : List NarEntry :=
  [eShare, eReadme, eRunSh, eBin, eNotes, eDefault, eLib, eEtc]

/-- Complete store path directory object. -/
def sampleStoreTree : NarObj :=
  .directory sampleEntries

/-- Three distinct scrambled arrival orders across the 8 entries. -/
def arrivalOrder1 : List NarEntry :=
  [eRunSh, eBin, eNotes, eReadme, eEtc, eShare, eDefault, eLib]

def arrivalOrder2 : List NarEntry :=
  [eNotes, eShare, eRunSh, eLib, eEtc, eDefault, eBin, eReadme]

def arrivalOrder3 : List NarEntry :=
  [eDefault, eLib, eReadme, eShare, eNotes, eEtc, eBin, eRunSh]

/-- Partition a list of 8 entries across 4 disparate distributed hosts (2 entries each). -/
def partition4 (xs : List NarEntry) :
    List NarEntry × List NarEntry × List NarEntry × List NarEntry :=
  match xs with
  | [a0, a1, b0, b1, c0, c1, d0, d1] => ([a0, a1], [b0, b1], [c0, c1], [d0, d1])
  | _ => (xs, [], [], [])

/-- Build 4 independent host MS-SMTs and merge via both topologies:
    - linear:   `((A ⊕ B) ⊕ C) ⊕ D`
    - balanced: `(A ⊕ D) ⊕ (B ⊕ C)` -/
def simulateDistributedMerge (arrivals : List NarEntry) :
    Smt NarEntry (9 * maxKeyBytes) × Smt NarEntry (9 * maxKeyBytes) :=
  let (hA, hB, hC, hD) := partition4 arrivals
  let tA := buildNarDirSmt maxKeyBytes hA
  let tB := buildNarDirSmt maxKeyBytes hB
  let tC := buildNarDirSmt maxKeyBytes hC
  let tD := buildNarDirSmt maxKeyBytes hD
  let linearTopo   := merge (merge (merge tA tB) tC) tD
  let balancedTopo := merge (merge tA tD) (merge tB tC)
  (linearTopo, balancedTopo)

/-- Print a formatted pass/fail check line and return whether it passed. -/
def reportCheck (label : String) (ok : Bool) (detail : String) : IO Bool := do
  if ok then
    IO.println s!"  [PASS] {label}: {detail}"
  else
    IO.eprintln s!"  [FAIL] {label}: {detail}"
  return ok

/-- Verify all inclusion proofs for an arrival order, then run receiver-side
    opportunistic scatter-gather reconstruction using ONLY `(entry, verifiedProof)` packets. -/
def verifyAndReconstructOrder
    (H : HashSpec NarEntry (List UInt8))
    (orderName : String)
    (tree : Smt NarEntry (9 * maxKeyBytes))
    (expectedRoot : List UInt8)
    (expectedWeight : Nat)
    (arrivals : List NarEntry)
    (legacyNar : List UInt8)
    (legacyNarHash : String) : IO Bool := do
  let mut allProofsOk := true
  let mut packets : List (NarEntry × SmtProof (List UInt8) (9 * maxKeyBytes)) := []
  for e in arrivals do
    let k := encodeLexKey maxKeyBytes e.1
    let w := (serializeEntry e).length
    let proof := extractProof H tree k
    let (vRoot, vWeight) := verifyProof H (H.leafHash e w) w k proof
    if vRoot != expectedRoot || vWeight != expectedWeight then
      allProofsOk := false
      IO.eprintln s!"  [FAIL] {orderName}: inclusion proof mismatch for '{bytesToAscii e.1}'"
    packets := packets ++ [(e, proof)]

  let dirBody := scatterGatherVerified maxKeyBytes expectedWeight packets
  let reconstructedNar := narMagicBytes ++ dirOpenBytes ++ dirBody ++ dirCloseBytes
  let reconstructedHash := sha256Hex reconstructedNar
  let bytesExact := reconstructedNar == legacyNar
  let hashExact := reconstructedHash == legacyNarHash

  let ok1 ← reportCheck s!"{orderName} inclusion proofs ({arrivals.length} entries)"
    allProofsOk s!"all verified against root {toHex expectedRoot}"
  let ok2 ← reportCheck s!"{orderName} scatter-gather byte-for-byte NAR equality"
    bytesExact s!"{reconstructedNar.length} bytes == {legacyNar.length} bytes"
  let ok3 ← reportCheck s!"{orderName} scatter-gather SHA-256 narHash equality"
    hashExact s!"sha256:{reconstructedHash}"
  return ok1 && ok2 && ok3

/-- Verify a 2-level nested directory entry (`parentDir/childName`) purely by composing
    verified parent and child MS-SMT proofs via `NestedProofPath.step` + `nestedNarOffset`,
    and checking that the extracted slice in `legacyNar` matches `serializeEntry childEntry`
    byte-for-byte. -/
def verifyNestedEntryOffset
    (H : HashSpec NarEntry (List UInt8))
    (parentTree : Smt NarEntry (9 * maxKeyBytes))
    (parentRoot : List UInt8)
    (parentWeight : Nat)
    (parentEntry : NarEntry)
    (childEntries : List NarEntry)
    (childEntry : NarEntry)
    (legacyNar : List UInt8) : IO Bool := do
  let parentKey := encodeLexKey maxKeyBytes parentEntry.1
  let parentEntryLen := (serializeEntry parentEntry).length
  let parentProof := extractProof H parentTree parentKey
  let (pvRoot, pvWeight) :=
    verifyProof H (H.leafHash parentEntry parentEntryLen) parentEntryLen parentKey parentProof

  let childTree := buildNarDirSmt maxKeyBytes childEntries
  let (childRoot, childWeight) := rootHashWeight H childTree
  let childKey := encodeLexKey maxKeyBytes childEntry.1
  let childBytes := serializeEntry childEntry
  let childProof := extractProof H childTree childKey
  let (cvRoot, cvWeight) :=
    verifyProof H (H.leafHash childEntry childBytes.length) childBytes.length childKey childProof

  let path : NestedProofPath (List UInt8) :=
    .step maxKeyBytes parentEntry.1 parentProof (.leaf maxKeyBytes childEntry.1 childProof)
  let narOff := nestedNarOffset path
  let slice := (legacyNar.drop narOff).take childBytes.length
  let ok :=
    pvRoot == parentRoot && pvWeight == parentWeight &&
    cvRoot == childRoot && cvWeight == childWeight &&
    slice == childBytes
  let label := s!"Nested slice '{bytesToAscii parentEntry.1}/{bytesToAscii childEntry.1}'"
  reportCheck label ok
    s!"nestedNarOffset={narOff}, sliceLen={slice.length}B (entryHeaderLen={entryHeaderLen parentEntry.1}B)"

end NarSim

open NarSim

def main : IO UInt32 := do
  IO.println "========================================================================"
  IO.println "  nar-sim: Distributed MS-SMT Nix Archive (nix-archive-1) Verification"
  IO.println "========================================================================"
  IO.println ""

  let mut allOk := true

  -- 1. Canonical sequential legacy NAR generation
  let legacyNar := serializeNar sampleStoreTree
  let legacyNarHash := sha256Hex legacyNar
  let expectedDirWeight := legacyNar.length -
    (narMagicBytes.length + dirOpenBytes.length + dirCloseBytes.length)

  IO.println "[1] Canonical Sequential Legacy NAR (nix-archive-1)"
  IO.println s!"  Top-level entries : {sampleEntries.length} (regular, executable, symlink, nested dirs)"
  IO.println s!"  Legacy NAR size   : {legacyNar.length} bytes (mod 8 = {legacyNar.length % 8})"
  IO.println s!"  Dir body weight   : {expectedDirWeight} bytes (framing = 96 bytes)"
  IO.println s!"  Legacy narHash    : sha256:{legacyNarHash}"
  IO.println ""

  let okAlign ← reportCheck "8-byte NAR alignment" (legacyNar.length % 8 == 0)
    s!"{legacyNar.length} % 8 = {legacyNar.length % 8}"
  allOk := allOk && okAlign

  -- 2. Instantiate real FIPS 180-4 SHA-256 ms-smt-lex-v1 HashSpec
  let H := mkSha256HashSpec
  let refTree := buildNarDirSmt maxKeyBytes sampleEntries
  let (refRoot, refWeight) := rootHashWeight H refTree

  IO.println ""
  IO.println "[2] Distributed 4-Host MS-SMT Build & Reduction-Topology Equivalence"
  IO.println s!"  Key codec depth   : {9 * maxKeyBytes} bits (9-bit prefix-free, maxBytes = {maxKeyBytes})"
  IO.println s!"  Reference rootHash: {toHex refRoot}"
  IO.println s!"  Reference weight  : {refWeight} bytes"

  let okWeight ← reportCheck "MS-SMT sumWeight == legacy dir body length"
    (refWeight == expectedDirWeight) s!"{refWeight} == {expectedDirWeight}"
  allOk := allOk && okWeight

  let orders : List (String × List NarEntry) :=
    [ ("Order 1 (interleaved)", arrivalOrder1)
    , ("Order 2 (reverse-lex)", arrivalOrder2)
    , ("Order 3 (shuffled)   ", arrivalOrder3) ]

  for (name, ord) in orders do
    let (tLin, tBal) := simulateDistributedMerge ord
    let (rLin, wLin) := rootHashWeight H tLin
    let (rBal, wBal) := rootHashWeight H tBal
    let okLin ← reportCheck s!"{name} | ((A ⊕ B) ⊕ C) ⊕ D"
      (rLin == refRoot && wLin == refWeight)
      s!"root={toHex rLin}, weight={wLin}"
    let okBal ← reportCheck s!"{name} | (A ⊕ D) ⊕ (B ⊕ C)"
      (rBal == refRoot && wBal == refWeight)
      s!"root={toHex rBal}, weight={wBal}"
    allOk := allOk && okLin && okBal

  -- 3. Per-entry verified offsets & non-inclusion proofs + tamper rejection
  IO.println ""
  IO.println "[3] Inclusion Proofs, Non-Inclusion Proofs, & Proof-Derived Byte Offsets"
  let headerBytes := narMagicBytes.length + dirOpenBytes.length
  let sortedEntries := sortEntries sampleEntries
  for e in sortedEntries do
    let k := encodeLexKey maxKeyBytes e.1
    let w := (serializeEntry e).length
    let proof := extractProof H refTree k
    let (vRoot, vWeight) := verifyProof H (H.leafHash e w) w k proof
    let dirOff := proofLeftOffset k proof
    let fullOff := headerBytes + dirOff
    let okInc ← reportCheck s!"Inclusion '{bytesToAscii e.1}'"
      (vRoot == refRoot && vWeight == refWeight)
      s!"dirOffset={dirOff}, narOffset={fullOff}, entryLen={w}B"
    allOk := allOk && okInc

  -- Non-inclusion proof for absent path "etc/shadow" in top-level MS-SMT
  let absentPath := asciiBytes "etc/shadow"
  let absentKey := encodeLexKey maxKeyBytes absentPath
  let absentProof := extractProof H refTree absentKey
  let (niRoot, niWeight) := verifyProof H (H.emptyHash 0) 0 absentKey absentProof
  let okNI1 ← reportCheck "Non-inclusion 'etc/shadow' (top-level MS-SMT)"
    (niRoot == refRoot && niWeight == refWeight)
    s!"verified empty leaf against root={toHex niRoot}, weight={niWeight}"
  allOk := allOk && okNI1

  -- Nested "etc" directory MS-SMT: inclusion of "config.toml" & non-inclusion of "shadow"
  let etcTree := buildNarDirSmt maxKeyBytes etcDirEntries
  let (etcRoot, etcWeight) := rootHashWeight H etcTree
  let cfgEntry := mkEntry "config.toml" (.regular false (asciiBytes "mode = \"ms-smt\"\nparallel = true\n"))
  let cfgKey := encodeLexKey maxKeyBytes cfgEntry.1
  let cfgLen := (serializeEntry cfgEntry).length
  let cfgProof := extractProof H etcTree cfgKey
  let (cfgVRoot, cfgVWeight) := verifyProof H (H.leafHash cfgEntry cfgLen) cfgLen cfgKey cfgProof
  let okNestedInc ← reportCheck "Nested etc/ inclusion 'config.toml'"
    (cfgVRoot == etcRoot && cfgVWeight == etcWeight)
    s!"root={toHex cfgVRoot}, weight={cfgVWeight}"
  allOk := allOk && okNestedInc

  let shadowKey := encodeLexKey maxKeyBytes (asciiBytes "shadow")
  let shadowProof := extractProof H etcTree shadowKey
  let (shVRoot, shVWeight) := verifyProof H (H.emptyHash 0) 0 shadowKey shadowProof
  let okNestedNI ← reportCheck "Nested etc/ non-inclusion 'shadow'"
    (shVRoot == etcRoot && shVWeight == etcWeight)
    s!"verified empty leaf against etcRoot={toHex shVRoot}, weight={shVWeight}"
  allOk := allOk && okNestedNI

  -- Negative tamper test: forged inclusion claim for absent "etc/shadow" MUST fail
  let forgedEntry := mkEntry "etc/shadow" (.regular false (asciiBytes "root:x:0:0"))
  let forgedLen := (serializeEntry forgedEntry).length
  let (forgedRoot, _) := verifyProof H (H.leafHash forgedEntry forgedLen) forgedLen absentKey absentProof
  let okTamper ← reportCheck "Tamper rejection (forged 'etc/shadow' inclusion)"
    (forgedRoot != refRoot)
    s!"forgedRoot != refRoot ({toHex forgedRoot})"
  allOk := allOk && okTamper

  -- 4. Out-of-order opportunistic scatter-gather reconstruction across all 3 arrival orders
  IO.println ""
  IO.println "[4] Out-of-Order Opportunistic Scatter-Gather NAR Reconstruction"
  for (name, ord) in orders do
    let (_, tBal) := simulateDistributedMerge ord
    let okOrd ← verifyAndReconstructOrder H name tBal refRoot refWeight ord legacyNar legacyNarHash
    allOk := allOk && okOrd

  -- 5. Multi-level nested directory proof-derived offset extraction
  IO.println ""
  IO.println "[5] Multi-Level Nested Directory Offset Composition (NestedProofPath)"
  let nestedTargets : List (NarEntry × List NarEntry × NarEntry) :=
    [ (eBin,   binDirEntries,   mkEntry "hello" (.regular true (asciiBytes "#!/bin/sh\necho \"hello from distributed nix\"\n")))
    , (eBin,   binDirEntries,   mkEntry "worker" (.regular true (asciiBytes "#!/bin/sh\nexec \"$0\" --parallel\n")))
    , (eEtc,   etcDirEntries,   cfgEntry)
    , (eLib,   libDirEntries,   mkEntry "libnar.so" (.symlink (asciiBytes "libnar.so.1")))
    , (eLib,   libDirEntries,   mkEntry "libnar.so.1" (.regular false (asciiBytes "ELF-MOCK-SHARED-OBJECT-BYTES-0123456789")))
    , (eShare, shareDirEntries, mkEntry "manifest.json" (.regular false (asciiBytes "{\"format\":\"nix-archive-1\",\"smt\":\"ms-smt-lex-v1\"}\n")))
    ]
  for (parentEntry, childEntries, childEntry) in nestedTargets do
    let okNested ← verifyNestedEntryOffset H refTree refRoot refWeight
      parentEntry childEntries childEntry legacyNar
    allOk := allOk && okNested

  -- 6. Verified streaming decoder round-trip (`parseNar (serializeNar o) = some canonical`)
  IO.println ""
  IO.println "[6] Canonical nix-archive-1 Decoder Round-Trip & Kaldor-Hicks Economics"
  let canonicalTree : NarObj := .directory (sortEntries sampleEntries)
  let okRoundTrip ← reportCheck "parseNar (serializeNar sampleStoreTree) == some canonicalTree"
    (parseNar legacyNar == some canonicalTree)
    s!"decoded {legacyNar.length}-byte NAR identically to canonical AST"
  allOk := allOk && okRoundTrip

  let m := realisticNixUpgrade
  let u := welfareVector m
  let tau := maintainerGrantTransfer m
  let uPost := applyTransfer u tau
  let netPre := totalNetWelfare u
  let netPost := totalNetWelfare uPost
  let tauSum := totalNetWelfare tau
  let okEcon ← reportCheck "Kaldor-Hicks + zero-legacy-touch Pareto grant"
    (deltaLegacy m == 0 && tauSum == 0 && netPre > 0 && netPost == netPre && uPost.all (· ≥ 0))
    s!"ΔU_legacy={deltaLegacy m}, sum(tau)={tauSum}, netWelfare={netPre}, post={uPost}"
  allOk := allOk && okEcon

  IO.println ""
  if allOk then
    IO.println "========================================================================"
    IO.println "  ALL VERIFICATION CHECKS PASSED (exit 0)"
    IO.println "========================================================================"
    return 0
  else
    IO.eprintln "========================================================================"
    IO.eprintln "  ONE OR MORE VERIFICATION CHECKS FAILED (exit 1)"
    IO.eprintln "========================================================================"
    return 1
