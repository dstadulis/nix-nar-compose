-- SPDX-License-Identifier: MIT
import NarDistributed.NarSpec
import NarDistributed.FunctionalAnalysis
import NarDistributed.MsSmt

/-!
# Order-Preserving Key Bridge Between `nix-archive-1` and MS-SMT

Proves the exact byte-for-byte isomorphism between the legacy lexicographically sorted
`nix-archive-1` directory stream and a sequencing-independent Merkle-Sum Sparse Merkle Tree
indexed by a 9-bit prefix-free order-preserving key codec.

Key results:
* 9-bit prefix-free key codec `encodeLexKey (maxBytes : Nat) (name : List UInt8) : BitKey (9 * maxBytes)`:
  each byte encodes as `true :: bits8MSB b`, padded with trailing `false`s.
* Order isomorphism & injectivity:
  - `encodeLexKey_lt_eq`, `encodeLexKey_strict_mono`, `encodeLexKey_injective`.
* MS-SMT ↔ Legacy NAR directory equivalence:
  - `toSortedList_buildNarDirSmt_eq`
  - `mssmt_total_weight_eq_nar_dir_len`
  - `mssmt_inorder_eq_nar_dir_bytes`
  - `mssmt_proof_offset_eq_nar_entry_offset`
  - `mssmt_proof_offset_eq_full_nar_offset`
* Permutation-invariant opportunistic scatter-gather reconstruction:
  - `scatterGather_reconstructs_exact_nar`
  - `scatterGatherNar_eq_serializeNar`
  - `scatterGatherVerified_reconstructs_exact_nar` (end-to-end cryptographic reconstruction
    from untrusted `(entry, proof)` packets verified only against `rootHash`).
-/

namespace NarDistributed.LexOrderBridge

open NarDistributed
open NarDistributed.MsSmt

/-! ## 1. 9-Bit Prefix-Free Order-Preserving Byte-String Codec -/

/-- Prepend the 8 bits of `b : UInt8` in MSB-first order onto a `BitKey d`. -/
def consByteMSB {d : Nat} (b : UInt8) (rest : BitKey d) : BitKey (d + 8) :=
  .cons (b.toNat / 128 % 2 == 1) <|
  .cons (b.toNat / 64 % 2 == 1) <|
  .cons (b.toNat / 32 % 2 == 1) <|
  .cons (b.toNat / 16 % 2 == 1) <|
  .cons (b.toNat / 8 % 2 == 1) <|
  .cons (b.toNat / 4 % 2 == 1) <|
  .cons (b.toNat / 2 % 2 == 1) <|
  .cons (b.toNat % 2 == 1) rest

/-- All-`false` key of length `9 * n` (used for end-of-string padding). -/
def zeroKey : (n : Nat) → BitKey (9 * n)
  | 0 => .nil
  | n + 1 =>
      .cons false <| .cons false <| .cons false <|
      .cons false <| .cons false <| .cons false <|
      .cons false <| .cons false <| .cons false <|
      zeroKey n

/--
9-bit prefix-free order-preserving encoding of a byte string `name` up to `maxBytes` bytes:
each present byte encodes as `true :: bits8MSB b`, and end-of-string is padded with `false` bits.
-/
def encodeLexKey : (maxBytes : Nat) → List UInt8 → BitKey (9 * maxBytes)
  | 0, _ => .nil
  | n + 1, [] => zeroKey (n + 1)
  | n + 1, b :: bs => .cons true (consByteMSB b (encodeLexKey n bs))

private theorem lt_of_div_lt {a b m : Nat} (hm : 0 < m) (h : a / m < b / m) : a < b := by
  have hle : a / m + 1 ≤ b / m := h
  have hmul : m * (a / m + 1) ≤ m * (b / m) := Nat.mul_le_mul_left m hle
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  have hma := Nat.mod_lt a hm
  have hmul_add : m * (a / m + 1) = m * (a / m) + m := Nat.mul_succ m (a / m)
  omega

private theorem bitKeyLt_msb_step {d : Nat} (a b m : Nat) (r1 r2 : BitKey d) (res : Bool)
    (hm : 0 < m)
    (hhi : a / (2 * m) = b / (2 * m))
    (hcont : a / m = b / m → bitKeyLt r1 r2 =
      if a < b then true else if b < a then false else res) :
    bitKeyLt (.cons (a / m % 2 == 1) r1) (.cons (b / m % 2 == 1) r2) =
      if a < b then true else if b < a then false else res := by
  have hdivA : a / (2 * m) = (a / m) / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
  have hdivB : b / (2 * m) = (b / m) / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
  have hq : (a / m) / 2 = (b / m) / 2 := by omega
  cases ha : (a / m % 2 == 1) <;> cases hb : (b / m % 2 == 1)
  · simp only [bitKeyLt]
    have ha0 : a / m % 2 ≠ 1 := by simpa using ha
    have hb0 : b / m % 2 ≠ 1 := by simpa using hb
    have hab : a / m = b / m := by omega
    exact hcont hab
  · simp only [bitKeyLt]
    have ha0 : a / m % 2 ≠ 1 := by simpa using ha
    have hb1 : b / m % 2 = 1 := by simpa using hb
    have hlt : a < b := lt_of_div_lt hm (by omega)
    simp [hlt]
  · simp only [bitKeyLt]
    have ha1 : a / m % 2 = 1 := by simpa using ha
    have hb0 : b / m % 2 ≠ 1 := by simpa using hb
    have hgt : b < a := lt_of_div_lt hm (by omega)
    have hnot : ¬ a < b := by omega
    simp [hnot, hgt]
  · simp only [bitKeyLt]
    have ha1 : a / m % 2 = 1 := by simpa using ha
    have hb1 : b / m % 2 = 1 := by simpa using hb
    have hab : a / m = b / m := by omega
    exact hcont hab

/-- MSB-first 8-bit encoding strictly preserves unsigned byte comparison. -/
theorem bitKeyLt_consByteMSB {d : Nat} (a b : UInt8) (r1 r2 : BitKey d) :
    bitKeyLt (consByteMSB a r1) (consByteMSB b r2) =
      if a.toNat < b.toNat then true
      else if b.toNat < a.toNat then false
      else bitKeyLt r1 r2 := by
  unfold consByteMSB
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have h256 : a.toNat / (2 * 128) = b.toNat / (2 * 128) := by omega
  refine bitKeyLt_msb_step a.toNat b.toNat 128 _ _ (bitKeyLt r1 r2) (by omega) h256 ?_
  intro h128
  refine bitKeyLt_msb_step a.toNat b.toNat 64 _ _ (bitKeyLt r1 r2) (by omega) h128 ?_
  intro h64
  refine bitKeyLt_msb_step a.toNat b.toNat 32 _ _ (bitKeyLt r1 r2) (by omega) h64 ?_
  intro h32
  refine bitKeyLt_msb_step a.toNat b.toNat 16 _ _ (bitKeyLt r1 r2) (by omega) h32 ?_
  intro h16
  refine bitKeyLt_msb_step a.toNat b.toNat 8 _ _ (bitKeyLt r1 r2) (by omega) h16 ?_
  intro h8
  refine bitKeyLt_msb_step a.toNat b.toNat 4 _ _ (bitKeyLt r1 r2) (by omega) h8 ?_
  intro h4
  refine bitKeyLt_msb_step a.toNat b.toNat 2 _ _ (bitKeyLt r1 r2) (by omega) h4 ?_
  intro h2
  have h1 := bitKeyLt_msb_step a.toNat b.toNat 1 r1 r2 (bitKeyLt r1 r2) (by omega) h2 (fun heq => by
    have heq' : a.toNat = b.toNat := by omega
    simp [heq'])
  simpa using h1

/-- Exact boolean order preservation of `encodeLexKey` for bounded-length byte strings. -/
theorem encodeLexKey_lt_eq : ∀ (maxBytes : Nat) (s t : List UInt8),
    s.length ≤ maxBytes → t.length ≤ maxBytes →
    bitKeyLt (encodeLexKey maxBytes s) (encodeLexKey maxBytes t) = byteListLt s t
  | 0, [], [], _, _ => rfl
  | 0, _ :: _, _, hs, _ => by simp at hs
  | 0, _, _ :: _, _, ht => by simp at ht
  | n + 1, [], [], _, _ => bitKeyLt_irrefl (zeroKey (n + 1))
  | n + 1, [], _ :: _, _, _ => rfl
  | n + 1, _ :: _, [], _, _ => rfl
  | n + 1, a :: as, b :: bs, hs, ht => by
      simp only [List.length_cons] at hs ht
      simp only [encodeLexKey, bitKeyLt, byteListLt]
      rw [bitKeyLt_consByteMSB]
      rw [encodeLexKey_lt_eq n as bs (by omega) (by omega)]

/--
Order-isomorphism theorem: for byte strings of length `≤ maxBytes`,
unsigned-byte lexicographic order (`byteListLt`) coincides identically with
MSB-first bit-key order (`bitKeyLt`) under `encodeLexKey`.
-/
theorem encodeLexKey_strict_mono (maxBytes : Nat) {s t : List UInt8}
    (hs : s.length ≤ maxBytes) (ht : t.length ≤ maxBytes) :
    byteListLt s t = true ↔ bitKeyLt (encodeLexKey maxBytes s) (encodeLexKey maxBytes t) = true := by
  rw [encodeLexKey_lt_eq maxBytes s t hs ht]

/-- Injectivity of `encodeLexKey` on byte strings of length `≤ maxBytes`. -/
theorem encodeLexKey_injective (maxBytes : Nat) {s t : List UInt8}
    (hs : s.length ≤ maxBytes) (ht : t.length ≤ maxBytes)
    (heq : encodeLexKey maxBytes s = encodeLexKey maxBytes t) : s = t := by
  rcases byteListLt_trichotomy s t with hlt | hsame | hgt
  · have hbit := (encodeLexKey_strict_mono maxBytes hs ht).mp hlt
    rw [heq, bitKeyLt_irrefl] at hbit
    contradiction
  · exact hsame
  · have hbit := (encodeLexKey_strict_mono maxBytes ht hs).mp hgt
    rw [heq, bitKeyLt_irrefl] at hbit
    contradiction

/-! ## 2. MS-SMT Representation of `nix-archive-1` Directories -/

/-- Package a `NarEntry` as an MS-SMT leaf item `(lexKey, entry, serializedByteLength)`. -/
def narEntryToSmtItem (maxBytes : Nat) (e : NarEntry) :
    BitKey (9 * maxBytes) × NarEntry × Nat :=
  (encodeLexKey maxBytes e.1, e, (serializeEntry e).length)

/-- Build the canonical MS-SMT of a directory's entries in arbitrary arrival order. -/
def buildNarDirSmt (maxBytes : Nat) (entries : List NarEntry) :
    Smt NarEntry (9 * maxBytes) :=
  buildSmt (entries.map (narEntryToSmtItem maxBytes))

private theorem nodup_map_on {α β : Type} (f : α → β) :
    ∀ {xs : List α}, xs.Nodup → (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) → (xs.map f).Nodup
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hnd, hinj => by
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, nodup_map_on f hnd.2 (fun a ha b hb =>
        hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
      have heq := hinj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) hfy
      subst heq
      exact hnd.1 hy

/-- Distinct bounded directory names induce distinct MS-SMT bit keys. -/
theorem narEntries_distinctKeys (maxBytes : Nat) (entries : List NarEntry)
    (hnodup : (entries.map Prod.fst).Nodup)
    (hbound : ∀ e ∈ entries, e.1.length ≤ maxBytes) :
    DistinctKeys (entries.map (narEntryToSmtItem maxBytes)) := by
  unfold DistinctKeys
  have hmap : (entries.map (narEntryToSmtItem maxBytes)).map Prod.fst =
      (entries.map Prod.fst).map (encodeLexKey maxBytes) := by
    simp [List.map_map, narEntryToSmtItem, Function.comp]
  rw [hmap]
  apply nodup_map_on (encodeLexKey maxBytes) hnodup
  intro a ha b hb heq
  rcases List.mem_map.mp ha with ⟨ea, hea, rfl⟩
  rcases List.mem_map.mp hb with ⟨eb, heb, rfl⟩
  exact encodeLexKey_injective maxBytes (hbound ea hea) (hbound eb heb) heq

/-- Sequencing independence for NAR directory MS-SMTs across entry permutations. -/
theorem buildNarDirSmt_perm_invariant (maxBytes : Nat) {xs ys : List NarEntry}
    (hperm : xs.Perm ys)
    (hnodup : (xs.map Prod.fst).Nodup)
    (hbound : ∀ e ∈ xs, e.1.length ≤ maxBytes) :
    buildNarDirSmt maxBytes xs = buildNarDirSmt maxBytes ys :=
  buildSmt_perm_invariant (hperm.map (narEntryToSmtItem maxBytes))
    (narEntries_distinctKeys maxBytes xs hnodup hbound)

private theorem pairwise_map_of_mem {α β : Type} (R : α → α → Prop) (S : β → β → Prop)
    (f : α → β) :
    ∀ {xs : List α},
      xs.Pairwise R →
      (∀ a ∈ xs, ∀ b ∈ xs, R a b → S (f a) (f b)) →
      (xs.map f).Pairwise S
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hpw, himp => by
      rw [List.pairwise_cons] at hpw
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, pairwise_map_of_mem R S f hpw.2 (fun a ha b hb =>
        himp a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
      intro y hy
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      exact himp x (List.mem_cons_self ..) z (List.mem_cons_of_mem _ hz) (hpw.1 z hz)

/--
Core structural bridge: the bit-order traversal `toSortedList` of `buildNarDirSmt maxBytes entries`
is literally equal to mapping `narEntryToSmtItem maxBytes` over `sortEntries entries`.
-/
theorem toSortedList_buildNarDirSmt_eq (maxBytes : Nat) (entries : List NarEntry)
    (hnodup : (entries.map Prod.fst).Nodup)
    (hbound : ∀ e ∈ entries, e.1.length ≤ maxBytes) :
    toSortedList (buildNarDirSmt maxBytes entries) =
      (sortEntries entries).map (narEntryToSmtItem maxBytes) := by
  have hdist := narEntries_distinctKeys maxBytes entries hnodup hbound
  have hpermItems :
      (toSortedList (buildNarDirSmt maxBytes entries)).Perm
        (entries.map (narEntryToSmtItem maxBytes)) :=
    toSortedList_buildSmt_perm hdist
  have hmemItem : ∀ item ∈ toSortedList (buildNarDirSmt maxBytes entries),
      item.2.1 ∈ entries ∧ item = narEntryToSmtItem maxBytes item.2.1 := by
    intro item hmem
    have hmem' := hpermItems.subset hmem
    rcases List.mem_map.mp hmem' with ⟨e, he, rfl⟩
    exact ⟨he, rfl⟩
  let extracted := (toSortedList (buildNarDirSmt maxBytes entries)).map (fun item => item.2.1)
  have hpermEntries : extracted.Perm (sortEntries entries) := by
    have h1 : extracted.Perm ((entries.map (narEntryToSmtItem maxBytes)).map (fun item => item.2.1)) :=
      hpermItems.map (fun item => item.2.1)
    have h2 : (entries.map (narEntryToSmtItem maxBytes)).map (fun item => item.2.1) = entries := by
      rw [List.map_map]
      have hcomp : ((fun item : BitKey (9 * maxBytes) × NarEntry × Nat => item.2.1) ∘
          narEntryToSmtItem maxBytes) = id := rfl
      rw [hcomp, List.map_id]
    rw [h2] at h1
    exact h1.trans (sortEntries_perm entries).symm
  have hsortedExtracted : extracted.Pairwise (fun a b => byteListLt a.1 b.1 = true) := by
    dsimp only [extracted]
    apply pairwise_map_of_mem
      (fun (a b : BitKey (9 * maxBytes) × NarEntry × Nat) => bitKeyLt a.1 b.1 = true)
      (fun (a b : NarEntry) => byteListLt a.1 b.1 = true)
      (fun (item : BitKey (9 * maxBytes) × NarEntry × Nat) => item.2.1)
      (toSortedList_sorted (buildNarDirSmt maxBytes entries))
    intro a ha b hb hlt
    have ⟨haMem, haEq⟩ := hmemItem a ha
    have ⟨hbMem, hbEq⟩ := hmemItem b hb
    have hkeyA : a.1 = encodeLexKey maxBytes a.2.1.1 := congrArg Prod.fst haEq
    have hkeyB : b.1 = encodeLexKey maxBytes b.2.1.1 := congrArg Prod.fst hbEq
    rw [hkeyA, hkeyB] at hlt
    exact (encodeLexKey_strict_mono maxBytes (hbound a.2.1 haMem) (hbound b.2.1 hbMem)).mpr hlt
  have hsortedCanon : (sortEntries entries).Pairwise (fun a b => byteListLt a.1 b.1 = true) :=
    sortEntries_pairwise_lt entries hnodup
  have hextractedEq : extracted = sortEntries entries :=
    pairwise_lt_perm_eq hpermEntries hsortedExtracted hsortedCanon
  have hrecon : toSortedList (buildNarDirSmt maxBytes entries) =
      extracted.map (narEntryToSmtItem maxBytes) := by
    dsimp only [extracted]
    rw [List.map_map]
    conv => lhs; rw [← List.map_id (toSortedList (buildNarDirSmt maxBytes entries))]
    apply List.map_congr_left
    intro item hmem
    exact (hmemItem item hmem).2
  rw [hrecon, hextractedEq]

/-- Total MS-SMT sum weight equals the exact serialized byte length of the canonical sorted NAR directory body. -/
theorem mssmt_total_weight_eq_nar_dir_len (maxBytes : Nat) (entries : List NarEntry)
    (hnodup : (entries.map Prod.fst).Nodup)
    (hbound : ∀ e ∈ entries, e.1.length ≤ maxBytes) :
    sumWeight (buildNarDirSmt maxBytes entries) =
      (serializeDirEntries (sortEntries entries)).length := by
  rw [sumWeight_eq_toSortedList_sum, toSortedList_buildNarDirSmt_eq maxBytes entries hnodup hbound,
      List.map_map, serializeDirEntries_length_eq_sum]
  rfl

/-- Flattening the MS-SMT bit-order traversal produces byte-for-byte identical canonical legacy NAR directory bytes. -/
theorem mssmt_inorder_eq_nar_dir_bytes (maxBytes : Nat) (entries : List NarEntry)
    (hnodup : (entries.map Prod.fst).Nodup)
    (hbound : ∀ e ∈ entries, e.1.length ≤ maxBytes) :
    ((toSortedList (buildNarDirSmt maxBytes entries)).map
      (fun item => serializeEntry item.2.1)).flatten =
      serializeDirEntries (sortEntries entries) := by
  rw [toSortedList_buildNarDirSmt_eq maxBytes entries hnodup hbound, List.map_map,
      serializeDirEntries_eq_flatMap, List.flatMap]
  rfl

private theorem filter_map_eq {α β : Type} (f : α → β) (p : β → Bool) (xs : List α) :
    (xs.map f).filter p = (xs.filter (fun a => p (f a))).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.filter_cons]
      cases p (f x) <;> simp [ih]

private theorem filter_congr_mem {α : Type} {p q : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, p x = q x) → xs.filter p = xs.filter q
  | [], _ => rfl
  | x :: xs, h => by
      have hx : p x = q x := h x (List.mem_cons_self ..)
      have hxs : xs.filter p = xs.filter q :=
        filter_congr_mem (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.filter_cons, hx, hxs]

/--
**Offset Isomorphism Theorem**:
For any entry `e` at canonical sorted position `idx`, the left-sibling weight sum computed purely
from its MS-SMT proof equals its exact Volterra byte offset `entryOffset` in the canonical
legacy `nix-archive-1` directory stream.
-/
theorem mssmt_proof_offset_eq_nar_entry_offset {Digest : Type} (H : HashSpec NarEntry Digest)
    (maxBytes : Nat) (entries : List NarEntry)
    (hnodup : (entries.map Prod.fst).Nodup)
    (hbound : ∀ e ∈ entries, e.1.length ≤ maxBytes)
    {idx : Nat} {e : NarEntry}
    (hget : (sortEntries entries)[idx]? = some e) :
    proofLeftOffset (encodeLexKey maxBytes e.1)
      (extractProof H (buildNarDirSmt maxBytes entries) (encodeLexKey maxBytes e.1)) =
      entryOffset (sortEntries entries) idx := by
  have heSorted : e ∈ sortEntries entries := List.mem_of_getElem? hget
  have heEntries : e ∈ entries := (sortEntries_perm entries).subset heSorted
  have hsorted : (sortEntries entries).Pairwise (fun a b => byteListLt a.1 b.1 = true) :=
    sortEntries_pairwise_lt entries hnodup
  rw [proofLeftOffset_eq_strictlySmallerSum, entryOffset_eq_filter_lt_sum hsorted hget]
  unfold strictlySmallerSum
  rw [toSortedList_buildNarDirSmt_eq maxBytes entries hnodup hbound]
  rw [filter_map_eq, List.map_map]
  have hfilter :
      (sortEntries entries).filter
          (fun a => bitKeyLt (narEntryToSmtItem maxBytes a).1 (encodeLexKey maxBytes e.1)) =
        (sortEntries entries).filter (fun a => byteListLt a.1 e.1) := by
    apply filter_congr_mem
    intro x hx
    have hxEntries : x ∈ entries := (sortEntries_perm entries).subset hx
    exact encodeLexKey_lt_eq maxBytes x.1 e.1 (hbound x hxEntries) (hbound e heEntries)
  rw [hfilter]
  rfl

/-- Full-file byte offset corollary: in `serializeNar (.directory entries)`, entry `e` begins at `80 + proofLeftOffset`. -/
theorem mssmt_proof_offset_eq_full_nar_offset {Digest : Type} (H : HashSpec NarEntry Digest)
    (maxBytes : Nat) (entries : List NarEntry)
    (hnodup : (entries.map Prod.fst).Nodup)
    (hbound : ∀ e ∈ entries, e.1.length ≤ maxBytes)
    {idx : Nat} {e : NarEntry}
    (hget : (sortEntries entries)[idx]? = some e) :
    narMagicBytes.length + dirOpenBytes.length +
      proofLeftOffset (encodeLexKey maxBytes e.1)
        (extractProof H (buildNarDirSmt maxBytes entries) (encodeLexKey maxBytes e.1)) =
      80 + entryOffset (sortEntries entries) idx := by
  rw [narMagicBytes_length, dirOpenBytes_length,
      mssmt_proof_offset_eq_nar_entry_offset H maxBytes entries hnodup hbound hget]

/-! ## 3. Permutation-Invariant Opportunistic Scatter-Gather Reconstruction -/

/-- Overwrite a slice of `buf` starting at `off` with `chunk`. -/
def writeSlice (buf : List UInt8) (off : Nat) (chunk : List UInt8) : List UInt8 :=
  buf.take off ++ chunk ++ buf.drop (off + chunk.length)

theorem writeSlice_length (buf : List UInt8) (off : Nat) (chunk : List UInt8)
    (hfit : off + chunk.length ≤ buf.length) :
    (writeSlice buf off chunk).length = buf.length := by
  simp only [writeSlice, List.length_append, List.length_take, List.length_drop]
  omega

theorem writeSlice_getElem? (buf : List UInt8) (off : Nat) (chunk : List UInt8)
    (hfit : off + chunk.length ≤ buf.length) (j : Nat) :
    (writeSlice buf off chunk)[j]? =
      if off ≤ j ∧ j < off + chunk.length then chunk[j - off]? else buf[j]? := by
  unfold writeSlice
  have htakeLen : (buf.take off).length = off := by simp; omega
  have hleftLen : (buf.take off ++ chunk).length = off + chunk.length := by
    simp [List.length_append, htakeLen]
  by_cases h1 : j < off
  · have hcond : ¬ (off ≤ j ∧ j < off + chunk.length) := by omega
    simp only [hcond, ↓reduceIte]
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
        List.getElem?_take_of_lt h1]
  · by_cases h2 : j < off + chunk.length
    · split
      · rw [List.getElem?_append_left (by omega),
            List.getElem?_append_right (by omega), htakeLen]
      · omega
    · split
      · omega
      · rw [List.getElem?_append_right (by omega), hleftLen, List.getElem?_drop]
        have hidx : off + chunk.length + (j - (off + chunk.length)) = j := by omega
        rw [hidx]

/-- Two non-overlapping slice writes commute identically regardless of arrival order. -/
theorem writeSlice_comm (buf : List UInt8) (o1 o2 : Nat) (c1 c2 : List UInt8)
    (hfit1 : o1 + c1.length ≤ buf.length)
    (hfit2 : o2 + c2.length ≤ buf.length)
    (hdisj : o1 + c1.length ≤ o2 ∨ o2 + c2.length ≤ o1) :
    writeSlice (writeSlice buf o1 c1) o2 c2 = writeSlice (writeSlice buf o2 c2) o1 c1 := by
  have hlen1 : (writeSlice buf o1 c1).length = buf.length := writeSlice_length buf o1 c1 hfit1
  have hlen2 : (writeSlice buf o2 c2).length = buf.length := writeSlice_length buf o2 c2 hfit2
  apply List.ext_getElem?
  intro j
  rw [writeSlice_getElem? _ o2 c2 (by omega) j,
      writeSlice_getElem? buf o1 c1 hfit1 j,
      writeSlice_getElem? _ o1 c1 (by omega) j,
      writeSlice_getElem? buf o2 c2 hfit2 j]
  by_cases h1 : o1 ≤ j ∧ j < o1 + c1.length
  · have h2 : ¬ (o2 ≤ j ∧ j < o2 + c2.length) := by omega
    simp [h1, h2]
  · by_cases h2 : o2 ≤ j ∧ j < o2 + c2.length
    · simp [h1, h2]
    · simp [h1, h2]

/-- Sequentially apply a list of `(offset, bytes)` scatter writes onto a pre-allocated buffer. -/
def scatterWrite (buf : List UInt8) (writes : List (Nat × List UInt8)) : List UInt8 :=
  writes.foldl (fun acc w => writeSlice acc w.1 w.2) buf

/-- Pairwise non-overlapping intervals predicate for scatter writes. -/
def DisjointWrites (writes : List (Nat × List UInt8)) : Prop :=
  writes.Pairwise (fun a b => a.1 + a.2.length ≤ b.1 ∨ b.1 + b.2.length ≤ a.1)

private theorem disjointWrites_perm {xs ys : List (Nat × List UInt8)}
    (hperm : xs.Perm ys) (hdisj : DisjointWrites xs) : DisjointWrites ys := by
  unfold DisjointWrites at hdisj ⊢
  exact (List.Perm.pairwise_iff (fun {_ _} h => h.symm) hperm).mp hdisj

theorem scatterWrite_perm_invariant {xs ys : List (Nat × List UInt8)} (buf : List UInt8)
    (hperm : xs.Perm ys)
    (hfit : ∀ w ∈ xs, w.1 + w.2.length ≤ buf.length)
    (hdisj : DisjointWrites xs) :
    scatterWrite buf xs = scatterWrite buf ys := by
  induction hperm generalizing buf with
  | nil => rfl
  | cons x _ ih =>
      have hfitX : x.1 + x.2.length ≤ buf.length := hfit x (List.mem_cons_self ..)
      have hlenX : (writeSlice buf x.1 x.2).length = buf.length :=
        writeSlice_length buf x.1 x.2 hfitX
      exact ih (writeSlice buf x.1 x.2)
        (fun w hw => by rw [hlenX]; exact hfit w (List.mem_cons_of_mem _ hw))
        (by unfold DisjointWrites at hdisj ⊢; exact (List.pairwise_cons.mp hdisj).2)
  | swap x y l =>
      have hfitY : y.1 + y.2.length ≤ buf.length := hfit y (List.mem_cons_self ..)
      have hfitX : x.1 + x.2.length ≤ buf.length :=
        hfit x (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hdisjYX : y.1 + y.2.length ≤ x.1 ∨ x.1 + x.2.length ≤ y.1 := by
        unfold DisjointWrites at hdisj
        exact (List.pairwise_cons.mp hdisj).1 x (List.mem_cons_self ..)
      simp only [scatterWrite, List.foldl_cons]
      rw [writeSlice_comm buf y.1 x.1 y.2 x.2 hfitY hfitX hdisjYX]
  | trans h1 _ ih1 ih2 =>
      rw [ih1 buf hfit hdisj,
          ih2 buf (fun w hw => hfit w (h1.symm.subset hw)) (disjointWrites_perm h1 hdisj)]

private def contiguousWrites (base : Nat) : List NarEntry → List (Nat × List UInt8)
  | [] => []
  | e :: es => (base, serializeEntry e) :: contiguousWrites (base + (serializeEntry e).length) es

private theorem writeSlice_prefix_append (pre suf chunk : List UInt8)
    (_hle : chunk.length ≤ suf.length) :
    writeSlice (pre ++ suf) pre.length chunk = (pre ++ chunk) ++ suf.drop chunk.length := by
  unfold writeSlice
  have htake : (pre ++ suf).take pre.length = pre := by
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  have hdrop : (pre ++ suf).drop (pre.length + chunk.length) = suf.drop chunk.length := by
    rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
        Nat.add_sub_cancel_left]
  rw [htake, hdrop]

private theorem scatterWrite_contiguous :
    ∀ (xs : List NarEntry) (pre suf : List UInt8),
      suf.length = (serializeDirEntries xs).length →
      scatterWrite (pre ++ suf) (contiguousWrites pre.length xs) = pre ++ serializeDirEntries xs
  | [], pre, suf, hlen => by
      simp only [serializeDirEntries_eq_nil, List.length_nil] at hlen
      have hsuf : suf = [] := List.eq_nil_of_length_eq_zero hlen
      subst hsuf
      simp [scatterWrite, contiguousWrites, serializeDirEntries_eq_nil]
  | e :: es, pre, suf, hlen => by
      simp only [serializeDirEntries_cons, List.length_append] at hlen
      simp only [scatterWrite, contiguousWrites, List.foldl_cons]
      rw [writeSlice_prefix_append pre suf (serializeEntry e) (by omega)]
      have hbase : pre.length + (serializeEntry e).length = (pre ++ serializeEntry e).length := by
        simp [List.length_append]
      rw [hbase]
      have hsufLen : (suf.drop (serializeEntry e).length).length = (serializeDirEntries es).length := by
        simp [List.length_drop]
        omega
      have ih := scatterWrite_contiguous es (pre ++ serializeEntry e)
        (suf.drop (serializeEntry e).length) hsufLen
      simpa [scatterWrite, serializeDirEntries_cons, List.append_assoc] using ih

private theorem contiguousWrites_disjoint :
    ∀ (base : Nat) (xs : List NarEntry), DisjointWrites (contiguousWrites base xs)
  | _, [] => List.Pairwise.nil
  | base, e :: es => by
      unfold DisjointWrites contiguousWrites
      rw [List.pairwise_cons]
      refine ⟨?_, contiguousWrites_disjoint (base + (serializeEntry e).length) es⟩
      have hge : ∀ (b : Nat) (ys : List NarEntry) (w : Nat × List UInt8),
          w ∈ contiguousWrites b ys → b ≤ w.1 := by
        intro b ys
        induction ys generalizing b with
        | nil => intro _ hm; cases hm
        | cons y ys ih =>
            intro w hm
            simp only [contiguousWrites, List.mem_cons] at hm
            rcases hm with rfl | htail
            · exact Nat.le_refl b
            · have h := ih (b + (serializeEntry y).length) w htail
              omega
      intro w hw
      exact Or.inl (hge (base + (serializeEntry e).length) es w hw)

private theorem contiguousWrites_fit :
    ∀ (base : Nat) (xs : List NarEntry) (w : Nat × List UInt8),
      w ∈ contiguousWrites base xs → w.1 + w.2.length ≤ base + (serializeDirEntries xs).length
  | _, [], _, hw => by cases hw
  | base, e :: es, w, hw => by
      simp only [contiguousWrites, List.mem_cons] at hw
      simp only [serializeDirEntries_cons, List.length_append]
      rcases hw with rfl | htail
      · simp only; omega
      · have ih := contiguousWrites_fit (base + (serializeEntry e).length) es w htail
        omega

private theorem map_entryOffset_eq_contiguousWrites :
    ∀ (xs : List NarEntry) (base : Nat),
      (List.range xs.length).map (fun i =>
        (base + entryOffset xs i,
         match xs[i]? with | some e => serializeEntry e | none => [])) =
        contiguousWrites base xs
  | [], _ => rfl
  | e :: es, base => by
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
                 entryOffset_zero, Nat.add_zero, List.getElem?_cons_zero, contiguousWrites]
      congr 1
      have hfun : (fun i =>
          (base + entryOffset (e :: es) (i + 1),
           match (e :: es)[i + 1]? with | some x => serializeEntry x | none => [])) =
          (fun i =>
            ((base + (serializeEntry e).length) + entryOffset es i,
             match es[i]? with | some x => serializeEntry x | none => [])) := by
        funext i
        rw [entryOffset_cons_succ, List.getElem?_cons_succ, Nat.add_assoc]
      change (List.range es.length).map (fun i =>
          (base + entryOffset (e :: es) (i + 1),
           match (e :: es)[i + 1]? with | some x => serializeEntry x | none => [])) =
          contiguousWrites (base + (serializeEntry e).length) es
      rw [hfun]
      exact map_entryOffset_eq_contiguousWrites es (base + (serializeEntry e).length)

/--
Opportunistic out-of-order scatter-gather reconstruction of a directory body using ONLY
`proofLeftOffset` computed from each arriving entry's MS-SMT proof.
-/
def scatterGatherDir {Digest : Type} (H : HashSpec NarEntry Digest)
    (maxBytes : Nat) (tree : Smt NarEntry (9 * maxBytes))
    (arrivals : List NarEntry) : List UInt8 :=
  let buf := List.replicate (sumWeight tree) 0
  let writes := arrivals.map (fun e =>
    let k := encodeLexKey maxBytes e.1
    (proofLeftOffset k (extractProof H tree k), serializeEntry e))
  scatterWrite buf writes

/-- Full `nix-archive-1` archive assembly around opportunistic `scatterGatherDir`. -/
def scatterGatherNar {Digest : Type} (H : HashSpec NarEntry Digest)
    (maxBytes : Nat) (tree : Smt NarEntry (9 * maxBytes))
    (arrivals : List NarEntry) : List UInt8 :=
  narMagicBytes ++ dirOpenBytes ++ scatterGatherDir H maxBytes tree arrivals ++ dirCloseBytes

private theorem writes_sorted_eq_contiguous {Digest : Type} (H : HashSpec NarEntry Digest)
    (maxBytes : Nat) (entries : List NarEntry)
    (hnodup : (entries.map Prod.fst).Nodup)
    (hbound : ∀ e ∈ entries, e.1.length ≤ maxBytes) :
    (sortEntries entries).map (fun e =>
      let k := encodeLexKey maxBytes e.1
      (proofLeftOffset k (extractProof H (buildNarDirSmt maxBytes entries) k), serializeEntry e)) =
      contiguousWrites 0 (sortEntries entries) := by
  rw [← map_entryOffset_eq_contiguousWrites (sortEntries entries) 0]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_map]
  by_cases hi : i < (sortEntries entries).length
  · have hget : (sortEntries entries)[i]? = some (sortEntries entries)[i] :=
      List.getElem?_eq_getElem hi
    have hrange : (List.range (sortEntries entries).length)[i]? = some i := by
      rw [List.getElem?_eq_getElem (by simp [hi])]
      simp
    rw [hget, hrange]
    simp only [Option.map_some, Nat.zero_add]
    have hoff := mssmt_proof_offset_eq_nar_entry_offset H maxBytes entries hnodup hbound hget
    rw [hoff, hget]
  · have hnone1 : (sortEntries entries)[i]? = none := List.getElem?_eq_none (by omega)
    have hnone2 : (List.range (sortEntries entries).length)[i]? = none :=
      List.getElem?_eq_none (by simp; omega)
    rw [hnone1, hnone2]
    rfl

/--
**Opportunistic Scatter-Gather Equivalence Theorem**:
Writing each entry's serialized bytes into a pre-allocated buffer at its MS-SMT proof-derived
byte offset in ANY permutation arrival order reproduces the exact canonical legacy
`nix-archive-1` directory byte stream.
-/
theorem scatterGather_reconstructs_exact_nar {Digest : Type} (H : HashSpec NarEntry Digest)
    (maxBytes : Nat) (entries arrivals : List NarEntry)
    (hnodup : (entries.map Prod.fst).Nodup)
    (hbound : ∀ e ∈ entries, e.1.length ≤ maxBytes)
    (hperm : arrivals.Perm entries) :
    scatterGatherDir H maxBytes (buildNarDirSmt maxBytes entries) arrivals =
      serializeDirEntries (sortEntries entries) := by
  unfold scatterGatherDir
  let tree := buildNarDirSmt maxBytes entries
  let sorted := sortEntries entries
  let mkWrite : NarEntry → Nat × List UInt8 := fun e =>
    let k := encodeLexKey maxBytes e.1
    (proofLeftOffset k (extractProof H tree k), serializeEntry e)
  have hpermSorted : arrivals.Perm sorted := hperm.trans (sortEntries_perm entries).symm
  have hpermWrites : (arrivals.map mkWrite).Perm (sorted.map mkWrite) := hpermSorted.map mkWrite
  have hsortedWrites : sorted.map mkWrite = contiguousWrites 0 sorted :=
    writes_sorted_eq_contiguous H maxBytes entries hnodup hbound
  have hlen : sumWeight tree = (serializeDirEntries sorted).length :=
    mssmt_total_weight_eq_nar_dir_len maxBytes entries hnodup hbound
  have hbufLen : (List.replicate (sumWeight tree) (0 : UInt8)).length =
      (serializeDirEntries sorted).length := by
    rw [List.length_replicate, hlen]
  have hdisjSorted : DisjointWrites (sorted.map mkWrite) := by
    rw [hsortedWrites]
    exact contiguousWrites_disjoint 0 sorted
  have hfitSorted : ∀ w ∈ sorted.map mkWrite,
      w.1 + w.2.length ≤ (List.replicate (sumWeight tree) (0 : UInt8)).length := by
    intro w hw
    rw [hsortedWrites] at hw
    rw [hbufLen]
    have hf := contiguousWrites_fit 0 sorted w hw
    omega
  have hdisjArr : DisjointWrites (arrivals.map mkWrite) :=
    disjointWrites_perm hpermWrites.symm hdisjSorted
  have hfitArr : ∀ w ∈ arrivals.map mkWrite,
      w.1 + w.2.length ≤ (List.replicate (sumWeight tree) (0 : UInt8)).length :=
    fun w hw => hfitSorted w (hpermWrites.subset hw)
  rw [scatterWrite_perm_invariant _ hpermWrites hfitArr hdisjArr, hsortedWrites]
  have hrecon := scatterWrite_contiguous sorted [] (List.replicate (sumWeight tree) 0) hbufLen
  simpa using hrecon

/-- Full archive corollary: `scatterGatherNar` reproduces the exact byte-for-byte legacy `serializeNar (.directory entries)`. -/
theorem scatterGatherNar_eq_serializeNar {Digest : Type} (H : HashSpec NarEntry Digest)
    (maxBytes : Nat) (entries arrivals : List NarEntry)
    (hnodup : (entries.map Prod.fst).Nodup)
    (hbound : ∀ e ∈ entries, e.1.length ≤ maxBytes)
    (hperm : arrivals.Perm entries) :
    scatterGatherNar H maxBytes (buildNarDirSmt maxBytes entries) arrivals =
      serializeNar (.directory entries) := by
  unfold scatterGatherNar
  rw [scatterGather_reconstructs_exact_nar H maxBytes entries arrivals hnodup hbound hperm,
      serializeNar_directory_eq]

/--
Receiver-side opportunistic scatter-gather using ONLY untrusted `(entry, proof)` packets
and the trusted `totalWeight` — requiring zero knowledge of the full MS-SMT.
-/
def scatterGatherVerified {Digest : Type} (maxBytes : Nat) (totalWeight : Nat)
    (packets : List (NarEntry × SmtProof Digest (9 * maxBytes))) : List UInt8 :=
  let buf := List.replicate totalWeight 0
  let writes := packets.map (fun ep =>
    (proofLeftOffset (encodeLexKey maxBytes ep.1.1) ep.2, serializeEntry ep.1))
  scatterWrite buf writes

/--
**End-to-End Cryptographic Reconstruction Theorem**:
Under a collision-free `HashSpec`, any receiver receiving `(entry, proof)` packets in ANY
permutation order and verifying each packet against ONLY the trusted 32-byte `rootHash`
reconstructs the 100% byte-for-byte identical canonical legacy `nix-archive-1` directory stream.
-/
theorem scatterGatherVerified_reconstructs_exact_nar {Digest : Type}
    {H : HashSpec NarEntry Digest} (hcf : CollisionFree H)
    (maxBytes : Nat) (entries : List NarEntry)
    (packets : List (NarEntry × SmtProof Digest (9 * maxBytes)))
    (hnodup : (entries.map Prod.fst).Nodup)
    (hbound : ∀ e ∈ entries, e.1.length ≤ maxBytes)
    (hperm : (packets.map Prod.fst).Perm entries)
    (hvalid : ∀ ep ∈ packets,
      (verifyProof H (H.leafHash ep.1 (serializeEntry ep.1).length)
        (serializeEntry ep.1).length (encodeLexKey maxBytes ep.1.1) ep.2).1 =
        rootHash H (buildNarDirSmt maxBytes entries)) :
    scatterGatherVerified maxBytes (sumWeight (buildNarDirSmt maxBytes entries)) packets =
      serializeDirEntries (sortEntries entries) := by
  let tree := buildNarDirSmt maxBytes entries
  have hwritesEq :
      packets.map (fun ep =>
        (proofLeftOffset (encodeLexKey maxBytes ep.1.1) ep.2, serializeEntry ep.1)) =
      (packets.map Prod.fst).map (fun e =>
        let k := encodeLexKey maxBytes e.1
        (proofLeftOffset k (extractProof H tree k), serializeEntry e)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro ep hep
    have ⟨_, hproof, _⟩ :=
      verifyProof_complete_inclusion hcf tree (encodeLexKey maxBytes ep.1.1)
        ep.1 (serializeEntry ep.1).length ep.2 (hvalid ep hep)
    simp only [Function.comp, hproof]
  unfold scatterGatherVerified
  rw [hwritesEq]
  exact scatterGather_reconstructs_exact_nar H maxBytes entries (packets.map Prod.fst)
    hnodup hbound hperm

/-! ## 4. Multi-Level Nested Recursive Directory Offset Composition -/

/-- Exact byte prefix preceding `serializeObj obj` inside `serializeEntry (name, obj)`. -/
def entryHeaderBytes (name : List UInt8) : List UInt8 :=
  narStr tokEntry ++ narStr tokLParen ++ narStr tokName ++ narStr name ++ narStr tokNode

/-- Exact byte length preceding `serializeObj obj` inside `serializeEntry (name, obj)` (`64 + |narStr name|`). -/
def entryHeaderLen (name : List UInt8) : Nat :=
  64 + (narStr name).length

private theorem narStr_tokEntry_length : (narStr tokEntry).length = 16 := by decide
private theorem narStr_tokLParen_length : (narStr tokLParen).length = 16 := by decide
private theorem narStr_tokName_length : (narStr tokName).length = 16 := by decide
private theorem narStr_tokNode_length : (narStr tokNode).length = 16 := by decide

theorem entryHeaderBytes_length (name : List UInt8) :
    (entryHeaderBytes name).length = entryHeaderLen name := by
  simp only [entryHeaderBytes, entryHeaderLen, List.length_append,
             narStr_tokEntry_length, narStr_tokLParen_length,
             narStr_tokName_length, narStr_tokNode_length]
  omega

theorem serializeEntry_eq_header_obj (name : List UInt8) (obj : NarObj) :
    serializeEntry (name, obj) = entryHeaderBytes name ++ serializeObj obj ++ narStr tokRParen := by
  simp only [serializeEntry, entryHeaderBytes, List.append_assoc]

theorem serializeEntry_directory_decomp (name : List UInt8) (childEntries : List NarEntry) :
    serializeEntry (name, .directory childEntries) =
      (entryHeaderBytes name ++ dirOpenBytes) ++
        serializeDirEntries (sortEntries childEntries) ++
        (dirCloseBytes ++ narStr tokRParen) := by
  rw [serializeEntry_eq_header_obj, serializeObj_directory_eq]
  simp only [List.append_assoc]

/--
A chain of MS-SMT proofs descending through an arbitrary number of nested directories
(each parameterized by its own `maxBytes` key-length bound) to a target directory entry.
-/
inductive NestedProofPath (Digest : Type) : Type where
  | leaf (maxBytes : Nat) (name : List UInt8) (proof : SmtProof Digest (9 * maxBytes)) :
      NestedProofPath Digest
  | step (maxBytes : Nat) (dirName : List UInt8) (proof : SmtProof Digest (9 * maxBytes))
      (rest : NestedProofPath Digest) :
      NestedProofPath Digest
  deriving Repr

/--
Recursive proof-derived byte offset relative to the root directory entries body,
composing `proofLeftOffset + entryHeaderLen dirName + dirOpenBytes.length` (`+ 56`)
at every nested directory boundary (matching `DESIGN.md` §4.3).
-/
def nestedProofLeftOffset {Digest : Type} : NestedProofPath Digest → Nat
  | .leaf maxBytes name proof =>
      proofLeftOffset (encodeLexKey maxBytes name) proof
  | .step maxBytes dirName proof rest =>
      proofLeftOffset (encodeLexKey maxBytes dirName) proof +
        entryHeaderLen dirName + dirOpenBytes.length +
        nestedProofLeftOffset rest

/-- Global byte offset inside `serializeNar (.directory rootEntries)` (`80 + nestedProofLeftOffset`). -/
def nestedNarOffset {Digest : Type} (path : NestedProofPath Digest) : Nat :=
  80 + nestedProofLeftOffset path

private theorem list_split_at_getElem {α : Type} :
    ∀ (xs : List α) (idx : Nat) (e : α),
      xs[idx]? = some e → xs = xs.take idx ++ [e] ++ xs.drop (idx + 1)
  | [], _, _, h => by simp at h
  | x :: xs, 0, e, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp
  | x :: xs, idx + 1, e, h => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (x :: ·) (list_split_at_getElem xs idx e h)

private theorem exists_getElem?_of_mem {α : Type} :
    ∀ {xs : List α} {e : α}, e ∈ xs → ∃ idx : Nat, xs[idx]? = some e
  | [], _, h => by cases h
  | x :: xs, e, h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | htail
      · exact ⟨0, rfl⟩
      · rcases exists_getElem?_of_mem htail with ⟨idx, hidx⟩
        exact ⟨idx + 1, hidx⟩

/-- Single-directory slice localization: entry `e` sits verbatim at its MS-SMT `proofLeftOffset`. -/
theorem serializeDirEntries_entry_slice {Digest : Type} (H : HashSpec NarEntry Digest)
    (maxBytes : Nat) (entries : List NarEntry)
    (hnodup : (entries.map Prod.fst).Nodup)
    (hbound : ∀ x ∈ entries, x.1.length ≤ maxBytes)
    {e : NarEntry} (hmem : e ∈ entries) :
    ∃ pre suf : List UInt8,
      serializeDirEntries (sortEntries entries) = pre ++ serializeEntry e ++ suf ∧
      pre.length = proofLeftOffset (encodeLexKey maxBytes e.1)
        (extractProof H (buildNarDirSmt maxBytes entries) (encodeLexKey maxBytes e.1)) := by
  have heSorted : e ∈ sortEntries entries := (sortEntries_perm entries).symm.subset hmem
  rcases exists_getElem?_of_mem heSorted with ⟨idx, hget⟩
  have hsplit := list_split_at_getElem (sortEntries entries) idx e hget
  refine ⟨serializeDirEntries ((sortEntries entries).take idx),
          serializeDirEntries ((sortEntries entries).drop (idx + 1)), ?_, ?_⟩
  · conv => lhs; rw [hsplit]
    exact subtree_independence _ _ _
  · change entryOffset (sortEntries entries) idx = _
    exact (mssmt_proof_offset_eq_nar_entry_offset H maxBytes entries hnodup hbound hget).symm

/--
Inductive witness that `path` descends through valid bounded-name nested directories
starting at `entries`, extracting honest MS-SMT proofs at each level down to `target`.
-/
inductive ValidNestedProof {Digest : Type} (H : HashSpec NarEntry Digest) :
    List NarEntry → NestedProofPath Digest → NarEntry → Prop where
  | leaf {maxBytes : Nat} {entries : List NarEntry} {target : NarEntry}
      (hnodup : (entries.map Prod.fst).Nodup)
      (hbound : ∀ e ∈ entries, e.1.length ≤ maxBytes)
      (hmem : target ∈ entries) :
      ValidNestedProof H entries
        (.leaf maxBytes target.1
          (extractProof H (buildNarDirSmt maxBytes entries) (encodeLexKey maxBytes target.1)))
        target
  | step {maxBytes : Nat} {entries childEntries : List NarEntry}
      {dirName : List UInt8} {rest : NestedProofPath Digest} {target : NarEntry}
      (hnodup : (entries.map Prod.fst).Nodup)
      (hbound : ∀ e ∈ entries, e.1.length ≤ maxBytes)
      (hmem : (dirName, .directory childEntries) ∈ entries)
      (hrest : ValidNestedProof H childEntries rest target) :
      ValidNestedProof H entries
        (.step maxBytes dirName
          (extractProof H (buildNarDirSmt maxBytes entries) (encodeLexKey maxBytes dirName))
          rest)
        target

/--
**Multi-Level Recursive Directory Offset Theorem**:
For any target entry `target` at arbitrary nesting depth reachable via `ValidNestedProof`,
its exact `serializeEntry target` byte slice occurs inside `serializeDirEntries (sortEntries entries)`
at exact byte offset `nestedProofLeftOffset path`.
-/
theorem nestedProofLeftOffset_dir_slice {Digest : Type} {H : HashSpec NarEntry Digest}
    {entries : List NarEntry} {path : NestedProofPath Digest} {target : NarEntry}
    (hvalid : ValidNestedProof H entries path target) :
    ∃ pre suf : List UInt8,
      serializeDirEntries (sortEntries entries) = pre ++ serializeEntry target ++ suf ∧
      pre.length = nestedProofLeftOffset path := by
  induction hvalid with
  | @leaf maxBytes entries target hnodup hbound hmem =>
      exact serializeDirEntries_entry_slice H maxBytes entries hnodup hbound hmem
  | @step maxBytes entries childEntries dirName rest target hnodup hbound hmem _ ih =>
      rcases serializeDirEntries_entry_slice H maxBytes entries hnodup hbound hmem with
        ⟨pre1, suf1, hdirEq, hpre1Len⟩
      rcases ih with ⟨pre2, suf2, hchildEq, hpre2Len⟩
      refine ⟨pre1 ++ entryHeaderBytes dirName ++ dirOpenBytes ++ pre2,
              suf2 ++ dirCloseBytes ++ narStr tokRParen ++ suf1, ?_, ?_⟩
      · rw [hdirEq, serializeEntry_directory_decomp, hchildEq]
        simp only [List.append_assoc]
      · simp only [List.length_append, hpre1Len, entryHeaderBytes_length, hpre2Len,
                   nestedProofLeftOffset]

/--
**Full-NAR Multi-Level Recursive Offset Theorem**:
For any target entry `target` at arbitrary nesting depth inside `serializeNar (.directory rootEntries)`,
its exact serialized bytes appear as the verbatim slice starting at `80 + nestedProofLeftOffset path`.
-/
theorem nestedProofLeftOffset_nar_slice {Digest : Type} {H : HashSpec NarEntry Digest}
    {rootEntries : List NarEntry} {path : NestedProofPath Digest} {target : NarEntry}
    (hvalid : ValidNestedProof H rootEntries path target) :
    ∃ pre suf : List UInt8,
      serializeNar (.directory rootEntries) = pre ++ serializeEntry target ++ suf ∧
      pre.length = 80 + nestedProofLeftOffset path := by
  rcases nestedProofLeftOffset_dir_slice hvalid with ⟨pre1, suf1, hdirEq, hpre1Len⟩
  refine ⟨narMagicBytes ++ dirOpenBytes ++ pre1, suf1 ++ dirCloseBytes, ?_, ?_⟩
  · rw [serializeNar_directory_eq, hdirEq]
    simp only [List.append_assoc]
  · simp only [List.length_append, narMagicBytes_length, dirOpenBytes_length, hpre1Len]

/-- Executable `drop`/`take` slice-extraction corollary matching runtime byte verification. -/
theorem nestedProofLeftOffset_nar_drop_take {Digest : Type} {H : HashSpec NarEntry Digest}
    {rootEntries : List NarEntry} {path : NestedProofPath Digest} {target : NarEntry}
    (hvalid : ValidNestedProof H rootEntries path target) :
    ((serializeNar (.directory rootEntries)).drop (80 + nestedProofLeftOffset path)).take
      (serializeEntry target).length = serializeEntry target := by
  rcases nestedProofLeftOffset_nar_slice hvalid with ⟨pre, suf, hnarEq, hpreLen⟩
  rw [hnarEq, ← hpreLen, List.append_assoc, List.drop_left,
      List.take_append_of_le_length (Nat.le_refl _), List.take_length]

/--
Untrusted-proof version of multi-level nested directory verification:
each level carries an arbitrary `SmtProof` checked only against that directory's `rootHash`.
-/
inductive VerifiedNestedProof {Digest : Type} (H : HashSpec NarEntry Digest) :
    List NarEntry → NestedProofPath Digest → NarEntry → Prop where
  | leaf {maxBytes : Nat} {entries : List NarEntry} {target : NarEntry}
      {proof : SmtProof Digest (9 * maxBytes)}
      (hnodup : (entries.map Prod.fst).Nodup)
      (hbound : ∀ e ∈ entries, e.1.length ≤ maxBytes)
      (hver : (verifyProof H (H.leafHash target (serializeEntry target).length)
                (serializeEntry target).length (encodeLexKey maxBytes target.1) proof).1 =
              rootHash H (buildNarDirSmt maxBytes entries)) :
      VerifiedNestedProof H entries (.leaf maxBytes target.1 proof) target
  | step {maxBytes : Nat} {entries childEntries : List NarEntry}
      {dirName : List UInt8} {proof : SmtProof Digest (9 * maxBytes)}
      {rest : NestedProofPath Digest} {target : NarEntry}
      (hnodup : (entries.map Prod.fst).Nodup)
      (hbound : ∀ e ∈ entries, e.1.length ≤ maxBytes)
      (hver : (verifyProof H
                (H.leafHash (dirName, .directory childEntries)
                  (serializeEntry (dirName, .directory childEntries)).length)
                (serializeEntry (dirName, .directory childEntries)).length
                (encodeLexKey maxBytes dirName) proof).1 =
              rootHash H (buildNarDirSmt maxBytes entries))
      (hrest : VerifiedNestedProof H childEntries rest target) :
      VerifiedNestedProof H entries (.step maxBytes dirName proof rest) target

private theorem mem_entries_of_lookup_buildNarDirSmt {maxBytes : Nat} {entries : List NarEntry}
    (hnodup : (entries.map Prod.fst).Nodup)
    (hbound : ∀ e ∈ entries, e.1.length ≤ maxBytes)
    {e : NarEntry} {w : Nat}
    (hlook : lookup (buildNarDirSmt maxBytes entries) (encodeLexKey maxBytes e.1) = some (e, w)) :
    e ∈ entries := by
  have hmemSorted : (encodeLexKey maxBytes e.1, e, w) ∈
      toSortedList (buildNarDirSmt maxBytes entries) :=
    (mem_toSortedList_iff _ _ _ _).mpr hlook
  have hperm := toSortedList_buildSmt_perm (narEntries_distinctKeys maxBytes entries hnodup hbound)
  have hmemMap : (encodeLexKey maxBytes e.1, e, w) ∈ entries.map (narEntryToSmtItem maxBytes) :=
    hperm.subset hmemSorted
  rcases List.mem_map.mp hmemMap with ⟨e', he', heq⟩
  unfold narEntryToSmtItem at heq
  injection heq with _ hp
  injection hp with heqE _
  subst heqE
  exact he'

/-- Under `CollisionFree H`, any untrusted `VerifiedNestedProof` forces honest `ValidNestedProof`. -/
theorem verifiedNestedProof_to_valid {Digest : Type} {H : HashSpec NarEntry Digest}
    (hcf : CollisionFree H) {entries : List NarEntry} {path : NestedProofPath Digest}
    {target : NarEntry} (hver : VerifiedNestedProof H entries path target) :
    ValidNestedProof H entries path target := by
  induction hver with
  | @leaf maxBytes entries target proof hnodup hbound hv =>
      have ⟨hlook, hproof, _⟩ :=
        verifyProof_complete_inclusion hcf (buildNarDirSmt maxBytes entries)
          (encodeLexKey maxBytes target.1) target (serializeEntry target).length proof hv
      have hmem := mem_entries_of_lookup_buildNarDirSmt hnodup hbound hlook
      subst hproof
      exact ValidNestedProof.leaf hnodup hbound hmem
  | @step maxBytes entries childEntries dirName proof rest target hnodup hbound hv _ ih =>
      have ⟨hlook, hproof, _⟩ :=
        verifyProof_complete_inclusion hcf (buildNarDirSmt maxBytes entries)
          (encodeLexKey maxBytes dirName)
          (dirName, .directory childEntries)
          (serializeEntry (dirName, .directory childEntries)).length proof hv
      have hmem := mem_entries_of_lookup_buildNarDirSmt hnodup hbound
        (e := (dirName, .directory childEntries)) hlook
      subst hproof
      exact ValidNestedProof.step hnodup hbound hmem ih

/--
**End-to-End Cryptographic Multi-Level Slice Theorem**:
Under a collision-free `HashSpec`, any chain of untrusted MS-SMT proofs verified solely against
each directory's `rootHash` locates `serializeEntry target` verbatim at `80 + nestedProofLeftOffset path`
inside `serializeNar (.directory rootEntries)`.
-/
theorem verifiedNestedProof_nar_slice {Digest : Type} {H : HashSpec NarEntry Digest}
    (hcf : CollisionFree H)
    {rootEntries : List NarEntry} {path : NestedProofPath Digest} {target : NarEntry}
    (hver : VerifiedNestedProof H rootEntries path target) :
    ∃ pre suf : List UInt8,
      serializeNar (.directory rootEntries) = pre ++ serializeEntry target ++ suf ∧
      pre.length = 80 + nestedProofLeftOffset path :=
  nestedProofLeftOffset_nar_slice (verifiedNestedProof_to_valid hcf hver)

/-- Cryptographic `drop`/`take` slice-extraction corollary for untrusted nested proof chains. -/
theorem verifiedNestedProof_nar_drop_take {Digest : Type} {H : HashSpec NarEntry Digest}
    (hcf : CollisionFree H)
    {rootEntries : List NarEntry} {path : NestedProofPath Digest} {target : NarEntry}
    (hver : VerifiedNestedProof H rootEntries path target) :
    ((serializeNar (.directory rootEntries)).drop (80 + nestedProofLeftOffset path)).take
      (serializeEntry target).length = serializeEntry target :=
  nestedProofLeftOffset_nar_drop_take (verifiedNestedProof_to_valid hcf hver)

end NarDistributed.LexOrderBridge
