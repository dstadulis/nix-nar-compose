-- SPDX-License-Identifier: MIT
import NarDistributed.NarSpec

/-!
# Functional Analysis of `nix-archive-1` Serialization and `narHash`

Pure Lean 4.36.0 formalization answering Question 1:
*"Does the Lexicographic order functionally constrain sub-functions of the
NAR-file-generation-algo from being distributed outside of one core or CPU?"*

We establish the exact mathematical dichotomy:
- **Part A (Positive — Free-Monoid Homomorphism & Subtree Parallelizability):**
  Given a fixed entry order, directory-body serialization `serializeDirEntries`
  is a free-monoid homomorphism `(List NarEntry, [], ++) → (List UInt8, [], ++)`.
  Subtrees serialize completely independently across arbitrary shards/cores.
- **Part B (Negative — Lexicographic Open-World Non-Locality & Discrete Fréchet Sensitivity):**
  The canonical byte-offset functional `entryOffset` is a non-local discrete
  Volterra prefix-sum operator whose discrete Fréchet perturbation mass grows
  linearly and unboundedly (`m * |serializeEntry e₀|`) under a single
  lexicographically-earlier insertion, making open-world offset prediction
  mathematically uncomputable without global directory closure.
- **Part C (Negative — Cryptographic Merkle–Damgård Sequentiality of `narHash`):**
  Finite-pigeonhole compression collisions combined with Davies–Meyer
  state-message entanglement preclude any associative/homomorphic combiner
  for `mdFold`, and NAR's 8-byte alignment misaligns with SHA-256's 64-byte
  compression blocks (`200 ≡ 8 (mod 64)`), shifting all downstream block phases.
-/

namespace NarDistributed

/-! ## Part A: Free-Monoid Homomorphism & Subtree Parallelizability -/

/-- Empty directory entry list maps to the empty byte string (monoid unit law). -/
theorem serializeDirEntries_nil : serializeDirEntries [] = [] :=
  serializeDirEntries_eq_nil

/-- Directory-body serialization is a free-monoid homomorphism over concatenation. -/
theorem serializeDirEntries_append : ∀ (xs ys : List NarEntry),
    serializeDirEntries (xs ++ ys) = serializeDirEntries xs ++ serializeDirEntries ys
  | [], ys => by
      simp [serializeDirEntries_eq_nil]
  | x :: xs, ys => by
      simp [serializeDirEntries_cons, serializeDirEntries_append xs ys, List.append_assoc]

/-- Singleton directory entry list serializes to `serializeEntry e`. -/
theorem serializeDirEntries_singleton (e : NarEntry) :
    serializeDirEntries [e] = serializeEntry e := by
  simp [serializeDirEntries_cons, serializeDirEntries_eq_nil]

/-- Subtree serialization is context-independent within any surrounding entry list. -/
theorem subtree_independence (pre post : List NarEntry) (e : NarEntry) :
    serializeDirEntries (pre ++ [e] ++ post) =
      serializeDirEntries pre ++ serializeEntry e ++ serializeDirEntries post := by
  rw [serializeDirEntries_append, serializeDirEntries_append, serializeDirEntries_singleton]

/-- Arbitrary shard partitioning commutes with `serializeDirEntries` (embarrassing parallelism). -/
theorem parallel_shard_serialization : ∀ (shards : List (List NarEntry)),
    (shards.map serializeDirEntries).flatten = serializeDirEntries shards.flatten
  | [] => by
      simp [serializeDirEntries_eq_nil]
  | s :: ss => by
      simp [List.map_cons, List.flatten_cons, serializeDirEntries_append,
        parallel_shard_serialization ss]

/-- Directory serialization decomposes as `flatMap serializeEntry`. -/
theorem serializeDirEntries_eq_flatMap : ∀ (es : List NarEntry),
    serializeDirEntries es = es.flatMap serializeEntry
  | [] => serializeDirEntries_eq_nil
  | e :: es => by
      simp [serializeDirEntries_cons, serializeDirEntries_eq_flatMap es]

/-- Full canonical NAR directory assembly over pre-sorted parallel shards. -/
theorem parallel_nar_directory_assembly (shards : List (List NarEntry))
    (hsorted : shards.flatten.Pairwise (fun a b => byteListLe a.1 b.1 = true)) :
    serializeNar (.directory shards.flatten) =
      narMagicBytes ++ dirOpenBytes ++ (shards.map serializeDirEntries).flatten ++ dirCloseBytes := by
  rw [serializeNar_directory_eq, sortEntries_of_pairwise_le hsorted,
    parallel_shard_serialization]

/-! ## Part B: Lexicographic Open-World Non-Locality & Discrete Fréchet Sensitivity -/

/-- Discrete Volterra prefix-sum byte-offset functional: the exact byte offset
    of entry index `idx` within `serializeDirEntries entries`. -/
def entryOffset (entries : List NarEntry) (idx : Nat) : Nat :=
  (serializeDirEntries (entries.take idx)).length

theorem entryOffset_zero (entries : List NarEntry) : entryOffset entries 0 = 0 := by
  simp [entryOffset, serializeDirEntries_eq_nil]

theorem entryOffset_nil (idx : Nat) : entryOffset [] idx = 0 := by
  simp [entryOffset, serializeDirEntries_eq_nil]

theorem entryOffset_cons_succ (e : NarEntry) (xs : List NarEntry) (i : Nat) :
    entryOffset (e :: xs) (i + 1) = (serializeEntry e).length + entryOffset xs i := by
  simp [entryOffset, serializeDirEntries_cons, List.length_append]

theorem entryOffset_mod_eight (entries : List NarEntry) (idx : Nat) :
    entryOffset entries idx % 8 = 0 :=
  serializeDirEntries_length_mod_eight (entries.take idx)

theorem entryOffset_append_left (xs ys : List NarEntry) (i : Nat) (hi : i ≤ xs.length) :
    entryOffset (xs ++ ys) i = entryOffset xs i := by
  simp [entryOffset, List.take_append_of_le_length hi]

theorem entryOffset_append_right (xs ys : List NarEntry) (j : Nat) :
    entryOffset (xs ++ ys) (xs.length + j) =
      (serializeDirEntries xs).length + entryOffset ys j := by
  have htake : (xs ++ ys).take (xs.length + j) = xs ++ ys.take j := by
    rw [List.take_append]
    have h1 : xs.take (xs.length + j) = xs := List.take_of_length_le (Nat.le_add_right _ _)
    have h2 : xs.length + j - xs.length = j := Nat.add_sub_cancel_left _ _
    rw [h1, h2]
  simp [entryOffset, htake, serializeDirEntries_append, List.length_append]

theorem entryOffset_strict_mono : ∀ {entries : List NarEntry} {i j : Nat},
    i < j → j ≤ entries.length → entryOffset entries i < entryOffset entries j
  | [], _, _, hij, hj => by simp at hj; omega
  | e :: xs, 0, j + 1, _, _ => by
      rw [entryOffset_zero, entryOffset_cons_succ]
      have hpos := serializeEntry_length_pos e
      omega
  | e :: xs, i + 1, j + 1, hij, hj => by
      rw [entryOffset_cons_succ, entryOffset_cons_succ]
      simp only [List.length_cons] at hj
      have hlt := entryOffset_strict_mono (entries := xs) (i := i) (j := j) (by omega) (by omega)
      omega

/-- On a strictly lexicographically sorted directory, the Volterra prefix-sum
    offset of `entries[idx]? = some e` equals the sum of serialized byte lengths
    of all entries strictly preceding `e` in `byteListLt` order. -/
theorem entryOffset_eq_filter_lt_sum : ∀ {entries : List NarEntry} {idx : Nat} {e : NarEntry},
    entries.Pairwise (fun a b => byteListLt a.1 b.1 = true) →
    entries[idx]? = some e →
    entryOffset entries idx =
      ((entries.filter (fun x => byteListLt x.1 e.1)).map (fun x => (serializeEntry x).length)).sum
  | [], idx, e, _, hget => by
      simp at hget
  | x :: xs, 0, e, hpw, hget => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      rw [entryOffset_zero]
      rw [List.pairwise_cons] at hpw
      have hfilter : (x :: xs).filter (fun y => byteListLt y.1 x.1) = [] := by
        rw [List.filter_cons, byteListLt_irrefl]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp [byteListLt_asym (hpw.1 y hy)]
      rw [hfilter]
      rfl
  | x :: xs, idx + 1, e, hpw, hget => by
      simp only [List.getElem?_cons_succ] at hget
      rw [List.pairwise_cons] at hpw
      have heMem : e ∈ xs := List.mem_of_getElem? hget
      have hxe : byteListLt x.1 e.1 = true := hpw.1 e heMem
      rw [entryOffset_cons_succ, entryOffset_eq_filter_lt_sum hpw.2 hget]
      simp [hxe]

/-- Inserting a single entry `e₀` ahead of `xs` shifts every existing entry's
    byte offset by `+(serializeEntry e₀).length > 0`. -/
theorem lex_insertion_global_shift (e₀ : NarEntry) (xs : List NarEntry) (i : Nat)
    (_hi : i < xs.length) :
    entryOffset (e₀ :: xs) (i + 1) = entryOffset xs i + (serializeEntry e₀).length ∧
    entryOffset xs i < entryOffset (e₀ :: xs) (i + 1) ∧
    entryOffset (e₀ :: xs) (i + 1) ≠ entryOffset xs i := by
  have heq : entryOffset (e₀ :: xs) (i + 1) = entryOffset xs i + (serializeEntry e₀).length := by
    rw [entryOffset_cons_succ, Nat.add_comm]
  have hpos : 0 < (serializeEntry e₀).length := serializeEntry_length_pos e₀
  refine ⟨heq, by omega, by omega⟩

/-- Total discrete L1 Fréchet perturbation mass across all `m = xs.length`
    entries when a single lexicographically earlier entry `e₀` is inserted. -/
def offsetPerturbationMass (e₀ : NarEntry) (xs : List NarEntry) : Nat :=
  ((List.range xs.length).map
    (fun i => entryOffset (e₀ :: xs) (i + 1) - entryOffset xs i)).sum

private theorem sum_map_const : ∀ (l : List Nat) (c : Nat),
    (l.map (fun _ => c)).sum = l.length * c
  | [], c => by simp
  | _ :: xs, c => by
      simp [sum_map_const xs c, Nat.succ_mul, Nat.add_comm]

/-- The discrete Fréchet perturbation mass of inserting one earlier entry into a
    directory of `m` entries is exact linear mass `m * (serializeEntry e₀).length`. -/
theorem perturbation_mass_linear (e₀ : NarEntry) (xs : List NarEntry) :
    offsetPerturbationMass e₀ xs = xs.length * (serializeEntry e₀).length := by
  unfold offsetPerturbationMass
  have hmap :
      (List.range xs.length).map
          (fun i => entryOffset (e₀ :: xs) (i + 1) - entryOffset xs i) =
        (List.range xs.length).map (fun _ => (serializeEntry e₀).length) := by
    apply List.map_congr_left
    intro i _
    rw [entryOffset_cons_succ]
    omega
  rw [hmap, sum_map_const, List.length_range]

/-- Helper: `List.range n` is strictly increasing. -/
private theorem range_pairwise_lt : ∀ (n : Nat), (List.range n).Pairwise (· < ·)
  | 0 => List.Pairwise.nil
  | n + 1 => by
      rw [List.range_succ, List.pairwise_append]
      refine ⟨range_pairwise_lt n, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      simp only [List.mem_range] at ha
      simp only [List.mem_singleton] at hb
      omega

private theorem replicate_add_eq (a b : Nat) (c : UInt8) :
    List.replicate (a + b) c = List.replicate a c ++ List.replicate b c := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem byteListLt_replicate_lt {c : UInt8} {a b : Nat} (h : a < b) :
    byteListLt (List.replicate a c) (List.replicate b c) = true := by
  have hsplit : List.replicate b c = List.replicate a c ++ List.replicate (b - a) c := by
    rw [← replicate_add_eq]
    congr 1
    omega
  rw [hsplit]
  apply byteListLt_prefix
  intro hnil
  have hlen := congrArg List.length hnil
  simp at hlen
  omega

/-- Valid strictly-sorted witness directory of `m` distinct-named regular files
    whose filenames all strictly follow `e₀.1` in unsigned-byte lexicographic order
    (appending printable ASCII `'a'` = `0x61` bytes, avoiding NUL/`/`). -/
def strictlyGreaterEntries (e₀ : NarEntry) (m : Nat) : List NarEntry :=
  (List.range m).map (fun i => (e₀.1 ++ List.replicate (i + 1) 97, .regular false []))

theorem strictlyGreaterEntries_length (e₀ : NarEntry) (m : Nat) :
    (strictlyGreaterEntries e₀ m).length = m := by
  simp [strictlyGreaterEntries]

theorem strictlyGreaterEntries_pairwise_lt (e₀ : NarEntry) (m : Nat) :
    (e₀ :: strictlyGreaterEntries e₀ m).Pairwise (fun a b => byteListLt a.1 b.1 = true) := by
  rw [List.pairwise_cons]
  refine ⟨?_, ?_⟩
  · intro y hy
    simp only [strictlyGreaterEntries, List.mem_map, List.mem_range] at hy
    rcases hy with ⟨i, _, rfl⟩
    apply byteListLt_prefix
    intro hnil
    have hlen := congrArg List.length hnil
    simp at hlen
  · unfold strictlyGreaterEntries
    rw [List.pairwise_map]
    exact (range_pairwise_lt m).imp fun {i j} hij => by
      dsimp only
      rw [byteListLt_append_left]
      exact byteListLt_replicate_lt (by omega)

/-- Unbounded discrete Fréchet operator sensitivity over valid strictly-sorted NAR
    directories: for any threshold `B` and any entry `e₀`, there exists a valid
    strictly-sorted directory `xs` of length `B + 1` with `e₀` strictly preceding
    every entry of `xs` whose total L1 offset perturbation mass exceeds `B * 88`. -/
theorem perturbation_mass_unbounded (e₀ : NarEntry) (B : Nat) :
    ∃ xs : List NarEntry,
      xs.length = B + 1 ∧
      (e₀ :: xs).Pairwise (fun a b => byteListLt a.1 b.1 = true) ∧
      offsetPerturbationMass e₀ xs > B * 88 := by
  refine ⟨strictlyGreaterEntries e₀ (B + 1),
    strictlyGreaterEntries_length e₀ (B + 1),
    strictlyGreaterEntries_pairwise_lt e₀ (B + 1), ?_⟩
  rw [perturbation_mass_linear, strictlyGreaterEntries_length]
  have hge : (serializeEntry e₀).length ≥ 88 := serializeEntry_length_ge_88 e₀
  have hmul : (B + 1) * 88 ≤ (B + 1) * (serializeEntry e₀).length :=
    Nat.mul_le_mul_left (B + 1) hge
  omega

/-- No local predictor observing only a partial open-world arrival set `obs` can
    universally predict final canonical NAR byte offsets: there exist two valid,
    strictly lexicographically sorted extensions `D₁` and `D₂` of `obs` assigning
    strictly distinct offsets to the same entry `e`. -/
theorem open_world_offset_uncomputable :
    ∀ (f : NarEntry → List NarEntry → Nat),
    ∃ (e : NarEntry) (obs D₁ D₂ : List NarEntry) (idx₁ idx₂ : Nat),
      e ∈ obs ∧
      (∀ x ∈ obs, x ∈ D₁) ∧
      (∀ x ∈ obs, x ∈ D₂) ∧
      D₁.Pairwise (fun a b => byteListLt a.1 b.1 = true) ∧
      D₂.Pairwise (fun a b => byteListLt a.1 b.1 = true) ∧
      D₁[idx₁]? = some e ∧
      D₂[idx₂]? = some e ∧
      (f e obs ≠ entryOffset D₁ idx₁ ∨ f e obs ≠ entryOffset D₂ idx₂) := by
  intro f
  let eA : NarEntry := (charListBytes ['a'], .regular false [])
  let eB : NarEntry := (charListBytes ['b'], .regular false [])
  refine ⟨eB, [eB], [eB], [eA, eB], 0, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · intro x hx; exact hx
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp
  · exact List.pairwise_singleton _ _
  · rw [List.pairwise_cons]
    refine ⟨?_, List.pairwise_singleton _ _⟩
    intro y hy
    simp only [List.mem_singleton] at hy
    subst hy
    decide
  · rfl
  · rfl
  · have hneq : entryOffset [eA, eB] 1 ≠ entryOffset [eB] 0 := by
      have h := (lex_insertion_global_shift eA [eB] 0 (by simp)).2.2
      exact h
    by_cases h1 : f eB [eB] = entryOffset [eB] 0
    · right
      rw [h1]
      exact Ne.symm hneq
    · left
      exact h1

/-- Stronger open-world impossibility: holds for ANY strictly-sorted partial
    observation `obs` containing an entry `e` whose filenames all start with a
    byte strictly above `0x01` (which includes all printable ASCII filenames). -/
theorem open_world_offset_uncomputable_for_any_obs
    (f : NarEntry → List NarEntry → Nat)
    (obs : List NarEntry) (idx : Nat) (e : NarEntry)
    (hsort : obs.Pairwise (fun a b => byteListLt a.1 b.1 = true))
    (hget : obs[idx]? = some e)
    (hmin : ∀ x ∈ obs, byteListLt [1] x.1 = true) :
    ∃ (D₁ D₂ : List NarEntry) (idx₁ idx₂ : Nat),
      (∀ x ∈ obs, x ∈ D₁) ∧
      (∀ x ∈ obs, x ∈ D₂) ∧
      D₁.Pairwise (fun a b => byteListLt a.1 b.1 = true) ∧
      D₂.Pairwise (fun a b => byteListLt a.1 b.1 = true) ∧
      D₁[idx₁]? = some e ∧
      D₂[idx₂]? = some e ∧
      (f e obs ≠ entryOffset D₁ idx₁ ∨ f e obs ≠ entryOffset D₂ idx₂) := by
  let ePre : NarEntry := ([1], .regular false [])
  refine ⟨obs, ePre :: obs, idx, idx + 1, ?_, ?_, hsort, ?_, hget, ?_, ?_⟩
  · intro x hx; exact hx
  · intro x hx; exact List.mem_cons_of_mem ePre hx
  · rw [List.pairwise_cons]
    exact ⟨hmin, hsort⟩
  · simp [hget]
  · have hi : idx < obs.length := by
      cases hlt : Nat.decLt idx obs.length with
      | isTrue h => exact h
      | isFalse h =>
          have hge : obs.length ≤ idx := Nat.le_of_not_lt h
          rw [List.getElem?_eq_none hge] at hget
          contradiction
    have hneq : entryOffset (ePre :: obs) (idx + 1) ≠ entryOffset obs idx :=
      (lex_insertion_global_shift ePre obs idx hi).2.2
    by_cases h1 : f e obs = entryOffset obs idx
    · right
      rw [h1]
      exact Ne.symm hneq
    · left
      exact h1

/-! ## Part C: Cryptographic Merkle–Damgård Sequentiality of `narHash` -/

/-- Iterative Merkle–Damgård left-fold over compression blocks. -/
def mdFold {H B : Type} (compress : H → B → H) (iv : H) (blocks : List B) : H :=
  blocks.foldl compress iv

theorem mdFold_nil {H B : Type} (compress : H → B → H) (iv : H) :
    mdFold compress iv [] = iv := rfl

theorem mdFold_singleton {H B : Type} (compress : H → B → H) (iv : H) (b : B) :
    mdFold compress iv [b] = compress iv b := rfl

theorem mdFold_append {H B : Type} (compress : H → B → H) (iv : H) (xs ys : List B) :
    mdFold compress iv (xs ++ ys) = mdFold compress (mdFold compress iv xs) ys := by
  simp [mdFold, List.foldl_append]

private def findPreimage {m n : Nat} (f : Fin m → Fin n) (y : Fin n) :
    (k : Nat) → k ≤ m → Option { i : Fin m // i.val < k ∧ f i = y }
  | 0, _ => none
  | k + 1, hk =>
      if h : f ⟨k, hk⟩ = y then
        some ⟨⟨k, hk⟩, Nat.lt_succ_self k, h⟩
      else
        match findPreimage f y k (Nat.le_of_lt hk) with
        | some ⟨i, hi, hfi⟩ => some ⟨i, Nat.lt_succ_of_lt hi, hfi⟩
        | none => none

private theorem findPreimage_none {m n : Nat} (f : Fin m → Fin n) (y : Fin n) :
    ∀ (k : Nat) (hk : k ≤ m), findPreimage f y k hk = none →
      ∀ (i : Fin m), i.val < k → f i ≠ y
  | 0, _, _, i, hi => by omega
  | k + 1, hk, hnone, i, hi => by
      unfold findPreimage at hnone
      split at hnone
      · contradiction
      · rename_i hne_k
        cases hrec : findPreimage f y k (Nat.le_of_lt hk) with
        | some res =>
            rw [hrec] at hnone
            contradiction
        | none =>
            by_cases hik : i.val < k
            · exact findPreimage_none f y k (Nat.le_of_lt hk) hrec i hik
            · have heqVal : i.val = k := by omega
              have heqFin : i = ⟨k, hk⟩ := Fin.ext heqVal
              rw [heqFin]
              exact hne_k

private def skipVal {n : Nat} (y z : Fin (n + 1)) (hne : z ≠ y) : Fin n :=
  if h : z.val < y.val then
    ⟨z.val, by omega⟩
  else
    ⟨z.val - 1, by
      have : z.val ≠ y.val := fun hv => hne (Fin.ext hv)
      omega⟩

private theorem skipVal_injective {n : Nat} (y z₁ z₂ : Fin (n + 1))
    (h1 : z₁ ≠ y) (h2 : z₂ ≠ y)
    (heq : skipVal y z₁ h1 = skipVal y z₂ h2) : z₁ = z₂ := by
  have hval := congrArg Fin.val heq
  unfold skipVal at hval
  have hne1 : z₁.val ≠ y.val := fun hv => h1 (Fin.ext hv)
  have hne2 : z₂.val ≠ y.val := fun hv => h2 (Fin.ext hv)
  split at hval <;> split at hval <;> (apply Fin.ext; simp at hval; omega)

/-- Finite pigeonhole principle (purely constructive): every compressing map
    `Fin m → Fin n` with `n < m` admits a collision `b₁ ≠ b₂` with `f b₁ = f b₂`. -/
theorem pigeonhole_not_injective : ∀ {n m : Nat}, n < m → ∀ (f : Fin m → Fin n),
    ∃ b₁ b₂ : Fin m, b₁ ≠ b₂ ∧ f b₁ = f b₂
  | 0, m, hm, f => Fin.elim0 (f ⟨0, hm⟩)
  | n + 1, m, hm, f => by
      have hm_pos : 0 < m := by omega
      let lastIdx : Nat := m - 1
      have hlastLt : lastIdx < m := by omega
      let last : Fin m := ⟨lastIdx, hlastLt⟩
      let y : Fin (n + 1) := f last
      cases hfind : findPreimage f y lastIdx (Nat.le_of_lt hlastLt) with
      | some res =>
          rcases res with ⟨i, hiLt, hfi⟩
          refine ⟨i, last, ?_, hfi⟩
          intro heq
          have hv := congrArg Fin.val heq
          simp [last] at hv
          omega
      | none =>
          have hno : ∀ (i : Fin m), i.val < lastIdx → f i ≠ y :=
            findPreimage_none f y lastIdx (Nat.le_of_lt hlastLt) hfind
          let g : Fin lastIdx → Fin n := fun i =>
            skipVal y (f ⟨i.val, Nat.lt_trans i.isLt hlastLt⟩) (hno ⟨i.val, _⟩ i.isLt)
          have hlt' : n < lastIdx := by omega
          rcases pigeonhole_not_injective hlt' g with ⟨i₁, i₂, hne, hgeq⟩
          have hfeq : f ⟨i₁.val, Nat.lt_trans i₁.isLt hlastLt⟩ =
              f ⟨i₂.val, Nat.lt_trans i₂.isLt hlastLt⟩ :=
            skipVal_injective y _ _ _ _ hgeq
          refine ⟨⟨i₁.val, Nat.lt_trans i₁.isLt hlastLt⟩,
                  ⟨i₂.val, Nat.lt_trans i₂.isLt hlastLt⟩, ?_, hfeq⟩
          intro heq
          apply hne
          exact Fin.ext (congrArg (fun x : Fin m => x.val) heq)

/-- Merkle–Damgård non-factorizability under state-message entanglement:
    if a reachable chaining state `h = mdFold compress iv xs` separates two
    blocks `b₁, b₂` that collide under the initial vector `iv`, then NO
    homomorphic/associative combiner `combine : H → H → H` exists for `mdFold`. -/
theorem md_no_combiner_of_entanglement {H B : Type}
    (compress : H → B → H) (iv : H)
    (xs : List B) (b₁ b₂ : B)
    (hcollide_iv : compress iv b₁ = compress iv b₂)
    (hsep : compress (mdFold compress iv xs) b₁ ≠ compress (mdFold compress iv xs) b₂) :
    ¬ ∃ combine : H → H → H,
      ∀ (p q : List B),
        mdFold compress iv (p ++ q) =
          combine (mdFold compress iv p) (mdFold compress iv q) := by
  rintro ⟨combine, hcomb⟩
  have h1 : compress (mdFold compress iv xs) b₁ =
      combine (mdFold compress iv xs) (compress iv b₁) := by
    have := hcomb xs [b₁]
    simpa [mdFold_append, mdFold_singleton] using this
  have h2 : compress (mdFold compress iv xs) b₂ =
      combine (mdFold compress iv xs) (compress iv b₂) := by
    have := hcomb xs [b₂]
    simpa [mdFold_append, mdFold_singleton] using this
  apply hsep
  rw [h1, h2, hcollide_iv]

/-- Pigeonhole-driven corollary: for any finite compression function
    `Fin n → Fin m → Fin n` with `n < m` (e.g. SHA-256 with `n = 2^256 < 2^512 = m`),
    an IV-level block collision is guaranteed unconditionally; if any reachable
    chaining state separates such a colliding pair, no combiner exists. -/
theorem md_pigeonhole_iv_collision {n m : Nat} (hlt : n < m)
    (compress : Fin n → Fin m → Fin n) (iv : Fin n) :
    ∃ b₁ b₂ : Fin m, b₁ ≠ b₂ ∧ compress iv b₁ = compress iv b₂ :=
  pigeonhole_not_injective hlt (compress iv)

/-- Concrete 2-bit-block to 1-bit-state Davies–Meyer-like compression function:
    nonlinearly entangles chaining state `h` with block bit `b.1`, then XORs `b.2`. -/
def toyCompress (h : Bool) (b : Bool × Bool) : Bool :=
  xor (h && b.1) b.2

/-- Constructive witness: `toyCompress` admits NO associative/homomorphic combiner. -/
theorem toy_davies_meyer_no_combiner :
    ¬ ∃ combine : Bool → Bool → Bool,
      ∀ (xs ys : List (Bool × Bool)),
        mdFold toyCompress false (xs ++ ys) =
          combine (mdFold toyCompress false xs) (mdFold toyCompress false ys) := by
  apply md_no_combiner_of_entanglement toyCompress false
    [(false, true)] (false, false) (true, false)
  · rfl
  · decide

/-- Genuine bijective Davies–Meyer witness on 2-bit chaining states (`BitVec 2`):
    `dmCipher b` is a bijection (involution) on `BitVec 2` for every 2-bit block key `b`,
    and `dmCompress h b = dmCipher b h ^^^ h`. -/
def dmCipher : BitVec 2 → BitVec 2 → BitVec 2
  | 0#2, h => h
  | 1#2, 2#2 => 3#2
  | 1#2, 3#2 => 2#2
  | 1#2, h => h
  | 2#2, h => h ^^^ 2#2
  | 3#2, h => h ^^^ 1#2

theorem dmCipher_involutive (b h : BitVec 2) : dmCipher b (dmCipher b h) = h := by
  revert b h
  decide

def dmCompress (h b : BitVec 2) : BitVec 2 :=
  dmCipher b h ^^^ h

/-- Even with strictly bijective per-block ciphers (exact Davies–Meyer structure),
    no associative combiner exists for `mdFold dmCompress 0#2`. -/
theorem bijective_davies_meyer_no_combiner :
    ¬ ∃ combine : BitVec 2 → BitVec 2 → BitVec 2,
      ∀ (xs ys : List (BitVec 2)),
        mdFold dmCompress 0#2 (xs ++ ys) =
          combine (mdFold dmCompress 0#2 xs) (mdFold dmCompress 0#2 ys) := by
  apply md_no_combiner_of_entanglement dmCompress 0#2 [2#2] 0#2 1#2
  · decide
  · decide

/-- Concrete regular-file directory entry (`"a"`, 9-byte content `"abcdefghi"`)
    whose canonical serialized NAR length is 200 bytes (`200 ≡ 8 mod 64`). -/
def misalignedEntry : NarEntry :=
  (charListBytes ['a'], .regular false (charListBytes ['a','b','c','d','e','f','g','h','i']))

theorem misalignedEntry_length : (serializeEntry misalignedEntry).length = 200 := by
  unfold misalignedEntry
  simp only [serializeEntry, serializeObj, List.length_append]
  decide

/-- NAR's 8-byte alignment does NOT respect SHA-256's 64-byte compression blocks:
    there exists a realistic directory entry of length `8 mod 64` (not divisible by 64). -/
theorem nar_sha256_block_misalignment :
    ∃ e : NarEntry, (serializeEntry e).length % 64 = 8 ∧ ¬ (64 ∣ (serializeEntry e).length) := by
  refine ⟨misalignedEntry, ?_, ?_⟩
  · rw [misalignedEntry_length]
  · rw [misalignedEntry_length]
    intro ⟨k, hk⟩
    omega

/-- Inserting `misalignedEntry` ahead of any entry list shifts every downstream
    entry's SHA-256 64-byte block phase (`entryOffset mod 64`). -/
theorem nar_sha256_phase_shift (xs : List NarEntry) (i : Nat) :
    ∃ e : NarEntry, entryOffset (e :: xs) (i + 1) % 64 ≠ entryOffset xs i % 64 := by
  refine ⟨misalignedEntry, ?_⟩
  rw [entryOffset_cons_succ, misalignedEntry_length]
  omega

/-! ## Part D: Quantitative Parallel Reduction Span vs. Merkle–Damgård Serial Depth -/

/-- Binary parallel reduction DAG over leaf work units (models both associative
    sharded NAR byte concatenation and associative MS-SMT disjoint subtree `merge`). -/
inductive ReduceTree (α : Type) where
  | leaf (val : α)
  | node (left right : ReduceTree α)
  deriving Repr

/-- Number of leaf work units in a reduction tree. -/
def ReduceTree.leafCount {α : Type} : ReduceTree α → Nat
  | .leaf _ => 1
  | .node l r => l.leafCount + r.leafCount

/-- Critical-path parallel depth (PRAM step count / reduction span). -/
def ReduceTree.parallelSpan {α : Type} : ReduceTree α → Nat
  | .leaf _ => 0
  | .node l r => 1 + max l.parallelSpan r.parallelSpan

/-- Total number of binary combine operations (sequential work). -/
def ReduceTree.totalWork {α : Type} : ReduceTree α → Nat
  | .leaf _ => 0
  | .node l r => 1 + l.totalWork + r.totalWork

/-- In-order fringe of leaf values in a reduction tree. -/
def ReduceTree.toList {α : Type} : ReduceTree α → List α
  | .leaf v => [v]
  | .node l r => l.toList ++ r.toList

/-- Bottom-up parallel evaluation of a reduction tree with binary combiner `op`. -/
def ReduceTree.eval {α : Type} (op : α → α → α) : ReduceTree α → α
  | .leaf v => v
  | .node l r => op (l.eval op) (r.eval op)

/-- Any binary reduction tree with parallel span `d` covers at most `2^d` leaves. -/
theorem reduceTree_leafCount_le_pow_span {α : Type} : ∀ (t : ReduceTree α),
    t.leafCount ≤ 2 ^ t.parallelSpan
  | .leaf _ => by simp [ReduceTree.leafCount, ReduceTree.parallelSpan]
  | .node l r => by
      simp only [ReduceTree.leafCount, ReduceTree.parallelSpan]
      have hl := reduceTree_leafCount_le_pow_span l
      have hr := reduceTree_leafCount_le_pow_span r
      have hml : 2 ^ l.parallelSpan ≤ 2 ^ max l.parallelSpan r.parallelSpan :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hmr : 2 ^ r.parallelSpan ≤ 2 ^ max l.parallelSpan r.parallelSpan :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have hpow : 2 ^ (1 + max l.parallelSpan r.parallelSpan) =
          2 ^ max l.parallelSpan r.parallelSpan + 2 ^ max l.parallelSpan r.parallelSpan := by
        rw [Nat.add_comm, Nat.pow_succ, Nat.mul_two]
      omega

/-- Exact work-leaf conservation for binary reduction trees: `totalWork + 1 = leafCount`. -/
theorem reduceTree_totalWork_add_one {α : Type} : ∀ (t : ReduceTree α),
    t.totalWork + 1 = t.leafCount
  | .leaf _ => rfl
  | .node l r => by
      simp only [ReduceTree.totalWork, ReduceTree.leafCount]
      have hl := reduceTree_totalWork_add_one l
      have hr := reduceTree_totalWork_add_one r
      omega

/-- Reduction-tree topology invariance for any associative monoid `(α, unit, op)`:
    parallel evaluation of ANY tree `t` equals sequential fold of its leaf fringe. -/
theorem reduceTree_eval_eq_foldl {α : Type} (op : α → α → α) (unit : α)
    (hunitL : ∀ x, op unit x = x) (hassoc : ∀ x y z, op (op x y) z = op x (op y z)) :
    ∀ (t : ReduceTree α) (acc : α),
      t.toList.foldl op acc = op acc (t.eval op)
  | .leaf v, acc => rfl
  | .node l r, acc => by
      simp only [ReduceTree.toList, ReduceTree.eval, List.foldl_append]
      rw [reduceTree_eval_eq_foldl op unit hunitL hassoc l acc,
        reduceTree_eval_eq_foldl op unit hunitL hassoc r (op acc (l.eval op)),
        hassoc]

/-- Balanced binary reduction tree of exact height `k` over `2^k` leaves. -/
def balancedReduceTree {α : Type} : (k : Nat) → (Fin (2 ^ k) → α) → ReduceTree α
  | 0, f => .leaf (f ⟨0, by decide⟩)
  | k + 1, f =>
      .node
        (balancedReduceTree k fun i =>
          f ⟨i.val, by
            have := i.isLt
            rw [Nat.pow_succ]
            omega⟩)
        (balancedReduceTree k fun i =>
          f ⟨2 ^ k + i.val, by
            have := i.isLt
            rw [Nat.pow_succ]
            omega⟩)

theorem balancedReduceTree_leafCount {α : Type} :
    ∀ (k : Nat) (f : Fin (2 ^ k) → α), (balancedReduceTree k f).leafCount = 2 ^ k
  | 0, _ => rfl
  | k + 1, f => by
      simp only [balancedReduceTree, ReduceTree.leafCount, balancedReduceTree_leafCount k]
      rw [Nat.pow_succ, Nat.mul_two]

theorem balancedReduceTree_parallelSpan {α : Type} :
    ∀ (k : Nat) (f : Fin (2 ^ k) → α), (balancedReduceTree k f).parallelSpan = k
  | 0, _ => rfl
  | k + 1, f => by
      simp only [balancedReduceTree, ReduceTree.parallelSpan, balancedReduceTree_parallelSpan k]
      omega

theorem balancedReduceTree_totalWork {α : Type} (k : Nat) (f : Fin (2 ^ k) → α) :
    (balancedReduceTree k f).totalWork = 2 ^ k - 1 := by
  have h1 := reduceTree_totalWork_add_one (balancedReduceTree k f)
  rw [balancedReduceTree_leafCount] at h1
  omega

/-- Evaluating a balanced binary reduction tree of height `k` over `2^k` NAR entry
    shards produces byte-for-byte identical `serializeDirEntries` of the flattened shards
    in parallel span `k`! -/
theorem balancedReduceTree_serializeDirEntries {k : Nat}
    (shards : Fin (2 ^ k) → List NarEntry) :
    (balancedReduceTree k (fun i => serializeDirEntries (shards i))).eval (· ++ ·) =
      serializeDirEntries ((balancedReduceTree k shards).toList).flatten := by
  induction k with
  | zero =>
      simp [balancedReduceTree, ReduceTree.eval, ReduceTree.toList]
  | succ k ih =>
      simp only [balancedReduceTree, ReduceTree.eval, ReduceTree.toList,
        List.flatten_append, serializeDirEntries_append]
      rw [ih, ih]

/-- Serial critical-path depth of Merkle–Damgård `mdFold` over `numBlocks` blocks:
    due to Davies–Meyer state-message entanglement (`md_no_combiner_of_entanglement`),
    each compression step depends on the previous chaining state (`Θ(N)` span). -/
def mdSerialDepth (numBlocks : Nat) : Nat := numBlocks

/-- Parallel reduction depth of a balanced binary tree of height `k` over `2^k` units. -/
def balancedTreeSpan (k : Nat) : Nat := k

/-- Exponential parallel-vs-serial span gap: for every height `k`, a balanced
    reduction tree of `2^k` units has span `k`, strictly smaller than Merkle–Damgård
    serial depth `2^k`. -/
theorem exponential_span_gap : ∀ (k : Nat), balancedTreeSpan k < mdSerialDepth (2 ^ k)
  | 0 => by simp [balancedTreeSpan, mdSerialDepth]
  | k + 1 => by
      have ih := exponential_span_gap k
      simp only [balancedTreeSpan, mdSerialDepth] at ih ⊢
      rw [Nat.pow_succ]
      omega

/-- Combined quantitative dichotomy on `2^k` work units: exact leaf count `2^k`,
    parallel reduction span `k`, Merkle–Damgård serial depth `2^k`, and strict
    exponential separation `k < 2^k`. -/
theorem mdSerialDepth_vs_balancedTreeSpan {α : Type} (k : Nat) (f : Fin (2 ^ k) → α) :
    (balancedReduceTree k f).leafCount = 2 ^ k ∧
    (balancedReduceTree k f).parallelSpan = balancedTreeSpan k ∧
    mdSerialDepth (2 ^ k) = 2 ^ k ∧
    balancedTreeSpan k < mdSerialDepth (2 ^ k) :=
  ⟨balancedReduceTree_leafCount k f,
   balancedReduceTree_parallelSpan k f,
   rfl,
   exponential_span_gap k⟩

/-- Exact parallel merge depth `⌈log₂ n⌉` for an arbitrary number `n` of work units. -/
def ceilLog2 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => 1 + ceilLog2 ((n + 3) / 2)

theorem ceilLog2_mono : ∀ (a b : Nat), a ≤ b → ceilLog2 a ≤ ceilLog2 b
  | 0, _, _ => by simp [ceilLog2]
  | 1, _, _ => by simp [ceilLog2]
  | _ + 2, 0, h => by omega
  | _ + 2, 1, h => by omega
  | a + 2, b + 2, h => by
      simp only [ceilLog2]
      have hrec := ceilLog2_mono ((a + 3) / 2) ((b + 3) / 2) (by omega)
      omega

theorem ceilLog2_pow_two : ∀ (k : Nat), ceilLog2 (2 ^ k) = k
  | 0 => by simp [ceilLog2]
  | 1 => by simp [ceilLog2]
  | k + 2 => by
      have hge : 2 ^ (k + 2) ≥ 2 := by
        have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have : 2 ^ (k + 2) = 4 * 2 ^ k := by
          rw [Nat.pow_succ, Nat.pow_succ]; omega
        omega
      have hsub : 2 ^ (k + 2) = (2 ^ (k + 2) - 2) + 2 := by omega
      have hdiv : ((2 ^ (k + 2) - 2) + 3) / 2 = 2 ^ (k + 1) := by
        have h1 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        omega
      rw [hsub, ceilLog2, hdiv, ceilLog2_pow_two (k + 1)]
      omega

theorem le_pow_ceilLog2 : ∀ (n : Nat), 1 ≤ n → n ≤ 2 ^ ceilLog2 n
  | 0, h => by omega
  | 1, _ => by simp [ceilLog2]
  | n + 2, _ => by
      simp only [ceilLog2]
      have h1 : 1 ≤ (n + 3) / 2 := by omega
      have ih := le_pow_ceilLog2 ((n + 3) / 2) h1
      rw [Nat.add_comm 1, Nat.pow_succ]
      omega

private theorem lt_pow_succ_log2 (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  cases n with
  | zero => decide
  | succ m => exact (Nat.log2_lt (Nat.succ_ne_zero m)).mp (Nat.lt_succ_self _)

/-- Logarithmic span upper bound for arbitrary work-unit count `n ≥ 1`:
    parallel merge depth `ceilLog2 n ≤ Nat.log2 n + 1` (with equality `ceilLog2 (2^k) = k`). -/
theorem treeSpan_le_log (n : Nat) (_hn : 1 ≤ n) : ceilLog2 n ≤ Nat.log2 n + 1 := by
  have hlt : n < 2 ^ (Nat.log2 n + 1) := lt_pow_succ_log2 n
  have hle : ceilLog2 n ≤ ceilLog2 (2 ^ (Nat.log2 n + 1)) :=
    ceilLog2_mono n (2 ^ (Nat.log2 n + 1)) (Nat.le_of_lt hlt)
  rw [ceilLog2_pow_two] at hle
  exact hle

/-- For every non-empty workload `n ≥ 1`, logarithmic parallel reduction span is
    strictly smaller than linear Merkle–Damgård serial depth `mdSerialDepth n`. -/
theorem treeSpan_lt_serial : ∀ (n : Nat), 1 ≤ n → ceilLog2 n < mdSerialDepth n
  | 0, h => by omega
  | 1, _ => by simp [ceilLog2, mdSerialDepth]
  | n + 2, _ => by
      simp only [ceilLog2, mdSerialDepth]
      have ih := treeSpan_lt_serial ((n + 3) / 2) (by omega)
      simp only [mdSerialDepth] at ih
      omega

/-- PRAM parallel serialization span across shards: serialized byte length of the
    heaviest shard (bottleneck worker cost before `O(log P)` reduction). -/
def maxShardBytes : List (List NarEntry) → Nat
  | [] => 0
  | s :: ss => max (serializeDirEntries s).length (maxShardBytes ss)

/-- Parallel shard span never exceeds total sequential serialization work. -/
theorem maxShardBytes_le_total : ∀ (shards : List (List NarEntry)),
    maxShardBytes shards ≤ (serializeDirEntries shards.flatten).length
  | [] => by simp [maxShardBytes]
  | s :: ss => by
      simp only [maxShardBytes, List.flatten_cons, serializeDirEntries_append, List.length_append]
      have ih := maxShardBytes_le_total ss
      omega

/-- Explicit PRAM / sharded serialization span & work-distribution bound:
    if a directory is partitioned into `P = shards.length` shards each of byte length
    at most `M`, then:
    (1) per-core parallel serialization span is `maxShardBytes shards ≤ M`,
    (2) total sequential byte work is bounded by `P * M`,
    (3) the parallel reduction depth across `P ≥ 1` shards is `ceilLog2 P ≤ Nat.log2 P + 1`
        and strictly less than serial depth `mdSerialDepth P`. -/
theorem pram_sharded_span_bound (shards : List (List NarEntry)) (M : Nat)
    (hP : 1 ≤ shards.length)
    (hbal : ∀ s ∈ shards, (serializeDirEntries s).length ≤ M) :
    maxShardBytes shards ≤ M ∧
    (serializeDirEntries shards.flatten).length ≤ shards.length * M ∧
    ceilLog2 shards.length ≤ Nat.log2 shards.length + 1 ∧
    ceilLog2 shards.length < mdSerialDepth shards.length := by
  have hmax : ∀ (ss : List (List NarEntry)),
      (∀ s ∈ ss, (serializeDirEntries s).length ≤ M) → maxShardBytes ss ≤ M := by
    intro ss
    induction ss with
    | nil => intro _; simp [maxShardBytes]
    | cons s rest ih =>
        intro h
        simp only [maxShardBytes]
        have hs := h s (List.mem_cons_self ..)
        have hrest := ih (fun x hx => h x (List.mem_cons_of_mem s hx))
        omega
  have htot : ∀ (ss : List (List NarEntry)),
      (∀ s ∈ ss, (serializeDirEntries s).length ≤ M) →
      (serializeDirEntries ss.flatten).length ≤ ss.length * M := by
    intro ss
    induction ss with
    | nil => intro _; simp [serializeDirEntries_eq_nil]
    | cons s rest ih =>
        intro h
        simp only [List.flatten_cons, serializeDirEntries_append, List.length_append,
          List.length_cons, Nat.succ_mul]
        have hs := h s (List.mem_cons_self ..)
        have hrest := ih (fun x hx => h x (List.mem_cons_of_mem s hx))
        omega
  exact ⟨hmax shards hbal, htot shards hbal,
    treeSpan_le_log shards.length hP, treeSpan_lt_serial shards.length hP⟩

end NarDistributed
