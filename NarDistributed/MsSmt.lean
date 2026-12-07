-- SPDX-License-Identifier: MIT
/-!
# Merkle-Sum Sparse Merkle Tree (MS-SMT) Formalization

Formal verification of an axiomatic Merkle-Sum Sparse Merkle Tree (MS-SMT)
for sequencing-independent, opportunistic distributed composition of archives.
Every internal branch binds `(leftHash, rightHash, sumWeight)` so that disjoint
merges form an Abelian partial monoid while additive weights invert prefix sums.

Key results:
* Fixed-depth MSB-first bit keys (`BitKey d`) with a verified strict total order (`bitKeyLt`).
* Canonical sparse Merkle-sum trees (`Smt V d`) with smart branch collapsing (`mkBranch`),
  `Canonical` invariant preservation, and extensionality (`smt_ext`).
* Sequencing independence: `insert_comm`, `buildSmt_perm_invariant`,
  `rootHash_buildSmt_perm_invariant`, and `sumWeight_buildSmt_perm_invariant`.
* Opportunistic distributed merge (`merge`): Abelian monoid laws on disjoint trees,
  conservation of byte mass (`sumWeight_merge`), and reduction-tree equivalence
  (`merge_buildSmt_append`).
* Inclusion and non-inclusion proofs (`SmtProof`, `extractProof`, `verifyProof`) with
  soundness (`verifyProof_sound_inclusion`, `verifyProof_sound_non_inclusion`),
  collision-resistant completeness (`verifyProof_complete_inclusion`,
  `verifyProof_complete_non_inclusion`), and buffer-bound safety
  (`proofLeftOffset_add_weight_le`).
* Crown jewel: `proofLeftOffset_eq_strictlySmallerSum`, proving that the sum of left-sibling
  weights along a key's MS-SMT proof equals the exact weight sum of all leaves with strictly
  smaller keys.
-/

namespace NarDistributed.MsSmt

/-! ## 1. Fixed-Depth Bit Keys and Strict Lexicographic Order -/

/-- Fixed-depth MSB-first bitstring key of length `d`. -/
inductive BitKey : Nat → Type where
  | nil  : BitKey 0
  | cons : Bool → BitKey d → BitKey (d + 1)
  deriving Repr

/-- Structural decidable equality on `BitKey d`. -/
def BitKey.decEq : {d : Nat} → (a b : BitKey d) → Decidable (a = b)
  | 0, .nil, .nil => isTrue rfl
  | _ + 1, .cons b1 r1, .cons b2 r2 =>
      match Bool.decEq b1 b2, BitKey.decEq r1 r2 with
      | isTrue hb, isTrue hr => isTrue (by subst hb; subst hr; rfl)
      | isFalse hb, _ => isFalse (fun h => hb (by injection h))
      | _, isFalse hr => isFalse (fun h => hr (by injection h))

instance {d : Nat} : DecidableEq (BitKey d) := BitKey.decEq

/-- Strict MSB-first lexicographic order on `BitKey d` (`false < true`). -/
def bitKeyLt : {d : Nat} → BitKey d → BitKey d → Bool
  | 0, .nil, .nil => false
  | _ + 1, .cons false r1, .cons false r2 => bitKeyLt r1 r2
  | _ + 1, .cons false _,  .cons true _   => true
  | _ + 1, .cons true _,   .cons false _  => false
  | _ + 1, .cons true r1,  .cons true r2  => bitKeyLt r1 r2

theorem bitKeyLt_irrefl : ∀ {d : Nat} (k : BitKey d), bitKeyLt k k = false
  | 0, .nil => rfl
  | _ + 1, .cons false r => bitKeyLt_irrefl r
  | _ + 1, .cons true r  => bitKeyLt_irrefl r

theorem bitKeyLt_ne {d : Nat} {k1 k2 : BitKey d} (h : bitKeyLt k1 k2 = true) : k1 ≠ k2 := by
  intro heq
  subst heq
  rw [bitKeyLt_irrefl] at h
  contradiction

theorem bitKeyLt_asymm : ∀ {d : Nat} {k1 k2 : BitKey d},
    bitKeyLt k1 k2 = true → bitKeyLt k2 k1 = false
  | 0, .nil, .nil, h => by simp [bitKeyLt] at h
  | d + 1, .cons false r1, .cons false r2, h => @bitKeyLt_asymm d r1 r2 h
  | _ + 1, .cons false _,  .cons true _,   _ => rfl
  | _ + 1, .cons true _,   .cons false _,  h => by simp [bitKeyLt] at h
  | d + 1, .cons true r1,  .cons true r2,  h => @bitKeyLt_asymm d r1 r2 h

theorem bitKeyLt_trans : ∀ {d : Nat} {k1 k2 k3 : BitKey d},
    bitKeyLt k1 k2 = true → bitKeyLt k2 k3 = true → bitKeyLt k1 k3 = true
  | 0, .nil, .nil, .nil, h1, _ => by simp [bitKeyLt] at h1
  | d + 1, .cons false r1, .cons false r2, .cons false r3, h1, h2 => @bitKeyLt_trans d r1 r2 r3 h1 h2
  | _ + 1, .cons false _,  .cons false _,  .cons true _,   _,  _  => rfl
  | _ + 1, .cons false _,  .cons true _,   .cons false _,  _,  h2 => by simp [bitKeyLt] at h2
  | _ + 1, .cons false _,  .cons true _,   .cons true _,   _,  _  => rfl
  | _ + 1, .cons true _,   .cons false _,  _,              h1, _  => by simp [bitKeyLt] at h1
  | _ + 1, .cons true _,   .cons true _,   .cons false _,  _,  h2 => by simp [bitKeyLt] at h2
  | d + 1, .cons true r1,  .cons true r2,  .cons true r3,  h1, h2 => @bitKeyLt_trans d r1 r2 r3 h1 h2

theorem bitKeyLt_trichotomous : ∀ {d : Nat} (k1 k2 : BitKey d),
    bitKeyLt k1 k2 = true ∨ k1 = k2 ∨ bitKeyLt k2 k1 = true
  | 0, .nil, .nil => Or.inr (Or.inl rfl)
  | _ + 1, .cons false r1, .cons false r2 =>
      match bitKeyLt_trichotomous r1 r2 with
      | Or.inl h => Or.inl h
      | Or.inr (Or.inl h) => Or.inr (Or.inl (by rw [h]))
      | Or.inr (Or.inr h) => Or.inr (Or.inr h)
  | _ + 1, .cons false _, .cons true _ => Or.inl rfl
  | _ + 1, .cons true _,  .cons false _ => Or.inr (Or.inr rfl)
  | _ + 1, .cons true r1, .cons true r2 =>
      match bitKeyLt_trichotomous r1 r2 with
      | Or.inl h => Or.inl h
      | Or.inr (Or.inl h) => Or.inr (Or.inl (by rw [h]))
      | Or.inr (Or.inr h) => Or.inr (Or.inr h)

/-! ## 2. Cryptographic Hash Specification (Axiomatic Merkle-Sum Commitment) -/

/-- Recursive empty-subtree hash tower: `emptyTower e b (d + 1) = b (emptyTower e b d) (emptyTower e b d) 0`. -/
def emptyTower {Digest : Type} (emptyLeaf : Digest)
    (branchHash : Digest → Digest → Nat → Digest) : Nat → Digest
  | 0 => emptyLeaf
  | d + 1 =>
      let prev := emptyTower emptyLeaf branchHash d
      branchHash prev prev 0

/--
Cryptographic hash specification for a Merkle-Sum Sparse Merkle Tree.
Internal branch commitments bind `(leftHash, rightHash, sumWeight)` for additive
byte-mass conservation and offset extraction, and the empty-subtree digest at
height `d + 1` equals hashing two empty children at height `d` with weight `0`
so canonical empty-branch collapsing is hash-preserving.
-/
structure HashSpec (V Digest : Type) where
  emptyHash      : Nat → Digest
  leafHash       : V → Nat → Digest
  branchHash     : Digest → Digest → Nat → Digest
  emptyHash_succ : ∀ d, emptyHash (d + 1) = branchHash (emptyHash d) (emptyHash d) 0

/-- Construct a `HashSpec` directly from an empty leaf digest, leaf hash, and branch hash. -/
def HashSpec.fromEmptyLeaf {V Digest : Type}
    (emptyLeaf : Digest)
    (leafHash : V → Nat → Digest)
    (branchHash : Digest → Digest → Nat → Digest) : HashSpec V Digest where
  emptyHash := emptyTower emptyLeaf branchHash
  leafHash := leafHash
  branchHash := branchHash
  emptyHash_succ := fun _ => rfl

private def buildEmptyTableAux {Digest : Type} (emptyLeaf : Digest)
    (branchHash : Digest → Digest → Nat → Digest) : Nat → Array Digest
  | 0 => #[emptyLeaf]
  | n + 1 =>
      let arr := buildEmptyTableAux emptyLeaf branchHash n
      let prev := arr.getD n emptyLeaf
      arr.push (branchHash prev prev 0)

private theorem buildEmptyTableAux_size {Digest : Type} (emptyLeaf : Digest)
    (branchHash : Digest → Digest → Nat → Digest) :
    ∀ n, (buildEmptyTableAux emptyLeaf branchHash n).size = n + 1
  | 0 => rfl
  | n + 1 => by
      rw [buildEmptyTableAux, Array.size_push, buildEmptyTableAux_size emptyLeaf branchHash n]

private theorem buildEmptyTableAux_get {Digest : Type} (emptyLeaf : Digest)
    (branchHash : Digest → Digest → Nat → Digest) :
    ∀ n (i : Nat) (h : i < (buildEmptyTableAux emptyLeaf branchHash n).size),
      (buildEmptyTableAux emptyLeaf branchHash n)[i] = emptyTower emptyLeaf branchHash i
  | 0, i, h => by
      have hi : i = 0 := by simp [buildEmptyTableAux] at h; omega
      subst hi
      rfl
  | n + 1, i, h => by
      have hsize : (buildEmptyTableAux emptyLeaf branchHash n).size = n + 1 :=
        buildEmptyTableAux_size emptyLeaf branchHash n
      unfold buildEmptyTableAux
      by_cases hlt : i < (buildEmptyTableAux emptyLeaf branchHash n).size
      · rw [Array.getElem_push_lt hlt]
        exact buildEmptyTableAux_get emptyLeaf branchHash n i hlt
      · have hi : i = n + 1 := by
          unfold buildEmptyTableAux at h
          rw [Array.size_push, hsize] at h
          omega
        have hget : ∀ (arr : Array Digest) (x : Digest) (idx : Nat) (h1 : idx < (arr.push x).size),
            idx = arr.size → (arr.push x)[idx] = x := by
          intro arr x idx h1 h2
          subst h2
          exact Array.getElem_push_eq
        rw [hget _ _ i (by simpa [buildEmptyTableAux] using h) (by omega)]
        rw [hi]
        have hn : n < (buildEmptyTableAux emptyLeaf branchHash n).size := by omega
        have hgetD : (buildEmptyTableAux emptyLeaf branchHash n).getD n emptyLeaf =
            (buildEmptyTableAux emptyLeaf branchHash n)[n] := by
          simp [Array.getD, hn]
        rw [hgetD, buildEmptyTableAux_get emptyLeaf branchHash n n hn]
        rfl

/--
Construct a `HashSpec` with an `O(1)` precomputed empty-hash cache up to `maxDepth`,
provably extensionally equal to `emptyTower`.
-/
def HashSpec.fromEmptyLeafCached {V Digest : Type}
    (maxDepth : Nat)
    (emptyLeaf : Digest)
    (leafHash : V → Nat → Digest)
    (branchHash : Digest → Digest → Nat → Digest) : HashSpec V Digest :=
  let table := buildEmptyTableAux emptyLeaf branchHash maxDepth
  let lookupFn : Nat → Digest := fun d =>
    if h : d < table.size then table[d] else emptyTower emptyLeaf branchHash d
  have hlookup : ∀ d, lookupFn d = emptyTower emptyLeaf branchHash d := by
    intro d
    dsimp [lookupFn]
    split
    · next h => exact buildEmptyTableAux_get emptyLeaf branchHash maxDepth d h
    · rfl
  { emptyHash := lookupFn
    leafHash := leafHash
    branchHash := branchHash
    emptyHash_succ := fun d => by
      rw [hlookup (d + 1), hlookup d]
      rfl }

/-- Collision-resistance assumptions on `HashSpec` needed for proof completeness/unforgeability. -/
structure CollisionFree {V Digest : Type} (H : HashSpec V Digest) : Prop where
  branch_inj : ∀ l1 r1 w1 l2 r2 w2,
    H.branchHash l1 r1 w1 = H.branchHash l2 r2 w2 → l1 = l2 ∧ r1 = r2 ∧ w1 = w2
  leaf_inj : ∀ v1 w1 v2 w2,
    H.leafHash v1 w1 = H.leafHash v2 w2 → v1 = v2 ∧ w1 = w2
  leaf_ne_empty : ∀ v w, H.leafHash v w ≠ H.emptyHash 0

/-! ## 3. Canonical Sparse Merkle-Sum Tree (`Smt`) -/

/-- Depth-indexed Sparse Merkle-Sum Tree storing values of type `V` with `Nat` weights. -/
inductive Smt (V : Type) : Nat → Type where
  | empty  : {d : Nat} → Smt V d
  | leaf   : V → Nat → Smt V 0
  | branch : {d : Nat} → Smt V d → Smt V d → Smt V (d + 1)
  deriving Repr

/-- Smart branch constructor collapsing `branch empty empty` into `empty`. -/
def mkBranch {V : Type} {d : Nat} (l r : Smt V d) : Smt V (d + 1) :=
  match l, r with
  | .empty, .empty => .empty
  | l, r => .branch l r

/-- Canonicity invariant: no subtree is `branch empty empty`. -/
inductive Canonical {V : Type} : {d : Nat} → Smt V d → Prop where
  | empty  : {d : Nat} → Canonical (.empty : Smt V d)
  | leaf   : ∀ v w, Canonical (.leaf v w)
  | branch : {d : Nat} → {l r : Smt V d} →
      Canonical l → Canonical r → ¬ (l = .empty ∧ r = .empty) →
      Canonical (.branch l r)

theorem mkBranch_canonical {V : Type} {d : Nat} {l r : Smt V d}
    (hl : Canonical l) (hr : Canonical r) : Canonical (mkBranch l r) := by
  cases l <;> cases r
  · exact Canonical.empty
  · exact Canonical.branch hl hr (by intro ⟨_, h⟩; cases h)
  · exact Canonical.branch hl hr (by intro ⟨_, h⟩; cases h)
  · exact Canonical.branch hl hr (by intro ⟨h, _⟩; cases h)
  · exact Canonical.branch hl hr (by intro ⟨h, _⟩; cases h)
  · exact Canonical.branch hl hr (by intro ⟨h, _⟩; cases h)
  · exact Canonical.branch hl hr (by intro ⟨h, _⟩; cases h)

/-! ## 4. Core Operations: Lookup, Insert, Sum Weight, Root Hash, Merge, Build -/

/-- Lookup key `k` in `t`, returning `some (v, w)` if present or `none` if absent. -/
def lookup {V : Type} : {d : Nat} → Smt V d → BitKey d → Option (V × Nat)
  | _, .empty, _ => none
  | 0, .leaf v w, .nil => some (v, w)
  | _ + 1, .branch l _, .cons false rest => lookup l rest
  | _ + 1, .branch _ r, .cons true rest  => lookup r rest

theorem lookup_empty {V : Type} {d : Nat} (k : BitKey d) :
    lookup (.empty : Smt V d) k = none := rfl

theorem lookup_mkBranch_false {V : Type} {d : Nat} (l r : Smt V d) (k : BitKey d) :
    lookup (mkBranch l r) (.cons false k) = lookup l k := by
  cases l <;> cases r <;> rfl

theorem lookup_mkBranch_true {V : Type} {d : Nat} (l r : Smt V d) (k : BitKey d) :
    lookup (mkBranch l r) (.cons true k) = lookup r k := by
  cases l <;> cases r <;> rfl

theorem canonical_empty_iff {V : Type} {d : Nat} {t : Smt V d} (hc : Canonical t) :
    (∀ k : BitKey d, lookup t k = none) ↔ t = .empty := by
  constructor
  · intro hall
    induction hc with
    | empty => rfl
    | leaf v w =>
        have h := hall .nil
        simp [lookup] at h
    | branch hl hr hne ihL ihR =>
        have hle : _ = Smt.empty := ihL (fun k => hall (.cons false k))
        have hre : _ = Smt.empty := ihR (fun k => hall (.cons true k))
        exact absurd ⟨hle, hre⟩ hne
  · intro heq k
    subst heq
    rfl

/-- Extensionality of canonical MS-SMTs: identical `lookup` functions imply structural equality. -/
theorem smt_ext {V : Type} : ∀ {d : Nat} {t1 t2 : Smt V d},
    Canonical t1 → Canonical t2 → (∀ k : BitKey d, lookup t1 k = lookup t2 k) → t1 = t2
  | 0, .empty, .empty, _, _, _ => rfl
  | 0, .empty, .leaf v w, _, _, h => by
      have h0 := h .nil
      simp [lookup] at h0
  | 0, .leaf v w, .empty, _, _, h => by
      have h0 := h .nil
      simp [lookup] at h0
  | 0, .leaf v1 w1, .leaf v2 w2, _, _, h => by
      have h0 := h .nil
      simp [lookup] at h0
      rw [h0.1, h0.2]
  | _ + 1, .empty, .empty, _, _, _ => rfl
  | _ + 1, .empty, .branch l2 r2, _, hc2, h => by
      have hempty : Smt.branch l2 r2 = .empty :=
        (canonical_empty_iff hc2).mp (fun k => (h k).symm)
      cases hempty
  | _ + 1, .branch l1 r1, .empty, hc1, _, h => by
      have hempty : Smt.branch l1 r1 = .empty :=
        (canonical_empty_iff hc1).mp (fun k => h k)
      cases hempty
  | _ + 1, .branch l1 r1, .branch l2 r2, hc1, hc2, h => by
      cases hc1 with
      | branch hl1 hr1 _ =>
        cases hc2 with
        | branch hl2 hr2 _ =>
          have hl : l1 = l2 := smt_ext hl1 hl2 (fun k => h (.cons false k))
          have hr : r1 = r2 := smt_ext hr1 hr2 (fun k => h (.cons true k))
          rw [hl, hr]

/-- Insert `(k, v, w)` into `t`, preserving `Canonical`. -/
def insert {V : Type} : {d : Nat} → Smt V d → BitKey d → V → Nat → Smt V d
  | 0, _, .nil, v, w => .leaf v w
  | _ + 1, .empty, .cons false rest, v, w => mkBranch (insert .empty rest v w) .empty
  | _ + 1, .empty, .cons true rest,  v, w => mkBranch .empty (insert .empty rest v w)
  | _ + 1, .branch l r, .cons false rest, v, w => mkBranch (insert l rest v w) r
  | _ + 1, .branch l r, .cons true rest,  v, w => mkBranch l (insert r rest v w)

private theorem mkBranch_ne_empty_left {V : Type} {d : Nat} {l r : Smt V d}
    (hl : l ≠ .empty) : mkBranch l r ≠ .empty := by
  cases l with
  | empty => exact absurd rfl hl
  | leaf _ _ => cases r <;> (intro h; cases h)
  | branch _ _ => cases r <;> (intro h; cases h)

private theorem mkBranch_ne_empty_right {V : Type} {d : Nat} {l r : Smt V d}
    (hr : r ≠ .empty) : mkBranch l r ≠ .empty := by
  cases r with
  | empty => exact absurd rfl hr
  | leaf _ _ => cases l <;> (intro h; cases h)
  | branch _ _ => cases l <;> (intro h; cases h)

theorem insert_ne_empty {V : Type} : ∀ {d : Nat} (t : Smt V d) (k : BitKey d) (v : V) (w : Nat),
    insert t k v w ≠ .empty
  | 0, _, .nil, _, _ => by intro h; cases h
  | _ + 1, .empty, .cons false rest, v, w =>
      mkBranch_ne_empty_left (insert_ne_empty (.empty : Smt V _) rest v w)
  | _ + 1, .empty, .cons true rest, v, w =>
      mkBranch_ne_empty_right (insert_ne_empty (.empty : Smt V _) rest v w)
  | _ + 1, .branch l _, .cons false rest, v, w =>
      mkBranch_ne_empty_left (insert_ne_empty l rest v w)
  | _ + 1, .branch _ r, .cons true rest, v, w =>
      mkBranch_ne_empty_right (insert_ne_empty r rest v w)

theorem insert_canonical {V : Type} : ∀ {d : Nat} {t : Smt V d}, Canonical t →
    (k : BitKey d) → (v : V) → (w : Nat) → Canonical (insert t k v w)
  | 0, _, _, .nil, v, w => Canonical.leaf v w
  | _ + 1, .empty, _, .cons false rest, v, w =>
      mkBranch_canonical (insert_canonical Canonical.empty rest v w) Canonical.empty
  | _ + 1, .empty, _, .cons true rest, v, w =>
      mkBranch_canonical Canonical.empty (insert_canonical Canonical.empty rest v w)
  | _ + 1, .branch l r, hc, .cons false rest, v, w => by
      cases hc with
      | branch hl hr _ =>
        exact mkBranch_canonical (insert_canonical hl rest v w) hr
  | _ + 1, .branch l r, hc, .cons true rest, v, w => by
      cases hc with
      | branch hl hr _ =>
        exact mkBranch_canonical hl (insert_canonical hr rest v w)

theorem lookup_insert_same {V : Type} : ∀ {d : Nat} (t : Smt V d) (k : BitKey d) (v : V) (w : Nat),
    lookup (insert t k v w) k = some (v, w)
  | 0, _, .nil, _, _ => rfl
  | _ + 1, .empty, .cons false rest, v, w => by
      simp only [insert, lookup_mkBranch_false]
      exact lookup_insert_same .empty rest v w
  | _ + 1, .empty, .cons true rest, v, w => by
      simp only [insert, lookup_mkBranch_true]
      exact lookup_insert_same .empty rest v w
  | _ + 1, .branch l _, .cons false rest, v, w => by
      simp only [insert, lookup_mkBranch_false]
      exact lookup_insert_same l rest v w
  | _ + 1, .branch _ r, .cons true rest, v, w => by
      simp only [insert, lookup_mkBranch_true]
      exact lookup_insert_same r rest v w

theorem lookup_insert_other {V : Type} : ∀ {d : Nat} (t : Smt V d) {k1 k2 : BitKey d}
    (v : V) (w : Nat), k1 ≠ k2 → lookup (insert t k1 v w) k2 = lookup t k2
  | 0, _, .nil, .nil, _, _, hne => absurd rfl hne
  | _ + 1, .empty, .cons false r1, .cons false r2, v, w, hne => by
      simp only [insert, lookup_mkBranch_false]
      exact lookup_insert_other .empty v w (fun h => hne (by rw [h]))
  | _ + 1, .empty, .cons false _, .cons true _, _, _, _ => by
      simp only [insert, lookup_mkBranch_true, lookup]
  | _ + 1, .empty, .cons true _, .cons false _, _, _, _ => by
      simp only [insert, lookup_mkBranch_false, lookup]
  | _ + 1, .empty, .cons true r1, .cons true r2, v, w, hne => by
      simp only [insert, lookup_mkBranch_true]
      exact lookup_insert_other .empty v w (fun h => hne (by rw [h]))
  | _ + 1, .branch l _, .cons false r1, .cons false r2, v, w, hne => by
      simp only [insert, lookup_mkBranch_false, lookup]
      exact lookup_insert_other l v w (fun h => hne (by rw [h]))
  | _ + 1, .branch _ _, .cons false _, .cons true _, _, _, _ => by
      simp only [insert, lookup_mkBranch_true, lookup]
  | _ + 1, .branch _ _, .cons true _, .cons false _, _, _, _ => by
      simp only [insert, lookup_mkBranch_false, lookup]
  | _ + 1, .branch _ r, .cons true r1, .cons true r2, v, w, hne => by
      simp only [insert, lookup_mkBranch_true, lookup]
      exact lookup_insert_other r v w (fun h => hne (by rw [h]))

private theorem mkBranch_eq_branch_left {V : Type} {d : Nat} {l r : Smt V d}
    (hl : l ≠ .empty) : mkBranch l r = .branch l r := by
  cases l with
  | empty => exact absurd rfl hl
  | leaf _ _ => cases r <;> rfl
  | branch _ _ => cases r <;> rfl

private theorem mkBranch_eq_branch_right {V : Type} {d : Nat} {l r : Smt V d}
    (hr : r ≠ .empty) : mkBranch l r = .branch l r := by
  cases r with
  | empty => exact absurd rfl hr
  | leaf _ _ => cases l <;> rfl
  | branch _ _ => cases l <;> rfl

/-- Commutativity of insertion for distinct keys (unconditional on `t`). -/
theorem insert_comm {V : Type} : ∀ {d : Nat} (t : Smt V d)
    {k1 k2 : BitKey d} (v1 : V) (w1 : Nat) (v2 : V) (w2 : Nat),
    k1 ≠ k2 →
    insert (insert t k1 v1 w1) k2 v2 w2 = insert (insert t k2 v2 w2) k1 v1 w1
  | 0, _, .nil, .nil, _, _, _, _, hne => absurd rfl hne
  | _ + 1, .empty, .cons false r1, .cons false r2, v1, w1, v2, w2, hne => by
      have hne' : r1 ≠ r2 := fun h => hne (by rw [h])
      simp only [insert, mkBranch_eq_branch_left (insert_ne_empty _ _ _ _)]
      rw [insert_comm .empty v1 w1 v2 w2 hne']
  | _ + 1, .empty, .cons false r1, .cons true r2, v1, w1, v2, w2, _ => by
      simp only [insert,
        mkBranch_eq_branch_left (insert_ne_empty _ _ _ _),
        mkBranch_eq_branch_right (insert_ne_empty _ _ _ _)]
  | _ + 1, .empty, .cons true r1, .cons false r2, v1, w1, v2, w2, _ => by
      simp only [insert,
        mkBranch_eq_branch_left (insert_ne_empty _ _ _ _),
        mkBranch_eq_branch_right (insert_ne_empty _ _ _ _)]
  | _ + 1, .empty, .cons true r1, .cons true r2, v1, w1, v2, w2, hne => by
      have hne' : r1 ≠ r2 := fun h => hne (by rw [h])
      simp only [insert, mkBranch_eq_branch_right (insert_ne_empty _ _ _ _)]
      rw [insert_comm .empty v1 w1 v2 w2 hne']
  | _ + 1, .branch l r, .cons false r1, .cons false r2, v1, w1, v2, w2, hne => by
      have hne' : r1 ≠ r2 := fun h => hne (by rw [h])
      simp only [insert, mkBranch_eq_branch_left (insert_ne_empty _ _ _ _)]
      rw [insert_comm l v1 w1 v2 w2 hne']
  | _ + 1, .branch l r, .cons false r1, .cons true r2, v1, w1, v2, w2, _ => by
      simp only [insert,
        mkBranch_eq_branch_left (insert_ne_empty _ _ _ _),
        mkBranch_eq_branch_right (insert_ne_empty _ _ _ _)]
  | _ + 1, .branch l r, .cons true r1, .cons false r2, v1, w1, v2, w2, _ => by
      simp only [insert,
        mkBranch_eq_branch_left (insert_ne_empty _ _ _ _),
        mkBranch_eq_branch_right (insert_ne_empty _ _ _ _)]
  | _ + 1, .branch l r, .cons true r1, .cons true r2, v1, w1, v2, w2, hne => by
      have hne' : r1 ≠ r2 := fun h => hne (by rw [h])
      simp only [insert, mkBranch_eq_branch_right (insert_ne_empty _ _ _ _)]
      rw [insert_comm r v1 w1 v2 w2 hne']

/-- Total Merkle sum weight (byte mass) of all leaves in `t`. -/
def sumWeight {V : Type} : {d : Nat} → Smt V d → Nat
  | _, .empty => 0
  | 0, .leaf _ w => w
  | _ + 1, .branch l r => sumWeight l + sumWeight r

theorem sumWeight_mkBranch {V : Type} {d : Nat} (l r : Smt V d) :
    sumWeight (mkBranch l r) = sumWeight l + sumWeight r := by
  cases l <;> cases r <;> rfl

/-- Cryptographic MS-SMT root hash committing to tree structure, leaf values, and subtree sums. -/
def rootHash {V Digest : Type} (H : HashSpec V Digest) : {d : Nat} → Smt V d → Digest
  | d, .empty => H.emptyHash d
  | 0, .leaf v w => H.leafHash v w
  | _ + 1, .branch l r => H.branchHash (rootHash H l) (rootHash H r) (sumWeight l + sumWeight r)

theorem rootHash_mkBranch {V Digest : Type} (H : HashSpec V Digest) {d : Nat} (l r : Smt V d) :
    rootHash H (mkBranch l r) =
      H.branchHash (rootHash H l) (rootHash H r) (sumWeight l + sumWeight r) := by
  cases l <;> cases r
  · exact H.emptyHash_succ d
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-- Single-pass computation of `(rootHash H t, sumWeight t)` linear in tree size. -/
def rootHashWeight {V Digest : Type} (H : HashSpec V Digest) : {d : Nat} → Smt V d → Digest × Nat
  | d, .empty => (H.emptyHash d, 0)
  | 0, .leaf v w => (H.leafHash v w, w)
  | _ + 1, .branch l r =>
      let (hl, wl) := rootHashWeight H l
      let (hr, wr) := rootHashWeight H r
      (H.branchHash hl hr (wl + wr), wl + wr)

theorem rootHashWeight_eq {V Digest : Type} (H : HashSpec V Digest) :
    ∀ {d : Nat} (t : Smt V d), rootHashWeight H t = (rootHash H t, sumWeight t)
  | _, .empty => rfl
  | 0, .leaf _ _ => rfl
  | _ + 1, .branch l r => by
      simp only [rootHashWeight, rootHashWeight_eq H l, rootHashWeight_eq H r, rootHash, sumWeight]

/-! ## 5. Batch Construction and Sequencing Independence -/

/-- Predicate asserting that all keys in an entry list are pairwise distinct. -/
def DistinctKeys {V : Type} {d : Nat} (xs : List (BitKey d × V × Nat)) : Prop :=
  (xs.map Prod.fst).Nodup

/-- Insert a list of `(key, value, weight)` entries into an existing MS-SMT. -/
def insertAll {V : Type} {d : Nat} (t : Smt V d) (xs : List (BitKey d × V × Nat)) : Smt V d :=
  xs.foldl (fun acc e => insert acc e.1 e.2.1 e.2.2) t

/-- Build an MS-SMT from a list of `(key, value, weight)` entries. -/
def buildSmt {V : Type} {d : Nat} (xs : List (BitKey d × V × Nat)) : Smt V d :=
  insertAll .empty xs

theorem insertAll_nil {V : Type} {d : Nat} (t : Smt V d) :
    insertAll t [] = t := rfl

theorem insertAll_cons {V : Type} {d : Nat} (t : Smt V d) (x : BitKey d × V × Nat)
    (xs : List (BitKey d × V × Nat)) :
    insertAll t (x :: xs) = insertAll (insert t x.1 x.2.1 x.2.2) xs := rfl

theorem insertAll_append {V : Type} {d : Nat} (t : Smt V d)
    (xs ys : List (BitKey d × V × Nat)) :
    insertAll t (xs ++ ys) = insertAll (insertAll t xs) ys := by
  simp [insertAll, List.foldl_append]

theorem insertAll_canonical {V : Type} {d : Nat} :
    ∀ (xs : List (BitKey d × V × Nat)) {t : Smt V d}, Canonical t → Canonical (insertAll t xs)
  | [], _, hc => hc
  | x :: xs, _, hc => insertAll_canonical xs (insert_canonical hc x.1 x.2.1 x.2.2)

theorem buildSmt_canonical {V : Type} {d : Nat} (xs : List (BitKey d × V × Nat)) :
    Canonical (buildSmt xs) :=
  insertAll_canonical xs Canonical.empty

theorem lookup_insertAll_not_mem {V : Type} {d : Nat} :
    ∀ (xs : List (BitKey d × V × Nat)) (t : Smt V d) (k : BitKey d),
      k ∉ xs.map Prod.fst → lookup (insertAll t xs) k = lookup t k
  | [], _, _, _ => rfl
  | x :: xs, t, k, hnot => by
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      rw [insertAll_cons, lookup_insertAll_not_mem xs _ k hnot.2]
      exact lookup_insert_other t x.2.1 x.2.2 (Ne.symm hnot.1)

theorem lookup_buildSmt_not_mem {V : Type} {d : Nat} (xs : List (BitKey d × V × Nat))
    (k : BitKey d) (hnot : k ∉ xs.map Prod.fst) :
    lookup (buildSmt xs) k = none := by
  rw [buildSmt, lookup_insertAll_not_mem xs .empty k hnot]
  rfl

theorem lookup_buildSmt_mem {V : Type} {d : Nat} :
    ∀ {xs : List (BitKey d × V × Nat)}, DistinctKeys xs → ∀ {k : BitKey d} {v : V} {w : Nat},
      (k, v, w) ∈ xs → lookup (buildSmt xs) k = some (v, w)
  | [], _, _, _, _, hmem => by cases hmem
  | (k0, v0, w0) :: xs, hdist, k, v, w, hmem => by
      have hnodup : k0 ∉ xs.map Prod.fst ∧ (xs.map Prod.fst).Nodup := by
        simpa [DistinctKeys] using hdist
      simp only [List.mem_cons] at hmem
      rcases hmem with heq | htail
      · cases heq
        rw [buildSmt, insertAll_cons, lookup_insertAll_not_mem xs _ k0 hnodup.1]
        exact lookup_insert_same .empty k0 v0 w0
      · have hstep : ∀ (t : Smt V d) (ys : List (BitKey d × V × Nat)),
            (ys.map Prod.fst).Nodup → (k, v, w) ∈ ys →
            lookup (insertAll t ys) k = some (v, w) := by
          intro t ys
          induction ys generalizing t with
          | nil => intro _ hm; cases hm
          | cons y ys ih =>
              intro hnd hm
              simp only [List.map_cons, List.nodup_cons] at hnd
              simp only [List.mem_cons] at hm
              rcases hm with heq | hyt
              · cases heq
                rw [insertAll_cons, lookup_insertAll_not_mem ys _ k hnd.1]
                exact lookup_insert_same t k v w
              · rw [insertAll_cons]
                exact ih (insert t y.1 y.2.1 y.2.2) hnd.2 hyt
        rw [buildSmt, insertAll_cons]
        exact hstep (insert .empty k0 v0 w0) xs hnodup.2 htail

theorem insertAll_perm_invariant {V : Type} {d : Nat} {xs ys : List (BitKey d × V × Nat)}
    (hperm : xs.Perm ys) (hdist : DistinctKeys xs) (t : Smt V d) :
    insertAll t xs = insertAll t ys := by
  induction hperm generalizing t with
  | nil => rfl
  | cons x _ ih =>
      exact ih (by simp only [DistinctKeys, List.map_cons, List.nodup_cons] at hdist; exact hdist.2)
               (insert t x.1 x.2.1 x.2.2)
  | swap x y l =>
      simp only [DistinctKeys, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hdist
      have hne : y.1 ≠ x.1 := hdist.1.1
      simp only [insertAll_cons]
      rw [insert_comm t y.2.1 y.2.2 x.2.1 x.2.2 hne]
  | trans h1 _ ih1 ih2 =>
      have hdist2 := (h1.map Prod.fst).nodup_iff.mp hdist
      rw [ih1 hdist t, ih2 hdist2 t]

/-- Sequencing independence: building an MS-SMT from any permutation of distinct keys yields the identical tree. -/
theorem buildSmt_perm_invariant {V : Type} {d : Nat} {xs ys : List (BitKey d × V × Nat)}
    (hperm : xs.Perm ys) (hdist : DistinctKeys xs) :
    buildSmt xs = buildSmt ys :=
  insertAll_perm_invariant hperm hdist .empty

/-- Sequencing independence of the cryptographic root hash. -/
theorem rootHash_buildSmt_perm_invariant {V Digest : Type} (H : HashSpec V Digest)
    {d : Nat} {xs ys : List (BitKey d × V × Nat)}
    (hperm : xs.Perm ys) (hdist : DistinctKeys xs) :
    rootHash H (buildSmt xs) = rootHash H (buildSmt ys) :=
  congrArg (rootHash H) (buildSmt_perm_invariant hperm hdist)

/-- Sequencing independence of the total Merkle sum weight. -/
theorem sumWeight_buildSmt_perm_invariant {V : Type}
    {d : Nat} {xs ys : List (BitKey d × V × Nat)}
    (hperm : xs.Perm ys) (hdist : DistinctKeys xs) :
    sumWeight (buildSmt xs) = sumWeight (buildSmt ys) :=
  congrArg sumWeight (buildSmt_perm_invariant hperm hdist)

/-! ## 6. Opportunistic Distributed Merge (`merge`) and Abelian Monoid Laws -/

/-- Two MS-SMTs are disjoint if no key is present in both. -/
def Disjoint {V : Type} {d : Nat} (t1 t2 : Smt V d) : Prop :=
  ∀ k : BitKey d, lookup t1 k = none ∨ lookup t2 k = none

theorem Disjoint.symm {V : Type} {d : Nat} {t1 t2 : Smt V d} (h : Disjoint t1 t2) :
    Disjoint t2 t1 := fun k => (h k).symm

theorem Disjoint.empty_left {V : Type} {d : Nat} (t : Smt V d) : Disjoint .empty t :=
  fun _ => Or.inl rfl

theorem Disjoint.empty_right {V : Type} {d : Nat} (t : Smt V d) : Disjoint t .empty :=
  fun _ => Or.inr rfl

/-- Merge two MS-SMTs (left-biased on key overlap; symmetric on disjoint subtrees). -/
def merge {V : Type} : {d : Nat} → Smt V d → Smt V d → Smt V d
  | _, .empty, t2 => t2
  | _, t1, .empty => t1
  | 0, .leaf v1 w1, .leaf _ _ => .leaf v1 w1
  | _ + 1, .branch l1 r1, .branch l2 r2 => mkBranch (merge l1 l2) (merge r1 r2)

theorem merge_empty_left {V : Type} {d : Nat} (t : Smt V d) : merge .empty t = t := rfl

theorem merge_empty_right {V : Type} {d : Nat} (t : Smt V d) : merge t .empty = t := by
  cases t <;> rfl

theorem merge_canonical {V : Type} : ∀ {d : Nat} {t1 t2 : Smt V d},
    Canonical t1 → Canonical t2 → Canonical (merge t1 t2)
  | _, .empty, _, _, hc2 => hc2
  | _, _, .empty, hc1, _ => by rw [merge_empty_right]; exact hc1
  | 0, .leaf v1 w1, .leaf _ _, _, _ => Canonical.leaf v1 w1
  | _ + 1, .branch _ _, .branch _ _, hc1, hc2 => by
      cases hc1 with
      | branch hl1 hr1 _ =>
        cases hc2 with
        | branch hl2 hr2 _ =>
          exact mkBranch_canonical (merge_canonical hl1 hl2) (merge_canonical hr1 hr2)

theorem lookup_merge {V : Type} : ∀ {d : Nat} (t1 t2 : Smt V d) (k : BitKey d),
    lookup (merge t1 t2) k = (lookup t1 k).or (lookup t2 k)
  | _, .empty, _, _ => rfl
  | _, t1, .empty, k => by
      rw [merge_empty_right, lookup_empty]
      cases lookup t1 k <;> rfl
  | 0, .leaf _ _, .leaf _ _, .nil => rfl
  | _ + 1, .branch l1 r1, .branch l2 r2, .cons false rest => by
      simp only [merge, lookup_mkBranch_false, lookup]
      exact lookup_merge l1 l2 rest
  | _ + 1, .branch l1 r1, .branch l2 r2, .cons true rest => by
      simp only [merge, lookup_mkBranch_true, lookup]
      exact lookup_merge r1 r2 rest

theorem disjoint_merge_left {V : Type} {d : Nat} {t1 t2 t3 : Smt V d}
    (h13 : Disjoint t1 t3) (h23 : Disjoint t2 t3) : Disjoint (merge t1 t2) t3 := by
  intro k
  rw [lookup_merge]
  rcases h13 k with h1 | h3
  · rcases h23 k with h2 | h3'
    · left; rw [h1, h2]; rfl
    · exact Or.inr h3'
  · exact Or.inr h3

theorem disjoint_merge_right {V : Type} {d : Nat} {t1 t2 t3 : Smt V d}
    (h12 : Disjoint t1 t2) (h13 : Disjoint t1 t3) : Disjoint t1 (merge t2 t3) :=
  (disjoint_merge_left h12.symm h13.symm).symm

/-- Commutativity of `merge` on disjoint MS-SMTs. -/
theorem merge_comm {V : Type} : ∀ {d : Nat} {t1 t2 : Smt V d},
    Disjoint t1 t2 → merge t1 t2 = merge t2 t1
  | _, .empty, t2, _ => by rw [merge_empty_left, merge_empty_right]
  | _, t1, .empty, _ => by rw [merge_empty_left, merge_empty_right]
  | 0, .leaf _ _, .leaf _ _, h => by
      rcases h .nil with h1 | h2
      · simp [lookup] at h1
      · simp [lookup] at h2
  | _ + 1, .branch l1 r1, .branch l2 r2, h => by
      have hl : Disjoint l1 l2 := fun k => h (.cons false k)
      have hr : Disjoint r1 r2 := fun k => h (.cons true k)
      simp only [merge, merge_comm hl, merge_comm hr]

/-- Associativity of `merge` on canonical MS-SMTs. -/
theorem merge_assoc {V : Type} {d : Nat} {t1 t2 t3 : Smt V d}
    (hc1 : Canonical t1) (hc2 : Canonical t2) (hc3 : Canonical t3) :
    merge (merge t1 t2) t3 = merge t1 (merge t2 t3) := by
  apply smt_ext (merge_canonical (merge_canonical hc1 hc2) hc3)
                (merge_canonical hc1 (merge_canonical hc2 hc3))
  intro k
  simp only [lookup_merge]
  cases lookup t1 k <;> cases lookup t2 k <;> cases lookup t3 k <;> rfl

/-- Conservation of byte mass: merging disjoint MS-SMTs sums their weights exactly. -/
theorem sumWeight_merge {V : Type} : ∀ {d : Nat} {t1 t2 : Smt V d},
    Disjoint t1 t2 → sumWeight (merge t1 t2) = sumWeight t1 + sumWeight t2
  | _, .empty, t2, _ => by simp [merge, sumWeight]
  | _, t1, .empty, _ => by rw [merge_empty_right]; simp [sumWeight]
  | 0, .leaf _ _, .leaf _ _, h => by
      rcases h .nil with h1 | h2
      · simp [lookup] at h1
      · simp [lookup] at h2
  | _ + 1, .branch l1 r1, .branch l2 r2, h => by
      have hl : Disjoint l1 l2 := fun k => h (.cons false k)
      have hr : Disjoint r1 r2 := fun k => h (.cons true k)
      simp only [merge, sumWeight_mkBranch, sumWeight, sumWeight_merge hl, sumWeight_merge hr]
      omega

theorem disjoint_buildSmt_of_disjointKeys {V : Type} {d : Nat}
    {xs ys : List (BitKey d × V × Nat)}
    (hdisj : ∀ k, k ∈ xs.map Prod.fst → k ∉ ys.map Prod.fst) :
    Disjoint (buildSmt xs) (buildSmt ys) := by
  intro k
  by_cases hmem : k ∈ xs.map Prod.fst
  · exact Or.inr (lookup_buildSmt_not_mem ys k (hdisj k hmem))
  · exact Or.inl (lookup_buildSmt_not_mem xs k hmem)

private theorem lookup_insertAll_eq_of_mem {V : Type} {d : Nat} :
    ∀ (ys : List (BitKey d × V × Nat)) (t1 t2 : Smt V d) (k : BitKey d),
      k ∈ ys.map Prod.fst → lookup (insertAll t1 ys) k = lookup (insertAll t2 ys) k
  | [], _, _, _, hmem => by cases hmem
  | y :: ys, t1, t2, k, hmem => by
      simp only [List.map_cons, List.mem_cons] at hmem
      by_cases htail : k ∈ ys.map Prod.fst
      · simp only [insertAll_cons]
        exact lookup_insertAll_eq_of_mem ys _ _ k htail
      · have heq : k = y.1 := by
          rcases hmem with h | h
          · exact h
          · exact absurd h htail
        subst heq
        rw [insertAll_cons, insertAll_cons,
            lookup_insertAll_not_mem ys _ y.1 htail,
            lookup_insertAll_not_mem ys _ y.1 htail,
            lookup_insert_same, lookup_insert_same]

/--
Opportunistic distributed reduction-tree equivalence:
merging independently built MS-SMTs of key-disjoint shards yields the exact same MS-SMT
as sequentially building the concatenated shard list.
-/
theorem merge_buildSmt_append {V : Type} {d : Nat}
    {xs ys : List (BitKey d × V × Nat)}
    (hdisj : ∀ k, k ∈ xs.map Prod.fst → k ∉ ys.map Prod.fst) :
    merge (buildSmt xs) (buildSmt ys) = buildSmt (xs ++ ys) := by
  apply smt_ext (merge_canonical (buildSmt_canonical xs) (buildSmt_canonical ys))
                (buildSmt_canonical (xs ++ ys))
  intro k
  rw [lookup_merge]
  have hbuild : buildSmt (xs ++ ys) = insertAll (buildSmt xs) ys := by
    simp only [buildSmt, insertAll_append]
  rw [hbuild]
  by_cases hys : k ∈ ys.map Prod.fst
  · have hnotx : k ∉ xs.map Prod.fst := fun hx => hdisj k hx hys
    rw [lookup_buildSmt_not_mem xs k hnotx]
    change lookup (buildSmt ys) k = lookup (insertAll (buildSmt xs) ys) k
    exact lookup_insertAll_eq_of_mem ys .empty (buildSmt xs) k hys
  · rw [lookup_buildSmt_not_mem ys k hys]
    rw [lookup_insertAll_not_mem ys (buildSmt xs) k hys]
    cases lookup (buildSmt xs) k <;> rfl

theorem merge_buildSmt_append_of_distinctKeys {V : Type} {d : Nat}
    {xs ys : List (BitKey d × V × Nat)}
    (hdist : DistinctKeys (xs ++ ys)) :
    merge (buildSmt xs) (buildSmt ys) = buildSmt (xs ++ ys) := by
  apply merge_buildSmt_append
  intro k hkx hky
  have hnodup : (xs.map Prod.fst ++ ys.map Prod.fst).Nodup := by
    simpa [DistinctKeys, List.map_append] using hdist
  have hdisj := (List.nodup_append.mp hnodup).2.2 k hkx k hky
  exact hdisj rfl

/-! ## 7. Bit-Order Traversal (`toSortedList`) and Prefix-Sum Weight (`strictlySmallerSum`) -/

/-- Canonical bit-order in-order traversal of `t`, returning entries sorted by `bitKeyLt`. -/
def toSortedList {V : Type} : {d : Nat} → Smt V d → List (BitKey d × V × Nat)
  | _, .empty => []
  | 0, .leaf v w => [(.nil, v, w)]
  | _ + 1, .branch l r =>
      (toSortedList l).map (fun e => (.cons false e.1, e.2)) ++
      (toSortedList r).map (fun e => (.cons true e.1, e.2))

theorem toSortedList_sorted {V : Type} : ∀ {d : Nat} (t : Smt V d),
    (toSortedList t).Pairwise (fun a b => bitKeyLt a.1 b.1 = true)
  | _, .empty => List.Pairwise.nil
  | 0, .leaf _ _ => List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | _ + 1, .branch l r => by
      simp only [toSortedList]
      rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_map]
        exact (toSortedList_sorted l).imp (fun h => h)
      · rw [List.pairwise_map]
        exact (toSortedList_sorted r).imp (fun h => h)
      · intro a ha b hb
        rcases List.mem_map.mp ha with ⟨a', _, rfl⟩
        rcases List.mem_map.mp hb with ⟨b', _, rfl⟩
        rfl

theorem toSortedList_distinctKeys {V : Type} {d : Nat} (t : Smt V d) :
    DistinctKeys (toSortedList t) := by
  unfold DistinctKeys
  rw [List.Nodup, List.pairwise_map]
  exact (toSortedList_sorted t).imp (fun h => bitKeyLt_ne h)

theorem mem_toSortedList_iff {V : Type} : ∀ {d : Nat} (t : Smt V d)
    (k : BitKey d) (v : V) (w : Nat),
    (k, v, w) ∈ toSortedList t ↔ lookup t k = some (v, w)
  | _, .empty, _, _, _ => by simp [toSortedList, lookup]
  | 0, .leaf v' w', .nil, v, w => by
      simp [toSortedList, lookup]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | _ + 1, .branch l r, .cons false rest, v, w => by
      simp only [toSortedList, List.mem_append, List.mem_map, lookup]
      constructor
      · intro h
        rcases h with ⟨⟨k', v', w'⟩, hmem, heq⟩ | ⟨⟨k', v', w'⟩, _, heq⟩
        · cases heq
          exact (mem_toSortedList_iff l k' v w).mp hmem
        · cases heq
      · intro h
        exact Or.inl ⟨(rest, v, w), (mem_toSortedList_iff l rest v w).mpr h, rfl⟩
  | _ + 1, .branch l r, .cons true rest, v, w => by
      simp only [toSortedList, List.mem_append, List.mem_map, lookup]
      constructor
      · intro h
        rcases h with ⟨⟨k', v', w'⟩, _, heq⟩ | ⟨⟨k', v', w'⟩, hmem, heq⟩
        · cases heq
        · cases heq
          exact (mem_toSortedList_iff r k' v w).mp hmem
      · intro h
        exact Or.inr ⟨(rest, v, w), (mem_toSortedList_iff r rest v w).mpr h, rfl⟩

theorem sumWeight_eq_toSortedList_sum {V : Type} : ∀ {d : Nat} (t : Smt V d),
    sumWeight t = ((toSortedList t).map (fun e => e.2.2)).sum
  | _, .empty => rfl
  | 0, .leaf _ w => by simp [sumWeight, toSortedList]
  | _ + 1, .branch l r => by
      simp only [sumWeight, toSortedList, List.map_append, List.sum_append, List.map_map]
      rw [sumWeight_eq_toSortedList_sum l, sumWeight_eq_toSortedList_sum r]
      rfl

private theorem nodup_of_map {α β : Type} (f : α → β) {xs : List α}
    (h : (xs.map f).Nodup) : xs.Nodup := by
  rw [List.Nodup, List.pairwise_map] at h
  exact h.imp (fun hne heq => hne (congrArg f heq))

theorem toSortedList_buildSmt_perm {V : Type} {d : Nat} {xs : List (BitKey d × V × Nat)}
    (hdist : DistinctKeys xs) :
    (toSortedList (buildSmt xs)).Perm xs := by
  have hnodupL : (toSortedList (buildSmt xs)).Nodup :=
    nodup_of_map Prod.fst (toSortedList_distinctKeys (buildSmt xs))
  have hnodupR : xs.Nodup := nodup_of_map Prod.fst hdist
  rw [List.perm_ext_iff_of_nodup hnodupL hnodupR]
  intro ⟨k, v, w⟩
  rw [mem_toSortedList_iff]
  constructor
  · intro hlook
    by_cases hmemK : k ∈ xs.map Prod.fst
    · rcases List.mem_map.mp hmemK with ⟨⟨k', v', w'⟩, hmem', heqK⟩
      dsimp at heqK
      subst heqK
      have hlook' := lookup_buildSmt_mem hdist hmem'
      rw [hlook] at hlook'
      injection hlook' with hp
      injection hp with hv hw
      subst hv; subst hw
      exact hmem'
    · rw [lookup_buildSmt_not_mem xs k hmemK] at hlook
      cases hlook
  · intro hmem
    exact lookup_buildSmt_mem hdist hmem

/-- Exact sum of weights of all leaves in `t` with key strictly smaller than `k`. -/
def strictlySmallerSum {V : Type} {d : Nat} (t : Smt V d) (k : BitKey d) : Nat :=
  (((toSortedList t).filter (fun e => bitKeyLt e.1 k)).map (fun e => e.2.2)).sum

private theorem filter_map_eq_map_filter {α β : Type} (f : α → β) (p : β → Bool) (xs : List α) :
    (xs.map f).filter p = (xs.filter (fun a => p (f a))).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.filter_cons]
      cases p (f x) <;> simp [ih]

private theorem filter_true_all {α : Type} (xs : List α) :
    xs.filter (fun _ => true) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem filter_false_all {α : Type} (xs : List α) :
    xs.filter (fun _ => false) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem strictlySmallerSum_empty {V : Type} {d : Nat} (k : BitKey d) :
    strictlySmallerSum (.empty : Smt V d) k = 0 := rfl

theorem strictlySmallerSum_leaf {V : Type} (v : V) (w : Nat) :
    strictlySmallerSum (.leaf v w) .nil = 0 := rfl

theorem strictlySmallerSum_branch_false {V : Type} {d : Nat} (l r : Smt V d) (rest : BitKey d) :
    strictlySmallerSum (.branch l r) (.cons false rest) = strictlySmallerSum l rest := by
  unfold strictlySmallerSum
  simp only [toSortedList, List.filter_append, filter_map_eq_map_filter]
  have hl : (fun a : BitKey d × V × Nat => bitKeyLt (.cons false a.1) (.cons false rest)) =
      (fun a : BitKey d × V × Nat => bitKeyLt a.1 rest) := rfl
  have hr : (fun a : BitKey d × V × Nat => bitKeyLt (.cons true a.1) (.cons false rest)) =
      (fun _ : BitKey d × V × Nat => false) := rfl
  rw [hl, hr, filter_false_all]
  simp [List.map_map]
  rfl

theorem strictlySmallerSum_branch_true {V : Type} {d : Nat} (l r : Smt V d) (rest : BitKey d) :
    strictlySmallerSum (.branch l r) (.cons true rest) =
      sumWeight l + strictlySmallerSum r rest := by
  unfold strictlySmallerSum
  simp only [toSortedList, List.filter_append, filter_map_eq_map_filter]
  have hl : (fun a : BitKey d × V × Nat => bitKeyLt (.cons false a.1) (.cons true rest)) =
      (fun _ : BitKey d × V × Nat => true) := rfl
  have hr : (fun a : BitKey d × V × Nat => bitKeyLt (.cons true a.1) (.cons true rest)) =
      (fun a : BitKey d × V × Nat => bitKeyLt a.1 rest) := rfl
  rw [hl, hr, filter_true_all]
  simp only [List.map_append, List.sum_append, List.map_map]
  rw [sumWeight_eq_toSortedList_sum l]
  rfl

/-! ## 8. Inclusion/Non-Inclusion Proofs and Exact Byte-Offset Extraction -/

/-- Depth-indexed MS-SMT proof storing `(sibHash, sibWeight)` from root down to leaf. -/
inductive SmtProof (Digest : Type) : Nat → Type where
  | nil  : SmtProof Digest 0
  | cons : (sibHash : Digest) → (sibWeight : Nat) → SmtProof Digest d → SmtProof Digest (d + 1)
  deriving Repr

/-- Extract an inclusion or non-inclusion proof for key `k` from tree `t`. -/
def extractProof {V Digest : Type} (H : HashSpec V Digest) :
    {d : Nat} → Smt V d → BitKey d → SmtProof Digest d
  | 0, _, .nil => .nil
  | d + 1, .empty, .cons _ rest =>
      .cons (H.emptyHash d) 0 (extractProof H (.empty : Smt V d) rest)
  | _ + 1, .branch l r, .cons false rest =>
      .cons (rootHash H r) (sumWeight r) (extractProof H l rest)
  | _ + 1, .branch l r, .cons true rest =>
      .cons (rootHash H l) (sumWeight l) (extractProof H r rest)

/-- Verify a proof from a leaf `(leafDigest, leafWeight)` up to `(rootDigest, totalWeight)`. -/
def verifyProof {V Digest : Type} (H : HashSpec V Digest)
    (leafDigest : Digest) (leafWeight : Nat) :
    {d : Nat} → BitKey d → SmtProof Digest d → Digest × Nat
  | 0, .nil, .nil => (leafDigest, leafWeight)
  | _ + 1, .cons false rest, .cons sibHash sibWeight restProof =>
      let (childHash, childWeight) := verifyProof H leafDigest leafWeight rest restProof
      (H.branchHash childHash sibHash (childWeight + sibWeight), childWeight + sibWeight)
  | _ + 1, .cons true rest, .cons sibHash sibWeight restProof =>
      let (childHash, childWeight) := verifyProof H leafDigest leafWeight rest restProof
      (H.branchHash sibHash childHash (sibWeight + childWeight), sibWeight + childWeight)

/-- Soundness of MS-SMT inclusion proofs. -/
theorem verifyProof_sound_inclusion {V Digest : Type} (H : HashSpec V Digest) :
    ∀ {d : Nat} (t : Smt V d) (k : BitKey d) (v : V) (w : Nat),
      lookup t k = some (v, w) →
      verifyProof H (H.leafHash v w) w k (extractProof H t k) = (rootHash H t, sumWeight t)
  | 0, .empty, .nil, _, _, h => by simp [lookup] at h
  | 0, .leaf v' w', .nil, v, w, h => by
      simp [lookup] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  | _ + 1, .empty, .cons _ _, _, _, h => by simp [lookup] at h
  | _ + 1, .branch l r, .cons false rest, v, w, h => by
      simp only [extractProof, verifyProof]
      rw [verifyProof_sound_inclusion H l rest v w h]
      rfl
  | _ + 1, .branch l r, .cons true rest, v, w, h => by
      simp only [extractProof, verifyProof]
      rw [verifyProof_sound_inclusion H r rest v w h]
      rfl

/-- Soundness of MS-SMT non-inclusion proofs. -/
theorem verifyProof_sound_non_inclusion {V Digest : Type} (H : HashSpec V Digest) :
    ∀ {d : Nat} (t : Smt V d) (k : BitKey d),
      lookup t k = none →
      verifyProof H (H.emptyHash 0) 0 k (extractProof H t k) = (rootHash H t, sumWeight t)
  | 0, .empty, .nil, _ => rfl
  | 0, .leaf _ _, .nil, h => by simp [lookup] at h
  | d + 1, .empty, .cons false rest, _ => by
      simp only [extractProof, verifyProof]
      rw [verifyProof_sound_non_inclusion H (.empty : Smt V d) rest rfl]
      simp only [rootHash, sumWeight, Nat.add_zero]
      rw [H.emptyHash_succ d]
  | d + 1, .empty, .cons true rest, _ => by
      simp only [extractProof, verifyProof]
      rw [verifyProof_sound_non_inclusion H (.empty : Smt V d) rest rfl]
      simp only [rootHash, sumWeight, Nat.add_zero]
      rw [H.emptyHash_succ d]
  | _ + 1, .branch l r, .cons false rest, h => by
      simp only [extractProof, verifyProof]
      rw [verifyProof_sound_non_inclusion H l rest h]
      rfl
  | _ + 1, .branch l r, .cons true rest, h => by
      simp only [extractProof, verifyProof]
      rw [verifyProof_sound_non_inclusion H r rest h]
      rfl

/-- Sum of left-sibling weights along key `k`'s path (every level where `k`'s bit is `true`). -/
def proofLeftOffset {Digest : Type} : {d : Nat} → BitKey d → SmtProof Digest d → Nat
  | 0, .nil, .nil => 0
  | _ + 1, .cons false rest, .cons _ _ restProof =>
      proofLeftOffset rest restProof
  | _ + 1, .cons true rest, .cons _ sibWeight restProof =>
      sibWeight + proofLeftOffset rest restProof

/--
**Crown Jewel Theorem**:
The left-sibling weight sum computed purely from a key's MS-SMT proof equals the exact sum
of weights of all leaves in the tree with strictly smaller keys.
-/
theorem proofLeftOffset_eq_strictlySmallerSum {V Digest : Type} (H : HashSpec V Digest) :
    ∀ {d : Nat} (t : Smt V d) (k : BitKey d),
      proofLeftOffset k (extractProof H t k) = strictlySmallerSum t k
  | 0, .empty, .nil => rfl
  | 0, .leaf _ _, .nil => rfl
  | d + 1, .empty, .cons false rest => by
      simp only [extractProof, proofLeftOffset, strictlySmallerSum_empty]
      rw [proofLeftOffset_eq_strictlySmallerSum H (.empty : Smt V d) rest,
          strictlySmallerSum_empty]
  | d + 1, .empty, .cons true rest => by
      simp only [extractProof, proofLeftOffset, strictlySmallerSum_empty, Nat.zero_add]
      rw [proofLeftOffset_eq_strictlySmallerSum H (.empty : Smt V d) rest,
          strictlySmallerSum_empty]
  | _ + 1, .branch l r, .cons false rest => by
      simp only [extractProof, proofLeftOffset, strictlySmallerSum_branch_false]
      exact proofLeftOffset_eq_strictlySmallerSum H l rest
  | _ + 1, .branch l r, .cons true rest => by
      simp only [extractProof, proofLeftOffset, strictlySmallerSum_branch_true]
      rw [proofLeftOffset_eq_strictlySmallerSum H r rest]

/-- Buffer-bounds safety: for ANY proof `p`, `proofLeftOffset k p + leafWeight ≤ totalWeight`. -/
theorem proofLeftOffset_add_weight_le {V Digest : Type} (H : HashSpec V Digest)
    (leafDigest : Digest) (leafWeight : Nat) :
    ∀ {d : Nat} (k : BitKey d) (p : SmtProof Digest d),
      proofLeftOffset k p + leafWeight ≤ (verifyProof H leafDigest leafWeight k p).2
  | 0, .nil, .nil => by simp [proofLeftOffset, verifyProof]
  | _ + 1, .cons false rest, .cons _ sibW restP => by
      have ih := proofLeftOffset_add_weight_le H leafDigest leafWeight rest restP
      simp only [proofLeftOffset, verifyProof]
      omega
  | _ + 1, .cons true rest, .cons _ sibW restP => by
      have ih := proofLeftOffset_add_weight_le H leafDigest leafWeight rest restP
      simp only [proofLeftOffset, verifyProof]
      omega

/-! ## 9. Collision-Resistant Proof Completeness and Unforgeable Offset Extraction -/

/--
Under a collision-free `HashSpec`, any valid inclusion proof matching `rootHash H t`
forces `lookup t k = some (v, w)`, fixes `p = extractProof H t k`, and forces the
computed total weight to equal `sumWeight t`.
-/
theorem verifyProof_complete_inclusion {V Digest : Type} {H : HashSpec V Digest}
    (hcf : CollisionFree H) :
    ∀ {d : Nat} (t : Smt V d) (k : BitKey d) (v : V) (w : Nat) (p : SmtProof Digest d),
      (verifyProof H (H.leafHash v w) w k p).1 = rootHash H t →
      lookup t k = some (v, w) ∧
      p = extractProof H t k ∧
      (verifyProof H (H.leafHash v w) w k p).2 = sumWeight t
  | 0, .empty, .nil, v, w, .nil, h => by
      exact absurd h (hcf.leaf_ne_empty v w)
  | 0, .leaf v' w', .nil, v, w, .nil, h => by
      have ⟨hv, hw⟩ := hcf.leaf_inj v w v' w' h
      subst hv; subst hw
      exact ⟨rfl, rfl, rfl⟩
  | d + 1, .empty, .cons false rest, v, w, .cons sibH sibW restP, h => by
      simp only [verifyProof, rootHash] at h
      rw [H.emptyHash_succ d] at h
      have ⟨hchild, _, _⟩ := hcf.branch_inj _ _ _ _ _ _ h
      have ⟨hlook, _, _⟩ := verifyProof_complete_inclusion hcf (.empty : Smt V d) rest v w restP hchild
      simp [lookup] at hlook
  | d + 1, .empty, .cons true rest, v, w, .cons sibH sibW restP, h => by
      simp only [verifyProof, rootHash] at h
      rw [H.emptyHash_succ d] at h
      have ⟨_, hchild, _⟩ := hcf.branch_inj _ _ _ _ _ _ h
      have ⟨hlook, _, _⟩ := verifyProof_complete_inclusion hcf (.empty : Smt V d) rest v w restP hchild
      simp [lookup] at hlook
  | _ + 1, .branch l r, .cons false rest, v, w, .cons sibH sibW restP, h => by
      simp only [verifyProof, rootHash] at h
      have ⟨hchild, hsibH, hsum⟩ := hcf.branch_inj _ _ _ _ _ _ h
      have ⟨hlook, hproof, hcw⟩ := verifyProof_complete_inclusion hcf l rest v w restP hchild
      have hsibW : sibW = sumWeight r := by omega
      subst hsibH; subst hsibW; subst hproof
      refine ⟨hlook, rfl, ?_⟩
      simp only [verifyProof, sumWeight]
      omega
  | _ + 1, .branch l r, .cons true rest, v, w, .cons sibH sibW restP, h => by
      simp only [verifyProof, rootHash] at h
      have ⟨hsibH, hchild, hsum⟩ := hcf.branch_inj _ _ _ _ _ _ h
      have ⟨hlook, hproof, hcw⟩ := verifyProof_complete_inclusion hcf r rest v w restP hchild
      have hsibW : sibW = sumWeight l := by omega
      subst hsibH; subst hsibW; subst hproof
      refine ⟨hlook, rfl, ?_⟩
      simp only [verifyProof, sumWeight]
      omega

/--
Under a collision-free `HashSpec`, any untrusted inclusion proof matching `rootHash H t`
yields the exact canonical `strictlySmallerSum t k` byte offset.
-/
theorem verifyProof_complete_offset {V Digest : Type} {H : HashSpec V Digest}
    (hcf : CollisionFree H) {d : Nat} (t : Smt V d) (k : BitKey d) (v : V) (w : Nat)
    (p : SmtProof Digest d)
    (h : (verifyProof H (H.leafHash v w) w k p).1 = rootHash H t) :
    proofLeftOffset k p = strictlySmallerSum t k := by
  have ⟨_, hproof, _⟩ := verifyProof_complete_inclusion hcf t k v w p h
  rw [hproof, proofLeftOffset_eq_strictlySmallerSum H t k]

/--
Under a collision-free `HashSpec`, any valid non-inclusion proof matching `rootHash H t`
forces `lookup t k = none`, `p = extractProof H t k`, and total weight `sumWeight t`.
-/
theorem verifyProof_complete_non_inclusion {V Digest : Type} {H : HashSpec V Digest}
    (hcf : CollisionFree H) :
    ∀ {d : Nat} (t : Smt V d) (k : BitKey d) (p : SmtProof Digest d),
      (verifyProof H (H.emptyHash 0) 0 k p).1 = rootHash H t →
      lookup t k = none ∧
      p = extractProof H t k ∧
      (verifyProof H (H.emptyHash 0) 0 k p).2 = sumWeight t
  | 0, .empty, .nil, .nil, _ => ⟨rfl, rfl, rfl⟩
  | 0, .leaf v w, .nil, .nil, h => by
      exact absurd h.symm (hcf.leaf_ne_empty v w)
  | d + 1, .empty, .cons false rest, .cons sibH sibW restP, h => by
      simp only [verifyProof, rootHash] at h
      rw [H.emptyHash_succ d] at h
      have ⟨hchild, hsibH, hsum⟩ := hcf.branch_inj _ _ _ _ _ _ h
      have ⟨_, hproof, hcw⟩ := verifyProof_complete_non_inclusion hcf (.empty : Smt V d) rest restP hchild
      have hsibW : sibW = 0 := by simp [sumWeight] at hcw; omega
      subst hsibH; subst hsibW; subst hproof
      refine ⟨rfl, rfl, ?_⟩
      simp only [verifyProof, sumWeight]
      simp [sumWeight] at hcw
      omega
  | d + 1, .empty, .cons true rest, .cons sibH sibW restP, h => by
      simp only [verifyProof, rootHash] at h
      rw [H.emptyHash_succ d] at h
      have ⟨hsibH, hchild, hsum⟩ := hcf.branch_inj _ _ _ _ _ _ h
      have ⟨_, hproof, hcw⟩ := verifyProof_complete_non_inclusion hcf (.empty : Smt V d) rest restP hchild
      have hsibW : sibW = 0 := by simp [sumWeight] at hcw; omega
      subst hsibH; subst hsibW; subst hproof
      refine ⟨rfl, rfl, ?_⟩
      simp only [verifyProof, sumWeight]
      simp [sumWeight] at hcw
      omega
  | _ + 1, .branch l r, .cons false rest, .cons sibH sibW restP, h => by
      simp only [verifyProof, rootHash] at h
      have ⟨hchild, hsibH, hsum⟩ := hcf.branch_inj _ _ _ _ _ _ h
      have ⟨hlook, hproof, hcw⟩ := verifyProof_complete_non_inclusion hcf l rest restP hchild
      have hsibW : sibW = sumWeight r := by omega
      subst hsibH; subst hsibW; subst hproof
      refine ⟨hlook, rfl, ?_⟩
      simp only [verifyProof, sumWeight]
      omega
  | _ + 1, .branch l r, .cons true rest, .cons sibH sibW restP, h => by
      simp only [verifyProof, rootHash] at h
      have ⟨hsibH, hchild, hsum⟩ := hcf.branch_inj _ _ _ _ _ _ h
      have ⟨hlook, hproof, hcw⟩ := verifyProof_complete_non_inclusion hcf r rest restP hchild
      have hsibW : sibW = sumWeight l := by omega
      subst hsibH; subst hsibW; subst hproof
      refine ⟨hlook, rfl, ?_⟩
      simp only [verifyProof, sumWeight]
      omega

/-! ## 10. Full-Tree Cryptographic Tamper Resistance and `CollisionFree` Non-Vacuity Witness -/

/--
**Full-Tree Non-Equivocation / Root-Hash Injectivity**:
Under a collision-free `HashSpec`, two canonical MS-SMTs with identical `rootHash` must be
structurally identical and carry identical total Merkle sum weight.
-/
theorem rootHash_injective {V Digest : Type} {H : HashSpec V Digest}
    (hcf : CollisionFree H) :
    ∀ {d : Nat} {t1 t2 : Smt V d},
      Canonical t1 → Canonical t2 →
      rootHash H t1 = rootHash H t2 →
      t1 = t2 ∧ sumWeight t1 = sumWeight t2
  | 0, .empty, .empty, _, _, _ => ⟨rfl, rfl⟩
  | 0, .empty, .leaf v w, _, _, h =>
      absurd h.symm (hcf.leaf_ne_empty v w)
  | 0, .leaf v w, .empty, _, _, h =>
      absurd h (hcf.leaf_ne_empty v w)
  | 0, .leaf v1 w1, .leaf v2 w2, _, _, h => by
      have ⟨hv, hw⟩ := hcf.leaf_inj v1 w1 v2 w2 h
      subst hv; subst hw
      exact ⟨rfl, rfl⟩
  | _ + 1, .empty, .empty, _, _, _ => ⟨rfl, rfl⟩
  | d + 1, .empty, .branch l2 r2, _, hc2, h => by
      cases hc2 with
      | branch hl2 hr2 hne2 =>
        simp only [rootHash] at h
        rw [H.emptyHash_succ d] at h
        have ⟨hL, hR, _⟩ := hcf.branch_inj _ _ _ _ _ _ h
        have ⟨heqL, _⟩ := rootHash_injective hcf Canonical.empty hl2 hL
        have ⟨heqR, _⟩ := rootHash_injective hcf Canonical.empty hr2 hR
        exact absurd ⟨heqL.symm, heqR.symm⟩ hne2
  | d + 1, .branch l1 r1, .empty, hc1, _, h => by
      cases hc1 with
      | branch hl1 hr1 hne1 =>
        simp only [rootHash] at h
        rw [H.emptyHash_succ d] at h
        have ⟨hL, hR, _⟩ := hcf.branch_inj _ _ _ _ _ _ h
        have ⟨heqL, _⟩ := rootHash_injective hcf hl1 Canonical.empty hL
        have ⟨heqR, _⟩ := rootHash_injective hcf hr1 Canonical.empty hR
        exact absurd ⟨heqL, heqR⟩ hne1
  | _ + 1, .branch l1 r1, .branch l2 r2, hc1, hc2, h => by
      cases hc1 with
      | branch hl1 hr1 _ =>
        cases hc2 with
        | branch hl2 hr2 _ =>
          simp only [rootHash] at h
          have ⟨hL, hR, _⟩ := hcf.branch_inj _ _ _ _ _ _ h
          have ⟨heqL, _⟩ := rootHash_injective hcf hl1 hl2 hL
          have ⟨heqR, _⟩ := rootHash_injective hcf hr1 hr2 hR
          subst heqL; subst heqR
          exact ⟨rfl, rfl⟩

/--
**Tamper-Evident Mutation Theorem**:
Under a collision-free `HashSpec`, mutating any existing leaf's value or weight in a canonical
MS-SMT strictly changes `rootHash`.
-/
theorem rootHash_tamper_evident {V Digest : Type} {H : HashSpec V Digest}
    (hcf : CollisionFree H) {d : Nat} {t : Smt V d} (hc : Canonical t)
    {k : BitKey d} {v v' : V} {w w' : Nat}
    (hlook : lookup t k = some (v, w))
    (hdiff : v' ≠ v ∨ w' ≠ w) :
    rootHash H (insert t k v' w') ≠ rootHash H t := by
  intro heq
  have ⟨htEq, _⟩ := rootHash_injective hcf (insert_canonical hc k v' w') hc heq
  have hlk := congrArg (fun tree => lookup tree k) htEq
  rw [lookup_insert_same, hlook] at hlk
  injection hlk with hpair
  injection hpair with hv hw
  rcases hdiff with hnv | hnw
  · exact hnv hv
  · exact hnw hw

/--
Under a collision-free `HashSpec`, inserting a leaf at any previously absent key in a canonical
MS-SMT strictly changes `rootHash`.
-/
theorem rootHash_insert_absent_ne {V Digest : Type} {H : HashSpec V Digest}
    (hcf : CollisionFree H) {d : Nat} {t : Smt V d} (hc : Canonical t)
    {k : BitKey d} (v : V) (w : Nat)
    (habs : lookup t k = none) :
    rootHash H (insert t k v w) ≠ rootHash H t := by
  intro heq
  have ⟨htEq, _⟩ := rootHash_injective hcf (insert_canonical hc k v w) hc heq
  have hlk := congrArg (fun tree => lookup tree k) htEq
  rw [lookup_insert_same, habs] at hlk
  cases hlk

/-- Free symbolic digest algebra witnessing that `CollisionFree` is non-vacuous. -/
inductive SymDigest (V : Type) : Type where
  | emptyLeaf : SymDigest V
  | leaf      : V → Nat → SymDigest V
  | branch    : SymDigest V → SymDigest V → Nat → SymDigest V
  deriving Repr

/-- Free symbolic `HashSpec` instantiated over `SymDigest V`. -/
def symHashSpec (V : Type) : HashSpec V (SymDigest V) :=
  HashSpec.fromEmptyLeaf .emptyLeaf .leaf .branch

/-- Constructive witness that `symHashSpec V` satisfies `CollisionFree` (non-vacuity). -/
theorem symHashSpec_collisionFree (V : Type) : CollisionFree (symHashSpec V) where
  branch_inj := fun _ _ _ _ _ _ h => by
    injection h with hl hr hw
    exact ⟨hl, hr, hw⟩
  leaf_inj := fun _ _ _ _ h => by
    injection h with hv hw
    exact ⟨hv, hw⟩
  leaf_ne_empty := fun _ _ h => by
    cases h

end NarDistributed.MsSmt
