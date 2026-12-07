-- SPDX-License-Identifier: MIT
/-!
# Nix Archive (`nix-archive-1`) Byte-Level Formal Specification

Pure Lean 4.36.0 (`Init`/`Std` only, zero external dependencies, complete
machine-checked kernel proofs) formalization of the official Nix Archive (`nix-archive-1`)
wire format as specified in `doc/manual/source/protocols/nix-archive/index.md`.
-/

namespace NarDistributed

/-! ## Padding, 64-bit Little-Endian Integers, and Length-Prefixed Strings -/

/-- Number of zero-padding bytes required to align a byte length `n` to an 8-byte boundary. -/
def padLen (n : Nat) : Nat := (8 - (n % 8)) % 8

theorem padLen_lt (n : Nat) : padLen n < 8 := by
  unfold padLen
  omega

theorem add_padLen_mod_eight (n : Nat) : (n + padLen n) % 8 = 0 := by
  unfold padLen
  omega

theorem padLen_eq_zero_iff (n : Nat) : padLen n = 0 ↔ n % 8 = 0 := by
  unfold padLen
  omega

/-- 8-byte unsigned little-endian encoding of a natural number (`int(n)` in `nix-archive-1`). -/
def u64le (n : Nat) : List UInt8 :=
  [ UInt8.ofNat (n % 256),
    UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat ((n / 65536) % 256),
    UInt8.ofNat ((n / 16777216) % 256),
    UInt8.ofNat ((n / 4294967296) % 256),
    UInt8.ofNat ((n / 1099511627776) % 256),
    UInt8.ofNat ((n / 281474976710656) % 256),
    UInt8.ofNat ((n / 72057594037927936) % 256) ]

@[simp]
theorem u64le_length (n : Nat) : (u64le n).length = 8 := rfl

private theorem uint8_ofNat_mod256_eq {x y : Nat}
    (h : UInt8.ofNat (x % 256) = UInt8.ofNat (y % 256)) : x % 256 = y % 256 := by
  have h1 := congrArg UInt8.toNat h
  simp at h1
  exact h1

theorem u64le_injective {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : u64le a = u64le b) : a = b := by
  unfold u64le at h
  simp only [List.cons.injEq, and_true] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have e0 := uint8_ofNat_mod256_eq h0
  have e1 := uint8_ofNat_mod256_eq h1
  have e2 := uint8_ofNat_mod256_eq h2
  have e3 := uint8_ofNat_mod256_eq h3
  have e4 := uint8_ofNat_mod256_eq h4
  have e5 := uint8_ofNat_mod256_eq h5
  have e6 := uint8_ofNat_mod256_eq h6
  have e7 := uint8_ofNat_mod256_eq h7
  omega

/-- Length-prefixed, 8-byte zero-padded NAR string (`str(s)` in `nix-archive-1`). -/
def narStr (bs : List UInt8) : List UInt8 :=
  u64le bs.length ++ bs ++ List.replicate (padLen bs.length) 0

theorem narStr_length (bs : List UInt8) :
    (narStr bs).length = 8 + bs.length + padLen bs.length := by
  simp [narStr, u64le_length]
  omega

theorem narStr_length_mod_eight (bs : List UInt8) : (narStr bs).length % 8 = 0 := by
  rw [narStr_length]
  have h := add_padLen_mod_eight bs.length
  omega

theorem narStr_length_ge_eight (bs : List UInt8) : (narStr bs).length ≥ 8 := by
  rw [narStr_length]
  omega

theorem narStr_injective {a b : List UInt8}
    (ha : a.length < 2 ^ 64) (hb : b.length < 2 ^ 64)
    (h : narStr a = narStr b) : a = b := by
  unfold narStr at h
  rw [List.append_assoc, List.append_assoc] at h
  have hlenU : (u64le a.length).length = (u64le b.length).length := by simp
  have ⟨hhead, htail⟩ := List.append_inj h hlenU
  have hlen : a.length = b.length := u64le_injective ha hb hhead
  exact (List.append_inj htail hlen).1

/-- Kernel-reducible conversion from a list of ASCII `Char` literals to `List UInt8`. -/
def charListBytes (cs : List Char) : List UInt8 :=
  cs.map (fun c => UInt8.ofNat c.toNat)

/-- Runtime UTF-8 byte encoding helper for strings. -/
def utf8Bytes (s : String) : List UInt8 :=
  s.toUTF8.toList

/-! ## Official `nix-archive-1` Protocol Token Constants -/

def tokNarMagic   : List UInt8 := charListBytes ['n','i','x','-','a','r','c','h','i','v','e','-','1']
def tokLParen     : List UInt8 := charListBytes ['(']
def tokRParen     : List UInt8 := charListBytes [')']
def tokType       : List UInt8 := charListBytes ['t','y','p','e']
def tokRegular    : List UInt8 := charListBytes ['r','e','g','u','l','a','r']
def tokExecutable : List UInt8 := charListBytes ['e','x','e','c','u','t','a','b','l','e']
def tokEmpty      : List UInt8 := []
def tokContents   : List UInt8 := charListBytes ['c','o','n','t','e','n','t','s']
def tokSymlink    : List UInt8 := charListBytes ['s','y','m','l','i','n','k']
def tokTarget     : List UInt8 := charListBytes ['t','a','r','g','e','t']
def tokDirectory  : List UInt8 := charListBytes ['d','i','r','e','c','t','o','r','y']
def tokEntry      : List UInt8 := charListBytes ['e','n','t','r','y']
def tokName       : List UInt8 := charListBytes ['n','a','m','e']
def tokNode       : List UInt8 := charListBytes ['n','o','d','e']

/-- Top-level `nix-archive-1` magic string prefix (24 bytes). -/
def narMagicBytes : List UInt8 := narStr tokNarMagic

/-- Directory object opening header `str("(") ++ str("type") ++ str("directory")` (56 bytes). -/
def dirOpenBytes : List UInt8 :=
  narStr tokLParen ++ narStr tokType ++ narStr tokDirectory

/-- Directory object closing trailer `str(")")` (16 bytes). -/
def dirCloseBytes : List UInt8 := narStr tokRParen

theorem narMagicBytes_length : narMagicBytes.length = 24 := by decide
theorem dirOpenBytes_length  : dirOpenBytes.length = 56 := by decide
theorem dirCloseBytes_length : dirCloseBytes.length = 16 := by decide

theorem narMagicBytes_length_mod_eight : narMagicBytes.length % 8 = 0 := by decide
theorem dirOpenBytes_length_mod_eight  : dirOpenBytes.length % 8 = 0 := by decide
theorem dirCloseBytes_length_mod_eight : dirCloseBytes.length % 8 = 0 := by decide

/-! ## Unsigned-Byte Lexicographic Ordering -/

/-- Strict unsigned-byte lexicographic ordering on byte sequences (`memcmp` / Nix directory order). -/
def byteListLt : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a.toNat < b.toNat then true
      else if b.toNat < a.toNat then false
      else byteListLt as bs

/-- Non-strict unsigned-byte lexicographic ordering (`a ≤ b` iff `¬(b < a)`). -/
def byteListLe (xs ys : List UInt8) : Bool := !byteListLt ys xs

private theorem uint8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  have h1 := congrArg UInt8.ofNat h
  simpa using h1

theorem byteListLt_irrefl : ∀ (xs : List UInt8), byteListLt xs xs = false
  | [] => rfl
  | a :: as => by
      simp [byteListLt, byteListLt_irrefl as]

theorem byteListLt_asym : ∀ {xs ys : List UInt8},
    byteListLt xs ys = true → byteListLt ys xs = false
  | [], [], h => by simp [byteListLt] at h
  | [], _ :: _, _ => rfl
  | _ :: _, [], h => by simp [byteListLt] at h
  | a :: as, b :: bs, h => by
      unfold byteListLt at h ⊢
      split at h
      · rename_i hlt
        have hnot : ¬ b.toNat < a.toNat := Nat.not_lt.mpr (Nat.le_of_lt hlt)
        simp [hnot, hlt]
      · split at h
        · contradiction
        · rename_i h1 h2
          simp [h1, h2]
          exact byteListLt_asym h

theorem byteListLt_trans : ∀ {xs ys zs : List UInt8},
    byteListLt xs ys = true → byteListLt ys zs = true → byteListLt xs zs = true
  | [], [], _, h1, _ => by simp [byteListLt] at h1
  | [], _ :: _, [], _, h2 => by simp [byteListLt] at h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by simp [byteListLt] at h1
  | _ :: _, _ :: _, [], _, h2 => by simp [byteListLt] at h2
  | a :: as, b :: bs, c :: cs, h1, h2 => by
      unfold byteListLt at h1 h2 ⊢
      split at h1
      · rename_i hab
        split at h2
        · rename_i hbc
          have hac : a.toNat < c.toNat := Nat.lt_trans hab hbc
          simp [hac]
        · split at h2
          · contradiction
          · rename_i hbc1 hbc2
            have heq : b.toNat = c.toNat := by omega
            have hac : a.toNat < c.toNat := by omega
            simp [hac]
      · split at h1
        · contradiction
        · rename_i hab1 hab2
          have heqab : a.toNat = b.toNat := by omega
          split at h2
          · rename_i hbc
            have hac : a.toNat < c.toNat := by omega
            simp [hac]
          · split at h2
            · contradiction
            · rename_i hbc1 hbc2
              have heqbc : b.toNat = c.toNat := by omega
              have hnot1 : ¬ a.toNat < c.toNat := by omega
              have hnot2 : ¬ c.toNat < a.toNat := by omega
              simp [hnot1, hnot2]
              exact byteListLt_trans h1 h2

theorem byteListLt_trichotomy : ∀ (xs ys : List UInt8),
    byteListLt xs ys = true ∨ xs = ys ∨ byteListLt ys xs = true
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl rfl
  | _ :: _, [] => Or.inr (Or.inr rfl)
  | a :: as, b :: bs => by
      by_cases hab : a.toNat < b.toNat
      · left
        simp [byteListLt, hab]
      · by_cases hba : b.toNat < a.toNat
        · right; right
          simp [byteListLt, hba]
        · have heq : a = b := uint8_eq_of_toNat_eq (by omega)
          subst heq
          rcases byteListLt_trichotomy as bs with h | rfl | h
          · left
            simp [byteListLt, h]
          · right; left; rfl
          · right; right
            simp [byteListLt, h]

theorem byteListLt_ne {xs ys : List UInt8} (h : byteListLt xs ys = true) : xs ≠ ys := by
  intro heq
  subst heq
  rw [byteListLt_irrefl] at h
  contradiction

theorem byteListLe_refl (xs : List UInt8) : byteListLe xs xs = true := by
  simp [byteListLe, byteListLt_irrefl]

theorem byteListLe_of_lt {xs ys : List UInt8} (h : byteListLt xs ys = true) :
    byteListLe xs ys = true := by
  simp [byteListLe, byteListLt_asym h]

theorem byteListLt_of_le_of_ne {xs ys : List UInt8}
    (hle : byteListLe xs ys = true) (hne : xs ≠ ys) : byteListLt xs ys = true := by
  rcases byteListLt_trichotomy xs ys with h | rfl | h
  · exact h
  · exact absurd rfl hne
  · simp [byteListLe, h] at hle

theorem byteListLe_antisymm {xs ys : List UInt8}
    (h1 : byteListLe xs ys = true) (h2 : byteListLe ys xs = true) : xs = ys := by
  rcases byteListLt_trichotomy xs ys with h | rfl | h
  · simp [byteListLe, h] at h2
  · rfl
  · simp [byteListLe, h] at h1

theorem byteListLe_total (xs ys : List UInt8) :
    byteListLe xs ys = true ∨ byteListLe ys xs = true := by
  rcases byteListLt_trichotomy xs ys with h | rfl | h
  · exact Or.inl (byteListLe_of_lt h)
  · exact Or.inl (byteListLe_refl xs)
  · exact Or.inr (byteListLe_of_lt h)

theorem byteListLe_trans {xs ys zs : List UInt8}
    (h1 : byteListLe xs ys = true) (h2 : byteListLe ys zs = true) :
    byteListLe xs zs = true := by
  simp only [byteListLe, Bool.not_eq_true'] at h1 h2 ⊢
  cases hzx : byteListLt zs xs with
  | false => rfl
  | true =>
      rcases byteListLt_trichotomy xs ys with hxy | rfl | hyx
      · have hzy : byteListLt zs ys = true := byteListLt_trans hzx hxy
        rw [hzy] at h2
        contradiction
      · rw [hzx] at h2
        contradiction
      · rw [hyx] at h1
        contradiction

/-! ## NAR Object AST and Deterministic Lexicographic Entry Sorting -/

/-- Recursive filesystem tree model matching `nix-archive-1`. -/
inductive NarObj where
  | regular (executable : Bool) (contents : List UInt8)
  | symlink (target : List UInt8)
  | directory (entries : List (List UInt8 × NarObj))
  deriving Repr, BEq

/-- A single named directory entry `(name, node)`. -/
abbrev NarEntry := List UInt8 × NarObj

/-- Stable insertion of a `NarEntry` into a `byteListLe`-sorted list. -/
def insertEntry (e : NarEntry) : List NarEntry → List NarEntry
  | [] => [e]
  | x :: xs =>
      if byteListLe e.1 x.1 then e :: x :: xs
      else x :: insertEntry e xs

/-- Deterministic, stable lexicographic insertion sort on directory entries. -/
def sortEntries : List NarEntry → List NarEntry
  | [] => []
  | e :: es => insertEntry e (sortEntries es)

theorem sizeOf_insertEntry (e : NarEntry) : ∀ (es : List NarEntry),
    sizeOf (insertEntry e es) = 1 + sizeOf e + sizeOf es
  | [] => by simp [insertEntry]
  | x :: xs => by
      unfold insertEntry
      split
      · simp
      · simp [sizeOf_insertEntry e xs]; omega

@[simp]
theorem sizeOf_sortEntries : ∀ (es : List NarEntry),
    sizeOf (sortEntries es) = sizeOf es
  | [] => rfl
  | e :: es => by
      simp [sortEntries, sizeOf_insertEntry, sizeOf_sortEntries es]

theorem insertEntry_perm (e : NarEntry) : ∀ (es : List NarEntry),
    (insertEntry e es).Perm (e :: es)
  | [] => List.Perm.refl [e]
  | x :: xs => by
      unfold insertEntry
      split
      · exact List.Perm.refl _
      · exact ((insertEntry_perm e xs).cons x).trans (List.Perm.swap e x xs)

theorem sortEntries_perm : ∀ (es : List NarEntry), (sortEntries es).Perm es
  | [] => List.Perm.nil
  | e :: es => (insertEntry_perm e (sortEntries es)).trans ((sortEntries_perm es).cons e)

theorem sortEntries_length (es : List NarEntry) : (sortEntries es).length = es.length :=
  (sortEntries_perm es).length_eq

private theorem insertEntry_mem_iff (e y : NarEntry) (es : List NarEntry) :
    y ∈ insertEntry e es ↔ y = e ∨ y ∈ es := by
  have hp := insertEntry_perm e es
  constructor
  · intro h
    have h' := hp.subset h
    simpa using h'
  · intro h
    have h' : y ∈ e :: es := by simpa using h
    exact hp.symm.subset h'

private theorem insertEntry_pairwise_le (e : NarEntry) : ∀ {es : List NarEntry},
    es.Pairwise (fun a b => byteListLe a.1 b.1 = true) →
    (insertEntry e es).Pairwise (fun a b => byteListLe a.1 b.1 = true)
  | [], _ => List.pairwise_singleton _ _
  | x :: xs, h => by
      unfold insertEntry
      split
      · rename_i hle
        rw [List.pairwise_cons] at h ⊢
        refine ⟨?_, List.pairwise_cons.mpr h⟩
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hle
        · exact byteListLe_trans hle (h.1 y hy)
      · rename_i hnle
        have hlt : byteListLt x.1 e.1 = true := by
          simp only [byteListLe, Bool.not_eq_true', Bool.not_eq_false] at hnle
          exact hnle
        have hxle : byteListLe x.1 e.1 = true := byteListLe_of_lt hlt
        rw [List.pairwise_cons] at h ⊢
        refine ⟨?_, insertEntry_pairwise_le e h.2⟩
        intro y hy
        rw [insertEntry_mem_iff] at hy
        rcases hy with rfl | hy
        · exact hxle
        · exact h.1 y hy

theorem sortEntries_pairwise_le : ∀ (es : List NarEntry),
    (sortEntries es).Pairwise (fun a b => byteListLe a.1 b.1 = true)
  | [] => List.Pairwise.nil
  | e :: es => insertEntry_pairwise_le e (sortEntries_pairwise_le es)

private theorem pairwise_le_and_nodup_to_lt : ∀ {es : List NarEntry},
    es.Pairwise (fun a b => byteListLe a.1 b.1 = true) →
    (es.map Prod.fst).Nodup →
    es.Pairwise (fun a b => byteListLt a.1 b.1 = true)
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hle, hnd => by
      rw [List.pairwise_cons] at hle ⊢
      simp only [List.map_cons, List.nodup_cons] at hnd
      refine ⟨?_, pairwise_le_and_nodup_to_lt hle.2 hnd.2⟩
      intro y hy
      have hne : x.1 ≠ y.1 := by
        intro heq
        apply hnd.1
        rw [heq]
        exact List.mem_map_of_mem hy
      exact byteListLt_of_le_of_ne (hle.1 y hy) hne

theorem sortEntries_pairwise_lt (es : List NarEntry) (hnd : (es.map Prod.fst).Nodup) :
    (sortEntries es).Pairwise (fun a b => byteListLt a.1 b.1 = true) := by
  have hpermNames : ((sortEntries es).map Prod.fst).Perm (es.map Prod.fst) :=
    (sortEntries_perm es).map Prod.fst
  have hnd' : ((sortEntries es).map Prod.fst).Nodup := hpermNames.nodup_iff.mpr hnd
  exact pairwise_le_and_nodup_to_lt (sortEntries_pairwise_le es) hnd'

theorem sortEntries_of_pairwise_le : ∀ {es : List NarEntry},
    es.Pairwise (fun a b => byteListLe a.1 b.1 = true) → sortEntries es = es
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
      rw [List.pairwise_cons] at h
      have htail : sortEntries (b :: rest) = b :: rest := sortEntries_of_pairwise_le h.2
      have hab : byteListLe a.1 b.1 = true := h.1 b (List.mem_cons_self ..)
      change insertEntry a (sortEntries (b :: rest)) = a :: b :: rest
      rw [htail]
      simp [insertEntry, hab]

theorem sortEntries_of_pairwise_lt {es : List NarEntry}
    (h : es.Pairwise (fun a b => byteListLt a.1 b.1 = true)) : sortEntries es = es :=
  sortEntries_of_pairwise_le (h.imp (fun hlt => byteListLe_of_lt hlt))

theorem sortEntries_idempotent (es : List NarEntry) :
    sortEntries (sortEntries es) = sortEntries es :=
  sortEntries_of_pairwise_le (sortEntries_pairwise_le es)

/-- Uniqueness of strictly lexicographically sorted permutations (purely constructive). -/
theorem pairwise_lt_perm_eq : ∀ {xs ys : List NarEntry},
    xs.Perm ys →
    xs.Pairwise (fun a b => byteListLt a.1 b.1 = true) →
    ys.Pairwise (fun a b => byteListLt a.1 b.1 = true) →
    xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, hperm, _, _ => by
      have hlen := hperm.length_eq
      simp at hlen
  | _ :: _, [], hperm, _, _ => by
      have hlen := hperm.length_eq
      simp at hlen
  | x :: xs, y :: ys, hperm, hxs, hys => by
      rw [List.pairwise_cons] at hxs hys
      have hxy : x = y := by
        have hxIn : x ∈ y :: ys := hperm.subset (List.mem_cons_self ..)
        have hyIn : y ∈ x :: xs := hperm.symm.subset (List.mem_cons_self ..)
        simp only [List.mem_cons] at hxIn hyIn
        rcases hxIn with hEq | hxTail
        · exact hEq
        · rcases hyIn with hEq | hyTail
          · exact hEq.symm
          · have hlt1 : byteListLt x.1 y.1 = true := hxs.1 y hyTail
            have hlt2 : byteListLt y.1 x.1 = true := hys.1 x hxTail
            rw [byteListLt_asym hlt1] at hlt2
            contradiction
      subst hxy
      have hperm' : xs.Perm ys := (List.perm_cons x).mp hperm
      have heq := pairwise_lt_perm_eq hperm' hxs.2 hys.2
      rw [heq]

theorem sortEntries_perm_eq {xs ys : List NarEntry}
    (hperm : xs.Perm ys) (hnd : (xs.map Prod.fst).Nodup) :
    sortEntries xs = sortEntries ys := by
  have hndY : (ys.map Prod.fst).Nodup := (hperm.map Prod.fst).nodup_iff.mp hnd
  have hpermSorted : (sortEntries xs).Perm (sortEntries ys) :=
    ((sortEntries_perm xs).trans hperm).trans (sortEntries_perm ys).symm
  exact pairwise_lt_perm_eq hpermSorted
    (sortEntries_pairwise_lt xs hnd)
    (sortEntries_pairwise_lt ys hndY)

/-! ## Canonical `nix-archive-1` Byte Serialization -/

mutual
  /-- Serialize a `NarObj` (`nar-obj` production in `nix-archive-1`).
      Directory entries are canonically sorted by unsigned-byte lexicographic name order. -/
  def serializeObj (o : NarObj) : List UInt8 :=
    match o with
    | .regular false contents =>
        narStr tokLParen ++
        narStr tokType ++
        narStr tokRegular ++
        narStr tokContents ++
        narStr contents ++
        narStr tokRParen
    | .regular true contents =>
        narStr tokLParen ++
        narStr tokType ++
        narStr tokRegular ++
        narStr tokExecutable ++
        narStr tokEmpty ++
        narStr tokContents ++
        narStr contents ++
        narStr tokRParen
    | .symlink target =>
        narStr tokLParen ++
        narStr tokType ++
        narStr tokSymlink ++
        narStr tokTarget ++
        narStr target ++
        narStr tokRParen
    | .directory entries =>
        dirOpenBytes ++
        serializeDirEntries (sortEntries entries) ++
        dirCloseBytes
  termination_by sizeOf o

  /-- Serialize a single directory entry (`directory-entry` production in `nix-archive-1`). -/
  def serializeEntry (e : NarEntry) : List UInt8 :=
    match e with
    | (name, obj) =>
        narStr tokEntry ++
        narStr tokLParen ++
        narStr tokName ++
        narStr name ++
        narStr tokNode ++
        serializeObj obj ++
        narStr tokRParen
  termination_by sizeOf e

  /-- Concatenate serialized directory entries in the exact given list order. -/
  def serializeDirEntries (es : List NarEntry) : List UInt8 :=
    match es with
    | [] => []
    | e :: rest => serializeEntry e ++ serializeDirEntries rest
  termination_by sizeOf es
end

/-- Top-level `nix-archive-1` serialization (`nar = str("nix-archive-1"), nar-obj`). -/
def serializeNar (o : NarObj) : List UInt8 :=
  narMagicBytes ++ serializeObj o

theorem serializeDirEntries_eq_nil : serializeDirEntries [] = [] := by
  simp [serializeDirEntries]

theorem serializeDirEntries_cons (e : NarEntry) (es : List NarEntry) :
    serializeDirEntries (e :: es) = serializeEntry e ++ serializeDirEntries es := by
  simp [serializeDirEntries]

theorem serializeObj_directory_eq (entries : List NarEntry) :
    serializeObj (.directory entries) =
      dirOpenBytes ++ serializeDirEntries (sortEntries entries) ++ dirCloseBytes := by
  simp [serializeObj]

theorem serializeObj_directory_of_sorted {entries : List NarEntry}
    (h : entries.Pairwise (fun a b => byteListLe a.1 b.1 = true)) :
    serializeObj (.directory entries) =
      dirOpenBytes ++ serializeDirEntries entries ++ dirCloseBytes := by
  rw [serializeObj_directory_eq, sortEntries_of_pairwise_le h]

theorem serializeNar_directory_eq (entries : List NarEntry) :
    serializeNar (.directory entries) =
      narMagicBytes ++ dirOpenBytes ++ serializeDirEntries (sortEntries entries) ++ dirCloseBytes := by
  simp [serializeNar, serializeObj_directory_eq, List.append_assoc]

/-! ## 8-Byte Alignment and Positive Length Lower Bounds -/

mutual
  theorem serializeObj_length_mod_eight (o : NarObj) : (serializeObj o).length % 8 = 0 :=
    match o with
    | .regular false contents => by
        simp only [serializeObj, List.length_append]
        have h1 := narStr_length_mod_eight tokLParen
        have h2 := narStr_length_mod_eight tokType
        have h3 := narStr_length_mod_eight tokRegular
        have h4 := narStr_length_mod_eight tokContents
        have h5 := narStr_length_mod_eight contents
        have h6 := narStr_length_mod_eight tokRParen
        omega
    | .regular true contents => by
        simp only [serializeObj, List.length_append]
        have h1 := narStr_length_mod_eight tokLParen
        have h2 := narStr_length_mod_eight tokType
        have h3 := narStr_length_mod_eight tokRegular
        have h4 := narStr_length_mod_eight tokExecutable
        have h5 := narStr_length_mod_eight tokEmpty
        have h6 := narStr_length_mod_eight tokContents
        have h7 := narStr_length_mod_eight contents
        have h8 := narStr_length_mod_eight tokRParen
        omega
    | .symlink target => by
        simp only [serializeObj, List.length_append]
        have h1 := narStr_length_mod_eight tokLParen
        have h2 := narStr_length_mod_eight tokType
        have h3 := narStr_length_mod_eight tokSymlink
        have h4 := narStr_length_mod_eight tokTarget
        have h5 := narStr_length_mod_eight target
        have h6 := narStr_length_mod_eight tokRParen
        omega
    | .directory entries => by
        simp only [serializeObj, List.length_append]
        have h1 := dirOpenBytes_length_mod_eight
        have h2 := serializeDirEntries_length_mod_eight (sortEntries entries)
        have h3 := dirCloseBytes_length_mod_eight
        omega
  termination_by sizeOf o

  theorem serializeEntry_length_mod_eight (e : NarEntry) : (serializeEntry e).length % 8 = 0 :=
    match e with
    | (name, obj) => by
        simp only [serializeEntry, List.length_append]
        have h1 := narStr_length_mod_eight tokEntry
        have h2 := narStr_length_mod_eight tokLParen
        have h3 := narStr_length_mod_eight tokName
        have h4 := narStr_length_mod_eight name
        have h5 := narStr_length_mod_eight tokNode
        have h6 := serializeObj_length_mod_eight obj
        have h7 := narStr_length_mod_eight tokRParen
        omega
  termination_by sizeOf e

  theorem serializeDirEntries_length_mod_eight (es : List NarEntry) :
      (serializeDirEntries es).length % 8 = 0 :=
    match es with
    | [] => by simp [serializeDirEntries]
    | e :: rest => by
        simp only [serializeDirEntries, List.length_append]
        have h1 := serializeEntry_length_mod_eight e
        have h2 := serializeDirEntries_length_mod_eight rest
        omega
  termination_by sizeOf es
end

theorem serializeNar_length_mod_eight (o : NarObj) : (serializeNar o).length % 8 = 0 := by
  simp only [serializeNar, List.length_append]
  have h1 := narMagicBytes_length_mod_eight
  have h2 := serializeObj_length_mod_eight o
  omega

theorem serializeObj_length_ge_72 : ∀ (o : NarObj), (serializeObj o).length ≥ 72
  | .regular false contents => by
      simp only [serializeObj, List.length_append]
      have h1 : (narStr tokLParen).length = 16 := by decide
      have h2 : (narStr tokType).length = 16 := by decide
      have h3 : (narStr tokRegular).length = 16 := by decide
      have h4 : (narStr tokContents).length = 16 := by decide
      have h5 : (narStr contents).length ≥ 8 := narStr_length_ge_eight contents
      have h6 : (narStr tokRParen).length = 16 := by decide
      omega
  | .regular true contents => by
      simp only [serializeObj, List.length_append]
      have h1 : (narStr tokLParen).length = 16 := by decide
      have h2 : (narStr tokType).length = 16 := by decide
      have h3 : (narStr tokRegular).length = 16 := by decide
      have h4 : (narStr tokExecutable).length = 24 := by decide
      have h5 : (narStr tokEmpty).length = 8 := by decide
      have h6 : (narStr tokContents).length = 16 := by decide
      have h7 : (narStr contents).length ≥ 8 := narStr_length_ge_eight contents
      have h8 : (narStr tokRParen).length = 16 := by decide
      omega
  | .symlink target => by
      simp only [serializeObj, List.length_append]
      have h1 : (narStr tokLParen).length = 16 := by decide
      have h2 : (narStr tokType).length = 16 := by decide
      have h3 : (narStr tokSymlink).length = 16 := by decide
      have h4 : (narStr tokTarget).length = 16 := by decide
      have h5 : (narStr target).length ≥ 8 := narStr_length_ge_eight target
      have h6 : (narStr tokRParen).length = 16 := by decide
      omega
  | .directory entries => by
      simp only [serializeObj, List.length_append]
      have h1 := dirOpenBytes_length
      have h2 := dirCloseBytes_length
      omega

theorem serializeEntry_length_ge_160 : ∀ (e : NarEntry), (serializeEntry e).length ≥ 160
  | (name, obj) => by
      simp only [serializeEntry, List.length_append]
      have h1 : (narStr tokEntry).length = 16 := by decide
      have h2 : (narStr tokLParen).length = 16 := by decide
      have h3 : (narStr tokName).length = 16 := by decide
      have h4 : (narStr name).length ≥ 8 := narStr_length_ge_eight name
      have h5 : (narStr tokNode).length = 16 := by decide
      have h6 : (serializeObj obj).length ≥ 72 := serializeObj_length_ge_72 obj
      have h7 : (narStr tokRParen).length = 16 := by decide
      omega

theorem serializeEntry_length_ge_88 (e : NarEntry) : (serializeEntry e).length ≥ 88 := by
  have h := serializeEntry_length_ge_160 e
  omega

theorem serializeEntry_length_pos (e : NarEntry) : 0 < (serializeEntry e).length := by
  have h := serializeEntry_length_ge_88 e
  omega

theorem serializeNar_length_ge_96 (o : NarObj) : (serializeNar o).length ≥ 96 := by
  simp only [serializeNar, List.length_append]
  have h1 := narMagicBytes_length
  have h2 := serializeObj_length_ge_72 o
  omega

theorem serializeDirEntries_length_eq_sum : ∀ (es : List NarEntry),
    (serializeDirEntries es).length = (es.map (fun e => (serializeEntry e).length)).sum
  | [] => by simp [serializeDirEntries]
  | e :: es => by
      simp [serializeDirEntries, serializeDirEntries_length_eq_sum es]

/-! ## Prefix & Concatenation Lemmas for `byteListLt` -/

theorem byteListLt_prefix : ∀ (p suf : List UInt8),
    suf ≠ [] → byteListLt p (p ++ suf) = true
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => rfl
  | a :: as, suf, h => by
      simp [byteListLt, byteListLt_prefix as suf h]

theorem byteListLt_append_left : ∀ (p xs ys : List UInt8),
    byteListLt (p ++ xs) (p ++ ys) = byteListLt xs ys
  | [], _, _ => rfl
  | a :: as, xs, ys => by
      simp [byteListLt, byteListLt_append_left as xs ys]

/-! ## Verified `nix-archive-1` Streaming Decoder & Canonical Wire Injectivity -/

mutual
  /-- Canonical well-formedness predicate for `nix-archive-1` objects:
      every byte string has length `< 2^64` (fits in `u64le`) and every directory's
      entries are strictly `byteListLt`-sorted (unique names in canonical order). -/
  def CanonicalNarObj (o : NarObj) : Prop :=
    match o with
    | .regular _ contents => contents.length < 2 ^ 64
    | .symlink target => target.length < 2 ^ 64
    | .directory entries =>
        entries.Pairwise (fun a b => byteListLt a.1 b.1 = true) ∧
        CanonicalDirEntries entries
  termination_by sizeOf o

  /-- Recursive canonicality predicate on directory entry lists. -/
  def CanonicalDirEntries (es : List NarEntry) : Prop :=
    match es with
    | [] => True
    | (name, obj) :: rest =>
        name.length < 2 ^ 64 ∧ CanonicalNarObj obj ∧ CanonicalDirEntries rest
  termination_by sizeOf es
end

/-- Decode an 8-byte little-endian unsigned 64-bit integer from the head of a byte stream. -/
def decodeU64le : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      some (b0.toNat
        + b1.toNat * 256
        + b2.toNat * 65536
        + b3.toNat * 16777216
        + b4.toNat * 4294967296
        + b5.toNat * 1099511627776
        + b6.toNat * 281474976710656
        + b7.toNat * 72057594037927936, rest)
  | _ => none

theorem decodeU64le_u64le {n : Nat} (hn : n < 2 ^ 64) (rest : List UInt8) :
    decodeU64le (u64le n ++ rest) = some (n, rest) := by
  simp [u64le, decodeU64le]
  omega

/-- Decode a length-prefixed, 8-byte zero-padded NAR string (`str(s)`). -/
def parseNarStr (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  match decodeU64le bs with
  | none => none
  | some (len, afterLen) =>
      let pad := padLen len
      if len + pad ≤ afterLen.length then
        let payload := afterLen.take len
        let padBytes := (afterLen.drop len).take pad
        let rest := afterLen.drop (len + pad)
        if padBytes == List.replicate pad 0 then
          some (payload, rest)
        else
          none
      else
        none

theorem parseNarStr_narStr {s : List UInt8} (hs : s.length < 2 ^ 64) (rest : List UInt8) :
    parseNarStr (narStr s ++ rest) = some (s, rest) := by
  unfold parseNarStr narStr
  rw [List.append_assoc, List.append_assoc, decodeU64le_u64le hs]
  have htake : (s ++ (List.replicate (padLen s.length) 0 ++ rest)).take s.length = s := by
    rw [List.take_left']
    rfl
  have hdrop1 : (s ++ (List.replicate (padLen s.length) 0 ++ rest)).drop s.length =
      List.replicate (padLen s.length) 0 ++ rest := by
    rw [List.drop_left']
    rfl
  have hpad : (List.replicate (padLen s.length) 0 ++ rest).take (padLen s.length) =
      List.replicate (padLen s.length) 0 := by
    rw [List.take_left']
    exact List.length_replicate
  have hdrop2 : (s ++ (List.replicate (padLen s.length) 0 ++ rest)).drop
      (s.length + padLen s.length) = rest := by
    rw [← List.append_assoc, List.drop_left']
    simp
  simp [htake, hdrop1, hpad, hdrop2]

/-- Helper for `expectTok` so rewriting `parseNarStr` never unfolds `parseNarStr` in the kernel. -/
private def expectTokAux (tok : List UInt8) :
    Option (List UInt8 × List UInt8) → Option (List UInt8)
  | some (s, rest) => if s == tok then some rest else none
  | none => none

/-- Parse and validate an expected `nix-archive-1` protocol keyword token. -/
def expectTok (tok bs : List UInt8) : Option (List UInt8) :=
  expectTokAux tok (parseNarStr bs)

theorem expectTok_narStr {tok : List UInt8} (htok : tok.length < 2 ^ 64) (rest : List UInt8) :
    expectTok tok (narStr tok ++ rest) = some rest := by
  unfold expectTok
  rw [parseNarStr_narStr htok rest]
  simp [expectTokAux]

mutual
  /-- Fuel-bounded recursive streaming parser for `nar-obj`. -/
  def parseObjFuel : Nat → List UInt8 → Option (NarObj × List UInt8)
    | 0, _ => none
    | fuel + 1, bs => do
        let r1 ← expectTok tokLParen bs
        let r2 ← expectTok tokType r1
        let (ty, r3) ← parseNarStr r2
        if ty == tokRegular then
          let (tag, r4) ← parseNarStr r3
          if tag == tokContents then
            let (contents, r5) ← parseNarStr r4
            let r6 ← expectTok tokRParen r5
            some (.regular false contents, r6)
          else if tag == tokExecutable then
            let r5 ← expectTok tokEmpty r4
            let r6 ← expectTok tokContents r5
            let (contents, r7) ← parseNarStr r6
            let r8 ← expectTok tokRParen r7
            some (.regular true contents, r8)
          else
            none
        else if ty == tokSymlink then
          let r4 ← expectTok tokTarget r3
          let (target, r5) ← parseNarStr r4
          let r6 ← expectTok tokRParen r5
          some (.symlink target, r6)
        else if ty == tokDirectory then
          let (entries, r4) ← parseDirEntriesFuel fuel r3
          some (.directory entries, r4)
        else
          none

  /-- Fuel-bounded recursive streaming parser for directory entries and closing `")"`. -/
  def parseDirEntriesFuel : Nat → List UInt8 → Option (List NarEntry × List UInt8)
    | 0, _ => none
    | fuel + 1, bs => do
        let (tag, r1) ← parseNarStr bs
        if tag == tokRParen then
          some ([], r1)
        else if tag == tokEntry then
          let r2 ← expectTok tokLParen r1
          let r3 ← expectTok tokName r2
          let (name, r4) ← parseNarStr r3
          let r5 ← expectTok tokNode r4
          let (obj, r6) ← parseObjFuel fuel r5
          let r7 ← expectTok tokRParen r6
          let (restEntries, r8) ← parseDirEntriesFuel fuel r7
          some ((name, obj) :: restEntries, r8)
        else
          none
end

/-- Verified full-archive `nix-archive-1` decoder. -/
def parseNar (bs : List UInt8) : Option NarObj := do
  let r1 ← expectTok tokNarMagic bs
  let (obj, r2) ← parseObjFuel bs.length r1
  if r2.isEmpty then some obj else none

private theorem lt_u64_of_le16 {n : Nat} (h : n ≤ 16) : n < 2 ^ 64 := by omega

private theorem tokNarMagic_lt   : tokNarMagic.length < 2 ^ 64   := lt_u64_of_le16 (by decide)
private theorem tokLParen_lt     : tokLParen.length < 2 ^ 64     := lt_u64_of_le16 (by decide)
private theorem tokRParen_lt     : tokRParen.length < 2 ^ 64     := lt_u64_of_le16 (by decide)
private theorem tokType_lt       : tokType.length < 2 ^ 64       := lt_u64_of_le16 (by decide)
private theorem tokRegular_lt    : tokRegular.length < 2 ^ 64    := lt_u64_of_le16 (by decide)
private theorem tokExecutable_lt : tokExecutable.length < 2 ^ 64 := lt_u64_of_le16 (by decide)
private theorem tokEmpty_lt      : tokEmpty.length < 2 ^ 64      := lt_u64_of_le16 (by decide)
private theorem tokContents_lt   : tokContents.length < 2 ^ 64   := lt_u64_of_le16 (by decide)
private theorem tokSymlink_lt    : tokSymlink.length < 2 ^ 64    := lt_u64_of_le16 (by decide)
private theorem tokTarget_lt     : tokTarget.length < 2 ^ 64     := lt_u64_of_le16 (by decide)
private theorem tokDirectory_lt  : tokDirectory.length < 2 ^ 64  := lt_u64_of_le16 (by decide)
private theorem tokEntry_lt      : tokEntry.length < 2 ^ 64      := lt_u64_of_le16 (by decide)
private theorem tokName_lt       : tokName.length < 2 ^ 64       := lt_u64_of_le16 (by decide)
private theorem tokNode_lt       : tokNode.length < 2 ^ 64       := lt_u64_of_le16 (by decide)

private theorem tokExecutable_ne_contents : (tokExecutable == tokContents) = false := by decide
private theorem tokSymlink_ne_regular     : (tokSymlink == tokRegular) = false     := by decide
private theorem tokDirectory_ne_regular   : (tokDirectory == tokRegular) = false   := by decide
private theorem tokDirectory_ne_symlink   : (tokDirectory == tokSymlink) = false   := by decide
private theorem tokEntry_ne_rparen        : (tokEntry == tokRParen) = false        := by decide

mutual
  /-- Prefix round-trip theorem for `parseObjFuel` on canonical `NarObj`s. -/
  theorem parseObjFuel_serializeObj :
      ∀ (o : NarObj), CanonicalNarObj o →
        ∀ (fuel : Nat), (serializeObj o).length ≤ fuel → ∀ (rest : List UInt8),
          parseObjFuel fuel (serializeObj o ++ rest) = some (o, rest)
    | .regular false contents, hcan, 0, hfuel, _ => by
        have := serializeObj_length_ge_72 (.regular false contents); omega
    | .regular false contents, hcan, fuel' + 1, _, rest => by
        have hc : contents.length < 2 ^ 64 := by simpa [CanonicalNarObj] using hcan
        simp only [serializeObj, List.append_assoc, parseObjFuel, Bind.bind]
        rw [expectTok_narStr tokLParen_lt, Option.bind_some,
          expectTok_narStr tokType_lt, Option.bind_some,
          parseNarStr_narStr tokRegular_lt, Option.bind_some]
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [parseNarStr_narStr tokContents_lt, Option.bind_some]
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [parseNarStr_narStr hc, Option.bind_some,
          expectTok_narStr tokRParen_lt, Option.bind_some]
    | .regular true contents, hcan, 0, hfuel, _ => by
        have := serializeObj_length_ge_72 (.regular true contents); omega
    | .regular true contents, hcan, fuel' + 1, _, rest => by
        have hc : contents.length < 2 ^ 64 := by simpa [CanonicalNarObj] using hcan
        simp only [serializeObj, List.append_assoc, parseObjFuel, Bind.bind]
        rw [expectTok_narStr tokLParen_lt, Option.bind_some,
          expectTok_narStr tokType_lt, Option.bind_some,
          parseNarStr_narStr tokRegular_lt, Option.bind_some]
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [parseNarStr_narStr tokExecutable_lt, Option.bind_some]
        simp only [tokExecutable_ne_contents, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        rw [expectTok_narStr tokEmpty_lt, Option.bind_some,
          expectTok_narStr tokContents_lt, Option.bind_some,
          parseNarStr_narStr hc, Option.bind_some,
          expectTok_narStr tokRParen_lt, Option.bind_some]
    | .symlink target, hcan, 0, hfuel, _ => by
        have := serializeObj_length_ge_72 (.symlink target); omega
    | .symlink target, hcan, fuel' + 1, _, rest => by
        have ht : target.length < 2 ^ 64 := by simpa [CanonicalNarObj] using hcan
        simp only [serializeObj, List.append_assoc, parseObjFuel, Bind.bind]
        rw [expectTok_narStr tokLParen_lt, Option.bind_some,
          expectTok_narStr tokType_lt, Option.bind_some,
          parseNarStr_narStr tokSymlink_lt, Option.bind_some]
        simp only [tokSymlink_ne_regular, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        rw [expectTok_narStr tokTarget_lt, Option.bind_some,
          parseNarStr_narStr ht, Option.bind_some,
          expectTok_narStr tokRParen_lt, Option.bind_some]
    | .directory entries, hcan, 0, hfuel, _ => by
        have := serializeObj_length_ge_72 (.directory entries); omega
    | .directory entries, hcan, fuel' + 1, hfuel, rest => by
        have hdir : entries.Pairwise (fun a b => byteListLt a.1 b.1 = true) ∧
            CanonicalDirEntries entries := by
          simpa [CanonicalNarObj] using hcan
        have hsort : sortEntries entries = entries := sortEntries_of_pairwise_lt hdir.1
        have hlenObj : (serializeObj (.directory entries)).length =
            dirOpenBytes.length + (serializeDirEntries entries).length + dirCloseBytes.length := by
          simp [serializeObj, hsort, List.length_append]
          omega
        have hfuelDir : (serializeDirEntries entries).length + dirCloseBytes.length ≤ fuel' := by
          have hdOpen := dirOpenBytes_length
          omega
        have hrec := parseDirEntriesFuel_serializeDirEntries entries hdir.2 fuel' hfuelDir rest
        simp only [serializeObj, hsort, dirOpenBytes, List.append_assoc, parseObjFuel, Bind.bind]
        rw [expectTok_narStr tokLParen_lt, Option.bind_some,
          expectTok_narStr tokType_lt, Option.bind_some,
          parseNarStr_narStr tokDirectory_lt, Option.bind_some]
        simp only [tokDirectory_ne_regular, tokDirectory_ne_symlink, Bool.false_eq_true,
          ↓reduceIte, beq_self_eq_true]
        rw [← List.append_assoc (serializeDirEntries entries) dirCloseBytes rest,
          hrec, Option.bind_some]
  termination_by o => sizeOf o

  /-- Prefix round-trip theorem for `parseDirEntriesFuel` on canonical directory entries. -/
  theorem parseDirEntriesFuel_serializeDirEntries :
      ∀ (es : List NarEntry), CanonicalDirEntries es →
        ∀ (fuel : Nat), (serializeDirEntries es).length + dirCloseBytes.length ≤ fuel →
          ∀ (rest : List UInt8),
            parseDirEntriesFuel fuel (serializeDirEntries es ++ dirCloseBytes ++ rest) =
              some (es, rest)
    | es, _, 0, hfuel, _ => by
        have := dirCloseBytes_length; omega
    | [], _, fuel' + 1, _, rest => by
        simp only [serializeDirEntries, List.nil_append, dirCloseBytes,
          parseDirEntriesFuel, Bind.bind]
        rw [parseNarStr_narStr tokRParen_lt, Option.bind_some]
        simp
    | (name, obj) :: tail, hcan, fuel' + 1, hfuel, rest => by
        have hcons : name.length < 2 ^ 64 ∧ CanonicalNarObj obj ∧ CanonicalDirEntries tail := by
          simpa [CanonicalDirEntries] using hcan
        have hlenEntry : (serializeEntry (name, obj)).length ≥ (serializeObj obj).length + 88 := by
          simp only [serializeEntry, List.length_append]
          have h1 : (narStr tokEntry).length = 16 := by decide
          have h2 : (narStr tokLParen).length = 16 := by decide
          have h3 : (narStr tokName).length = 16 := by decide
          have h4 : (narStr name).length ≥ 8 := narStr_length_ge_eight name
          have h5 : (narStr tokNode).length = 16 := by decide
          have h6 : (narStr tokRParen).length = 16 := by decide
          omega
        have hlenCons : (serializeDirEntries ((name, obj) :: tail)).length =
            (serializeEntry (name, obj)).length + (serializeDirEntries tail).length := by
          simp [serializeDirEntries, List.length_append]
        have hfuelObj : (serializeObj obj).length ≤ fuel' := by omega
        have hfuelTail : (serializeDirEntries tail).length + dirCloseBytes.length ≤ fuel' := by
          have hepos := serializeEntry_length_pos (name, obj)
          omega
        have hrecObj := parseObjFuel_serializeObj obj hcons.2.1 fuel' hfuelObj
          (narStr tokRParen ++ serializeDirEntries tail ++ dirCloseBytes ++ rest)
        have hrecTail := parseDirEntriesFuel_serializeDirEntries tail hcons.2.2 fuel' hfuelTail rest
        simp only [serializeDirEntries, serializeEntry, List.append_assoc,
          parseDirEntriesFuel, Bind.bind]
        rw [parseNarStr_narStr tokEntry_lt, Option.bind_some]
        simp only [tokEntry_ne_rparen, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        rw [expectTok_narStr tokLParen_lt, Option.bind_some,
          expectTok_narStr tokName_lt, Option.bind_some,
          parseNarStr_narStr hcons.1, Option.bind_some,
          expectTok_narStr tokNode_lt, Option.bind_some]
        have hrecObj' :
            parseObjFuel fuel'
              (serializeObj obj ++
                (narStr tokRParen ++ (serializeDirEntries tail ++ (dirCloseBytes ++ rest)))) =
              some (obj, narStr tokRParen ++ (serializeDirEntries tail ++ (dirCloseBytes ++ rest))) := by
          simpa [List.append_assoc] using hrecObj
        rw [hrecObj', Option.bind_some, expectTok_narStr tokRParen_lt, Option.bind_some]
        have hrecTail' :
            parseDirEntriesFuel fuel'
              (serializeDirEntries tail ++ (dirCloseBytes ++ rest)) = some (tail, rest) := by
          simpa [List.append_assoc] using hrecTail
        rw [hrecTail', Option.bind_some]
  termination_by es => sizeOf es
end

/-- Full-archive round-trip theorem: `parseNar` is an exact left-inverse of
    `serializeNar` on every canonical bounded-length `NarObj`. -/
theorem parseNar_serializeNar {o : NarObj} (hcan : CanonicalNarObj o) :
    parseNar (serializeNar o) = some o := by
  unfold parseNar serializeNar narMagicBytes
  simp only [Bind.bind]
  rw [expectTok_narStr tokNarMagic_lt, Option.bind_some]
  have hfuel : (serializeObj o).length ≤ (narStr tokNarMagic ++ serializeObj o).length := by
    simp
  have hobj := parseObjFuel_serializeObj o hcan (narStr tokNarMagic ++ serializeObj o).length hfuel []
  simp only [List.append_nil] at hobj
  rw [hobj, Option.bind_some]
  rfl

/-- Full canonical wire injectivity of `serializeNar`: two canonical bounded-length
    `NarObj` archives producing identical `nix-archive-1` byte streams are equal. -/
theorem serializeNar_injective {o₁ o₂ : NarObj}
    (h₁ : CanonicalNarObj o₁) (h₂ : CanonicalNarObj o₂)
    (heq : serializeNar o₁ = serializeNar o₂) : o₁ = o₂ := by
  have p1 := parseNar_serializeNar h₁
  have p2 := parseNar_serializeNar h₂
  rw [heq] at p1
  rw [p1] at p2
  exact Option.some.inj p2

/-- Full canonical wire injectivity of `serializeObj`. -/
theorem serializeObj_injective {o₁ o₂ : NarObj}
    (h₁ : CanonicalNarObj o₁) (h₂ : CanonicalNarObj o₂)
    (heq : serializeObj o₁ = serializeObj o₂) : o₁ = o₂ := by
  apply serializeNar_injective h₁ h₂
  simp [serializeNar, heq]

/-- Full canonical wire injectivity of `serializeEntry`. -/
theorem serializeEntry_injective {e₁ e₂ : NarEntry}
    (hn₁ : e₁.1.length < 2 ^ 64) (hn₂ : e₂.1.length < 2 ^ 64)
    (ho₁ : CanonicalNarObj e₁.2) (ho₂ : CanonicalNarObj e₂.2)
    (heq : serializeEntry e₁ = serializeEntry e₂) : e₁ = e₂ := by
  rcases e₁ with ⟨name₁, obj₁⟩
  rcases e₂ with ⟨name₂, obj₂⟩
  have hd₁ : CanonicalNarObj (.directory [(name₁, obj₁)]) := by
    simp only [CanonicalNarObj, CanonicalDirEntries]
    exact ⟨List.pairwise_singleton _ _, hn₁, ho₁, trivial⟩
  have hd₂ : CanonicalNarObj (.directory [(name₂, obj₂)]) := by
    simp only [CanonicalNarObj, CanonicalDirEntries]
    exact ⟨List.pairwise_singleton _ _, hn₂, ho₂, trivial⟩
  have hdirEq : serializeObj (.directory [(name₁, obj₁)]) =
      serializeObj (.directory [(name₂, obj₂)]) := by
    simp only [serializeObj, sortEntries, insertEntry, serializeDirEntries, List.append_nil]
    rw [heq]
  have heqObj := serializeObj_injective hd₁ hd₂ hdirEq
  cases heqObj
  rfl

end NarDistributed
