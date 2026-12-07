-- SPDX-License-Identifier: MIT

/-!
# Kaldor–Hicks Welfare Economics & Backwards-Compatible Extension Analysis for Distributed NARs

This module formalizes:
1. General discrete welfare economics over finite stakeholder populations (`Int` utility deltas):
   - Strict Pareto improvements (`isParetoImprovement`)
   - Kaldor–Hicks improvements (`isKaldorHicksImprovement`: strict positive aggregate net welfare)
   - Explicit constructive budget-balanced compensation (`compensationSchedule`)
   - The Fundamental Kaldor–Hicks Equivalence Theorem (`kaldorHicks_to_pareto_via_compensation`,
     `kaldorHicks_iff_exists_balanced_pareto`), plus `zero_losers_kaldorHicks_is_pareto`.
2. Protocol-specific cost–benefit analysis (`NarUpgradeModel`) comparing legacy sequential
   `nix-archive-1` distribution against the MS-SMT + zero-breaking `.narinfo` dual-commitment
   bridge across five Nix ecosystem stakeholder groups:
   - Legacy Nix Clients
   - Distributed Build Farms
   - Binary Caches (S3 / Cachix / Hydra)
   - P2P / Edge Substituters
   - Core Protocol Maintainers
-/

namespace NarDistributed.KaldorHicks

/-! ## Section 1: General Discrete Welfare Economics -/

/-- Aggregate net welfare across a stakeholder utility-delta vector. -/
def totalNetWelfare : List Int → Int
  | [] => 0
  | x :: xs => x + totalNetWelfare xs

/-- Total magnitude of losses (sum of `-x` over all `x < 0`). -/
def totalLoss : List Int → Nat
  | [] => 0
  | x :: xs =>
    if x < 0 then (-x).toNat + totalLoss xs
    else totalLoss xs

/-- Total magnitude of gains (sum of `x` over all `x ≥ 0`). -/
def totalGain : List Int → Nat
  | [] => 0
  | x :: xs =>
    if x < 0 then totalGain xs
    else x.toNat + totalGain xs

/-- Apply a transfer/compensation schedule elementwise to a utility-delta vector. -/
def applyTransfer : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | x :: xs, t :: ts => (x + t) :: applyTransfer xs ts

/-- A transfer schedule is budget-balanced (self-financing) iff all transfers sum to zero. -/
def isBudgetBalanced (tau : List Int) : Prop :=
  totalNetWelfare tau = 0

/-- A utility-delta vector is a strict Pareto improvement iff no stakeholder loses (`≥ 0`)
    and at least one stakeholder strictly gains (`> 0`). -/
def isParetoImprovement (u : List Int) : Prop :=
  (∀ x ∈ u, x ≥ 0) ∧ (∃ x ∈ u, x > 0)

/-- A utility-delta vector is a Kaldor–Hicks improvement iff aggregate net welfare is strictly positive. -/
def isKaldorHicksImprovement (u : List Int) : Prop :=
  totalNetWelfare u > 0

/-- Helper: every non-negative integer equals the cast of its `toNat`. -/
private theorem int_toNat_of_nonneg {x : Int} (h : ¬ x < 0) : (x.toNat : Int) = x := by
  omega

/-- Helper: for negative `x`, `((-x).toNat : Int) = -x`. -/
private theorem int_neg_toNat_of_neg {x : Int} (h : x < 0) : ((-x).toNat : Int) = -x := by
  omega

/-- Fundamental accounting identity: aggregate net welfare equals total gains minus total losses. -/
theorem totalNetWelfare_eq_gain_sub_loss (u : List Int) :
    totalNetWelfare u = (totalGain u : Int) - (totalLoss u : Int) := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    simp only [totalNetWelfare, totalGain, totalLoss]
    split
    · rename_i hneg
      have hx : ((-x).toNat : Int) = -x := int_neg_toNat_of_neg hneg
      omega
    · rename_i hnn
      have hx : (x.toNat : Int) = x := int_toNat_of_nonneg hnn
      omega

/-- Applying transfers of equal length adds the sum of transfers to aggregate net welfare. -/
theorem totalNetWelfare_applyTransfer (u tau : List Int) (hlen : tau.length = u.length) :
    totalNetWelfare (applyTransfer u tau) = totalNetWelfare u + totalNetWelfare tau := by
  induction u generalizing tau with
  | nil =>
    cases tau with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases tau with
    | nil => simp at hlen
    | cons t ts =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [applyTransfer, totalNetWelfare]
      have hsub := ih ts hlen
      omega

/-- Budget-balanced transfers conserve aggregate net welfare. -/
theorem totalNetWelfare_conserved (u tau : List Int)
    (hlen : tau.length = u.length) (hbal : isBudgetBalanced tau) :
    totalNetWelfare (applyTransfer u tau) = totalNetWelfare u := by
  rw [totalNetWelfare_applyTransfer u tau hlen, hbal]
  omega

/-- If every entry of a list is non-negative and the sum is strictly positive,
    then some entry is strictly positive. -/
theorem exists_pos_of_nonneg_sum_pos (v : List Int)
    (hnn : ∀ x ∈ v, x ≥ 0) (hpos : totalNetWelfare v > 0) :
    ∃ x ∈ v, x > 0 := by
  induction v with
  | nil =>
    simp [totalNetWelfare] at hpos
  | cons x xs ih =>
    have hx : x ≥ 0 := hnn x (List.Mem.head _)
    by_cases hgt : x > 0
    · exact ⟨x, List.Mem.head _, hgt⟩
    · have hx0 : x = 0 := by omega
      have hxs_nn : ∀ y ∈ xs, y ≥ 0 := fun y hy => hnn y (List.Mem.tail _ hy)
      have hxs_pos : totalNetWelfare xs > 0 := by
        simp only [totalNetWelfare] at hpos
        omega
      obtain ⟨y, hy_mem, hy_pos⟩ := ih hxs_nn hxs_pos
      exact ⟨y, List.Mem.tail _ hy_mem, hy_pos⟩

/-- Every list of non-negative integers has non-negative sum. -/
theorem totalNetWelfare_nonneg (v : List Int) (hnn : ∀ x ∈ v, x ≥ 0) :
    totalNetWelfare v ≥ 0 := by
  induction v with
  | nil => simp [totalNetWelfare]
  | cons x xs ih =>
    have hx : x ≥ 0 := hnn x (List.Mem.head _)
    have hxs : totalNetWelfare xs ≥ 0 := ih (fun y hy => hnn y (List.Mem.tail _ hy))
    simp only [totalNetWelfare]
    omega

/-- Every strict Pareto improvement has strictly positive aggregate net welfare. -/
theorem pareto_implies_kaldorHicks (u : List Int) (hp : isParetoImprovement u) :
    isKaldorHicksImprovement u := by
  obtain ⟨hnn, ⟨w, hw_mem, hw_pos⟩⟩ := hp
  induction u with
  | nil => cases hw_mem
  | cons x xs ih =>
    simp only [isKaldorHicksImprovement, totalNetWelfare]
    cases hw_mem with
    | head =>
      have hxs := totalNetWelfare_nonneg xs (fun y hy => hnn y (List.Mem.tail _ hy))
      omega
    | tail _ hmem =>
      have hx : x ≥ 0 := hnn x (List.Mem.head _)
      have hxs : totalNetWelfare xs > 0 :=
        ih (fun y hy => hnn y (List.Mem.tail _ hy)) hmem
      omega

/-- Direct Pareto theorem when no stakeholder suffers a loss (e.g. additive, backwards-compatible extension). -/
theorem zero_losers_kaldorHicks_is_pareto (u : List Int)
    (hnn : ∀ x ∈ u, x ≥ 0) (hkh : isKaldorHicksImprovement u) :
    isParetoImprovement u :=
  ⟨hnn, exists_pos_of_nonneg_sum_pos u hnn hkh⟩

/-! ### Constructive Budget-Balanced Compensation Schedule -/

/-- Greedy integer tax-and-compensate sweep:
    - Each loser (`x < 0`) receives `+(-x)` so their post-transfer utility becomes `0`.
    - Each non-loser (`x ≥ 0`) contributes `min rem x.toNat` toward financing the loss pool `rem`. -/
def collectCompensation (rem : Nat) : List Int → List Int
  | [] => []
  | x :: xs =>
    if x < 0 then
      (-x) :: collectCompensation rem xs
    else
      let tax := min rem x.toNat
      (-(tax : Int)) :: collectCompensation (rem - tax) xs

/-- Explicit compensation schedule financing all losers out of winners' surplus. -/
def compensationSchedule (u : List Int) : List Int :=
  collectCompensation (totalLoss u) u

theorem collectCompensation_length (rem : Nat) (u : List Int) :
    (collectCompensation rem u).length = u.length := by
  induction u generalizing rem with
  | nil => rfl
  | cons x xs ih =>
    simp only [collectCompensation]
    split <;> simp [ih]

theorem compensationSchedule_length (u : List Int) :
    (compensationSchedule u).length = u.length :=
  collectCompensation_length (totalLoss u) u

/-- After `collectCompensation`, every stakeholder has non-negative utility (`≥ 0`),
    regardless of `rem`: losers reach `0` and winners keep at least `0`. -/
theorem applyTransfer_collectCompensation_nonneg (rem : Nat) (u : List Int) :
    ∀ y ∈ applyTransfer u (collectCompensation rem u), y ≥ 0 := by
  induction u generalizing rem with
  | nil =>
    intro y hy
    cases hy
  | cons x xs ih =>
    intro y hy
    simp only [collectCompensation] at hy
    split at hy
    · rename_i hneg
      simp only [applyTransfer, List.mem_cons] at hy
      rcases hy with rfl | htail
      · omega
      · exact ih rem y htail
    · rename_i hnn
      simp only [applyTransfer, List.mem_cons] at hy
      rcases hy with rfl | htail
      · have hx : (x.toNat : Int) = x := int_toNat_of_nonneg hnn
        have hmin : min rem x.toNat ≤ x.toNat := Nat.min_le_right rem x.toNat
        omega
      · exact ih (rem - min rem x.toNat) y htail

/-- Exact accounting of the compensation sweep whenever remaining collection budget `rem ≤ totalGain u`. -/
theorem totalNetWelfare_collectCompensation (rem : Nat) (u : List Int)
    (hrem : rem ≤ totalGain u) :
    totalNetWelfare (collectCompensation rem u) = (totalLoss u : Int) - (rem : Int) := by
  induction u generalizing rem with
  | nil =>
    simp only [totalGain, Nat.le_zero] at hrem
    subst hrem
    rfl
  | cons x xs ih =>
    simp only [collectCompensation, totalLoss, totalGain] at hrem ⊢
    split
    · rename_i hneg
      simp only [hneg, ↓reduceIte] at hrem
      have hsub := ih rem hrem
      have hx : ((-x).toNat : Int) = -x := int_neg_toNat_of_neg hneg
      simp only [totalNetWelfare]
      omega
    · rename_i hnn
      simp only [hnn, ↓reduceIte] at hrem
      have hrem' : rem - min rem x.toNat ≤ totalGain xs := by omega
      have hsub := ih (rem - min rem x.toNat) hrem'
      have hmin_le : min rem x.toNat ≤ rem := Nat.min_le_left rem x.toNat
      simp only [totalNetWelfare]
      omega

/-- Under a Kaldor–Hicks improvement, `compensationSchedule u` is strictly budget-balanced (`sum = 0`). -/
theorem compensationSchedule_budgetBalanced (u : List Int) (hkh : isKaldorHicksImprovement u) :
    isBudgetBalanced (compensationSchedule u) := by
  have hacc := totalNetWelfare_eq_gain_sub_loss u
  have hle : totalLoss u ≤ totalGain u := by
    unfold isKaldorHicksImprovement at hkh
    omega
  unfold isBudgetBalanced compensationSchedule
  rw [totalNetWelfare_collectCompensation (totalLoss u) u hle]
  omega

/-- **Constructive Kaldor–Hicks to Pareto Compensation Theorem**:
    Every Kaldor–Hicks improvement admits an explicit, self-financing (budget-balanced)
    integer transfer schedule `tau = compensationSchedule u` such that:
    1. `tau.length = u.length`
    2. `isBudgetBalanced tau` (`totalNetWelfare tau = 0`)
    3. `isParetoImprovement (applyTransfer u tau)` (every loser compensated to `≥ 0`,
       no winner driven negative, and at least one stakeholder remains strictly `> 0`). -/
theorem kaldorHicks_to_pareto_via_compensation (u : List Int)
    (hkh : isKaldorHicksImprovement u) :
    ∃ tau : List Int,
      tau.length = u.length ∧
      isBudgetBalanced tau ∧
      isParetoImprovement (applyTransfer u tau) := by
  refine ⟨compensationSchedule u, compensationSchedule_length u,
    compensationSchedule_budgetBalanced u hkh, ?_⟩
  have hnn : ∀ y ∈ applyTransfer u (compensationSchedule u), y ≥ 0 :=
    applyTransfer_collectCompensation_nonneg (totalLoss u) u
  have hpos : totalNetWelfare (applyTransfer u (compensationSchedule u)) > 0 := by
    rw [totalNetWelfare_conserved u (compensationSchedule u)
        (compensationSchedule_length u) (compensationSchedule_budgetBalanced u hkh)]
    exact hkh
  exact ⟨hnn, exists_pos_of_nonneg_sum_pos _ hnn hpos⟩

/-- **Fundamental Kaldor–Hicks Equivalence Theorem**:
    A policy change is a Kaldor–Hicks improvement if and only if there exists a
    budget-balanced transfer schedule converting it into a strict Pareto improvement. -/
theorem kaldorHicks_iff_exists_balanced_pareto (u : List Int) :
    isKaldorHicksImprovement u ↔
      ∃ tau : List Int,
        tau.length = u.length ∧
        isBudgetBalanced tau ∧
        isParetoImprovement (applyTransfer u tau) := by
  constructor
  · exact kaldorHicks_to_pareto_via_compensation u
  · rintro ⟨tau, hlen, hbal, hp⟩
    have hkh' := pareto_implies_kaldorHicks (applyTransfer u tau) hp
    unfold isKaldorHicksImprovement at hkh' ⊢
    rw [totalNetWelfare_conserved u tau hlen hbal] at hkh'
    exact hkh'

/-! ## Section 2: Nix NAR → MS-SMT Dual-Commitment Upgrade Model -/

/-- Five core stakeholder populations in the Nix binary-distribution ecosystem. -/
inductive Stakeholder : Type where
  | legacyClients       -- Unmodified Nix / Lix clients consuming legacy `.narinfo` + NARs
  | distributedBuilders -- Multi-core / multi-host build farms assembling closures
  | binaryCaches        -- S3 / Cachix / Hydra caches syncing incremental store revisions
  | p2pSubstituters     -- Opportunistic P2P / edge-CDN scatter-gather substituters
  | coreMaintainers     -- Upstream Nix / Lix / Snix maintainers implementing & auditing specs
  deriving DecidableEq, Repr

/-- Cost–benefit parameterization for upgrading legacy sequential NAR distribution
    to the MS-SMT dual-commitment protocol (`NarSmtRoot` + `proofLeftOffset`). -/
structure NarUpgradeModel where
  /-- Legacy artifact size `N` (bytes or normalized cost units for full sequential NAR scan/sync). -/
  artifactSize : Nat
  /-- Parallel concurrency `P` (distributed workers / P2P peers). -/
  concurrency : Nat
  /-- Number of mutated files `k` in an incremental build/cache revision. -/
  mutatedCount : Nat
  /-- MS-SMT proof/tree depth overhead `D` (`O(D)` per-entry verification / diff factor). -/
  treeDepth : Nat
  /-- Dual-commitment shadow metadata overhead (`NarSmtRoot` + `NarSmtSpec` in `.narinfo`). -/
  shadowHeaderCost : Nat
  /-- Legacy client breakage cost (`0` under the additive, backwards-compatible `.narinfo`
      extension; `> 0` under a breaking wire change). -/
  legacyBreakageCost : Nat
  /-- Amortized protocol specification & maintenance cost borne by core maintainers. -/
  maintenanceCost : Nat
  deriving DecidableEq, Repr

/-- Utility delta for legacy clients (`0` under the additive, backwards-compatible extension). -/
def deltaLegacy (m : NarUpgradeModel) : Int :=
  -(m.legacyBreakageCost : Int)

/-- Utility delta for distributed build farms:
    legacy sequential span `N` replaced by parallel span `N / P + D + shadowHeaderCost`. -/
def deltaBuilders (m : NarUpgradeModel) : Int :=
  (m.artifactSize : Int) -
    ((m.artifactSize / m.concurrency + m.treeDepth + m.shadowHeaderCost) : Int)

/-- Utility delta for binary caches:
    full-archive re-sync `N` replaced by authenticated subtree `k * D + shadowHeaderCost` incremental diff. -/
def deltaCaches (m : NarUpgradeModel) : Int :=
  (m.artifactSize : Int) - ((m.mutatedCount * m.treeDepth + m.shadowHeaderCost) : Int)

/-- Utility delta for P2P / edge substituters:
    sequential download `N` replaced by opportunistic scatter-gather `N / P + D`. -/
def deltaP2P (m : NarUpgradeModel) : Int :=
  (m.artifactSize : Int) - ((m.artifactSize / m.concurrency + m.treeDepth) : Int)

/-- Utility delta for core maintainers (negative before ecosystem funding/grants). -/
def deltaMaintainers (m : NarUpgradeModel) : Int :=
  -(m.maintenanceCost : Int)

/-- Lookup utility delta by stakeholder population. -/
def stakeholderDelta (m : NarUpgradeModel) : Stakeholder → Int
  | .legacyClients       => deltaLegacy m
  | .distributedBuilders => deltaBuilders m
  | .binaryCaches        => deltaCaches m
  | .p2pSubstituters     => deltaP2P m
  | .coreMaintainers     => deltaMaintainers m

/-- Five-stakeholder welfare vector `[Legacy, Builders, Caches, P2P, Maintainers]`. -/
def welfareVector (m : NarUpgradeModel) : List Int :=
  [ deltaLegacy m
  , deltaBuilders m
  , deltaCaches m
  , deltaP2P m
  , deltaMaintainers m
  ]

/-- Exact closed-form aggregate net welfare of `NarUpgradeModel`. -/
theorem narUpgrade_totalNetWelfare (m : NarUpgradeModel) :
    totalNetWelfare (welfareVector m) =
      3 * (m.artifactSize : Int)
      - 2 * ((m.artifactSize / m.concurrency) : Int)
      - ((m.mutatedCount * m.treeDepth) : Int)
      - 2 * (m.treeDepth : Int)
      - 2 * (m.shadowHeaderCost : Int)
      - (m.legacyBreakageCost : Int)
      - (m.maintenanceCost : Int) := by
  simp only [welfareVector, totalNetWelfare, deltaLegacy, deltaBuilders,
    deltaCaches, deltaP2P, deltaMaintainers]
  omega

/-- **(a) Zero-Loss Legacy Client Guarantee under the Backwards-Compatible Extension**:
    Because legacy `.narinfo` parsers ignore optional extension fields (`NarSmtRoot`, `NarSmtSpec`)
    and opportunistic scatter-gather reconstructs byte-for-byte identical `nix-archive-1` NARs,
    `legacyBreakageCost = 0` yields `ΔU_legacy = 0`. -/
theorem softFork_zero_legacy_loss (m : NarUpgradeModel) (hsoft : m.legacyBreakageCost = 0) :
    deltaLegacy m = 0 := by
  simp [deltaLegacy, hsoft]

/-- Helper bound: for `P ≥ 2`, `2 * (N / P) ≤ N`. -/
private theorem two_mul_div_le (N P : Nat) (hP : P ≥ 2) : 2 * (N / P) ≤ N := by
  have h1 : P * (N / P) ≤ N := Nat.mul_div_le N P
  have h2 : 2 * (N / P) ≤ P * (N / P) := Nat.mul_le_mul_right (N / P) hP
  omega

/-- **(b) Strict Kaldor–Hicks Surplus Threshold Theorem**:
    For concurrency `P ≥ 2`, whenever `2 * N` exceeds the combined protocol overheads
    (`k * D + 2 * D + 2 * shadowHeaderCost + legacyBreakageCost + maintenanceCost`),
    the MS-SMT upgrade achieves strict Kaldor–Hicks net welfare surplus (`totalNetWelfare > 0`)
    and therefore admits an explicit budget-balanced compensation schedule making it Pareto-improving. -/
theorem narUpgrade_kaldorHicks_threshold (m : NarUpgradeModel)
    (hP : m.concurrency ≥ 2)
    (hThresh :
      m.mutatedCount * m.treeDepth + 2 * m.treeDepth + 2 * m.shadowHeaderCost +
        m.legacyBreakageCost + m.maintenanceCost < 2 * m.artifactSize) :
    isKaldorHicksImprovement (welfareVector m) := by
  unfold isKaldorHicksImprovement
  rw [narUpgrade_totalNetWelfare]
  have hdiv : 2 * (m.artifactSize / m.concurrency) ≤ m.artifactSize :=
    two_mul_div_le m.artifactSize m.concurrency hP
  omega

/-- Corollary: Under the Kaldor–Hicks threshold, an explicit budget-balanced compensation
    schedule converts the NAR upgrade into a strict Pareto improvement. -/
theorem narUpgrade_admits_pareto_compensation (m : NarUpgradeModel)
    (hP : m.concurrency ≥ 2)
    (hThresh :
      m.mutatedCount * m.treeDepth + 2 * m.treeDepth + 2 * m.shadowHeaderCost +
        m.legacyBreakageCost + m.maintenanceCost < 2 * m.artifactSize) :
    ∃ tau : List Int,
      tau.length = 5 ∧
      isBudgetBalanced tau ∧
      isParetoImprovement (applyTransfer (welfareVector m) tau) := by
  have hkh := narUpgrade_kaldorHicks_threshold m hP hThresh
  obtain ⟨tau, hlen, hbal, hp⟩ := kaldorHicks_to_pareto_via_compensation (welfareVector m) hkh
  exact ⟨tau, by simpa [welfareVector] using hlen, hbal, hp⟩

/-- **(c) Direct Pareto Optimality under the Additive Dual-Commitment Extension**:
    When legacy breakage is zero (`legacyBreakageCost = 0`) and maintainer implementation cost
    is externally amortized/zero (`maintenanceCost = 0`), any workload with `P ≥ 2`,
    parallel gain `N / P + D + shadowHeaderCost < N`, and cache diff gain
    `k * D + shadowHeaderCost ≤ N` is **directly** a strict Pareto improvement without
    requiring any transfers: legacy clients suffer zero loss (`ΔU_legacy = 0`), no stakeholder
    loses, and builders & P2P substituters strictly gain. -/
theorem softFork_direct_pareto (m : NarUpgradeModel)
    (hP : m.concurrency ≥ 2)
    (hsoft : m.legacyBreakageCost = 0)
    (hmaint : m.maintenanceCost = 0)
    (hBuilder : m.artifactSize / m.concurrency + m.treeDepth + m.shadowHeaderCost < m.artifactSize)
    (hCache : m.mutatedCount * m.treeDepth + m.shadowHeaderCost ≤ m.artifactSize) :
    deltaLegacy m = 0 ∧ isParetoImprovement (welfareVector m) := by
  have _ : 2 * (m.artifactSize / m.concurrency) ≤ m.artifactSize :=
    two_mul_div_le m.artifactSize m.concurrency hP
  have hleg : deltaLegacy m = 0 := softFork_zero_legacy_loss m hsoft
  refine ⟨hleg, ?_, ?_⟩
  · intro x hx
    simp only [welfareVector, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · omega
    · unfold deltaBuilders; omega
    · unfold deltaCaches; omega
    · unfold deltaP2P; omega
    · unfold deltaMaintainers; omega
  · refine ⟨deltaBuilders m, ?_, ?_⟩
    · simp [welfareVector]
    · unfold deltaBuilders; omega

/-- Algebraic threshold corollary: for `P ≥ 2`, `2 * (D + shadowHeaderCost) < N` automatically
    guarantees `N / P + D + shadowHeaderCost < N` and hence direct Pareto optimality under
    an externally amortized backwards-compatible extension. -/
theorem softFork_direct_pareto_of_threshold (m : NarUpgradeModel)
    (hP : m.concurrency ≥ 2)
    (hsoft : m.legacyBreakageCost = 0)
    (hmaint : m.maintenanceCost = 0)
    (hSize : 2 * (m.treeDepth + m.shadowHeaderCost) < m.artifactSize)
    (hCache : m.mutatedCount * m.treeDepth + m.shadowHeaderCost ≤ m.artifactSize) :
    deltaLegacy m = 0 ∧ isParetoImprovement (welfareVector m) := by
  have hdiv : 2 * (m.artifactSize / m.concurrency) ≤ m.artifactSize :=
    two_mul_div_le m.artifactSize m.concurrency hP
  exact softFork_direct_pareto m hP hsoft hmaint (by omega) hCache

/-- **Backwards-Compatible Maintainer-Grant Bridge Theorem (Zero Legacy Touch)**:
    Even when `maintenanceCost > 0`, under the additive backwards-compatible extension
    (`legacyBreakageCost = 0`) with `P ≥ 2`, an explicit targeted grant
    `[0, -m.maintenanceCost, 0, 0, +m.maintenanceCost]` funded purely by distributed builders
    leaves legacy clients completely untouched (`tau_legacy = 0`, `ΔU_legacy = 0`), compensates
    maintainers to `0`, is strictly budget-balanced, and yields a strict Pareto improvement
    whenever builder surplus exceeds `maintenanceCost` and cache/P2P gains are non-negative. -/
def maintainerGrantTransfer (m : NarUpgradeModel) : List Int :=
  [0, -(m.maintenanceCost : Int), 0, 0, (m.maintenanceCost : Int)]

theorem softFork_maintainer_grant_is_pareto (m : NarUpgradeModel)
    (hP : m.concurrency ≥ 2)
    (hsoft : m.legacyBreakageCost = 0)
    (hBuilder : m.artifactSize / m.concurrency + m.treeDepth + m.shadowHeaderCost +
                  m.maintenanceCost < m.artifactSize)
    (hCache : m.mutatedCount * m.treeDepth + m.shadowHeaderCost ≤ m.artifactSize) :
    isBudgetBalanced (maintainerGrantTransfer m) ∧
    deltaLegacy m = 0 ∧
    isParetoImprovement (applyTransfer (welfareVector m) (maintainerGrantTransfer m)) := by
  have _ : 2 * (m.artifactSize / m.concurrency) ≤ m.artifactSize :=
    two_mul_div_le m.artifactSize m.concurrency hP
  refine ⟨?_, softFork_zero_legacy_loss m hsoft, ?_, ?_⟩
  · simp [isBudgetBalanced, maintainerGrantTransfer, totalNetWelfare]
    omega
  · intro x hx
    simp only [welfareVector, maintainerGrantTransfer, applyTransfer,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · unfold deltaLegacy; omega
    · unfold deltaBuilders; omega
    · unfold deltaCaches; omega
    · unfold deltaP2P; omega
    · unfold deltaMaintainers; omega
  · refine ⟨deltaBuilders m + -(m.maintenanceCost : Int), ?_, ?_⟩
    · simp [welfareVector, maintainerGrantTransfer, applyTransfer]
    · unfold deltaBuilders; omega

/-- Non-triviality check: when overhead dominates a tiny artifact, the upgrade is NOT
    a Kaldor–Hicks improvement (confirming the model honestly penalizes protocol overhead). -/
theorem smallArtifact_not_kaldorHicks (m : NarUpgradeModel)
    (hSmall :
      3 * m.artifactSize ≤
        2 * (m.artifactSize / m.concurrency) + m.mutatedCount * m.treeDepth +
        2 * m.treeDepth + 2 * m.shadowHeaderCost +
        m.legacyBreakageCost + m.maintenanceCost) :
    ¬ isKaldorHicksImprovement (welfareVector m) := by
  unfold isKaldorHicksImprovement
  rw [narUpgrade_totalNetWelfare]
  omega

/-- Concrete realistic Nix store closure upgrade scenario:
    100 MB closure (`N = 100_000_000`), 16 parallel hosts (`P = 16`), 50 mutated files (`k = 50`),
    proof overhead `D = 256`, `.narinfo` shadow header `128` bytes, zero legacy breakage,
    amortized maintenance `500_000` units. -/
def realisticNixUpgrade : NarUpgradeModel where
  artifactSize := 100000000
  concurrency := 16
  mutatedCount := 50
  treeDepth := 256
  shadowHeaderCost := 128
  legacyBreakageCost := 0
  maintenanceCost := 500000

theorem realisticNixUpgrade_kaldorHicks :
    isKaldorHicksImprovement (welfareVector realisticNixUpgrade) := by
  apply narUpgrade_kaldorHicks_threshold
  · decide
  · decide

theorem realisticNixUpgrade_pareto_via_grant :
    isBudgetBalanced (maintainerGrantTransfer realisticNixUpgrade) ∧
    deltaLegacy realisticNixUpgrade = 0 ∧
    isParetoImprovement
      (applyTransfer (welfareVector realisticNixUpgrade)
        (maintainerGrantTransfer realisticNixUpgrade)) := by
  apply softFork_maintainer_grant_is_pareto
  · decide
  · rfl
  · decide
  · decide

end NarDistributed.KaldorHicks
