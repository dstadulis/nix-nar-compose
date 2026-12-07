-- SPDX-License-Identifier: MIT
import NarDistributed.NarSpec
import NarDistributed.FunctionalAnalysis
import NarDistributed.KaldorHicks

/-!
# Distributed Full-Occupancy LLM Builder Fleet & Queueing Analysis

Pure Lean 4.36.0 (`Init`/`Std` only, complete machine-checked kernel proofs,
standard foundational library only) formalization of periodic NAR snapshot generation across a
100%-occupied distributed builder fleet (`openssh`, `libHEIV`, `openssl`,
`ffmpeg`, `llvm-core`, `glibc`, `rust-std`, `zlib`, scaling `4 → 128` hosts).

Core verified results:
1. **`legacy_epoch_latency_lower_bound`** & **`legacy_streaming_lex_first_lower_bound`**:
   Legacy NAR epoch wall-clock latency is bounded below by
   `maxFinishTime + serialHashTime(totalBytes)` both under open-world barrier
   synchronization and even under an omniscient streaming SHA-256 pipeline
   whenever the slowest straggler owns the lexicographically minimal entry.
2. **`narsmt_overlapped_latency_upper_bound`** & **`narsmt_strictly_faster_than_legacy`**:
   Opportunistic MS-SMT (`⊕`) overlaps non-straggler subtree hashing/merges
   with straggler builds, bounding post-straggler finalization to the straggler's
   local subtree hash plus `O(depth)` branch merge.
3. **`lex_first_straggler_zero_progress`** & **`lex_first_openssh_libHEIV_witness`**:
   When the slowest straggler owns the lexicographically minimal entry (e.g.,
   `00-libHEIV` or `a-openssh`), Legacy NAR achieves `0` verified emitted bytes
   before `t_straggler`, whereas `NarSmt` verifies and commits all other hosts'
   bytes before `t_straggler`.
4. **`queue_stability_separation`** (plus Lindley periodic & variable-service
   trace recurrences): There exists a non-empty dispatch-period regime `ΔT`
   where Legacy NAR backlog grows unboundedly (`≥ e * excess` after `e` epochs)
   while `NarSmt` maintains identically zero backlog for every epoch `e`.
5. **`occupancy_cpu_tax_reduction`** & **`fleet_occupancy_kaldorHicks_pareto`**:
   Under 100%-occupied LLM builder hosts with partial churn `k < M`, incremental
   MS-SMT CPU tax is strictly smaller than full legacy re-serialization and
   re-hashing tax, directly preserving strictly higher LLM feature-build
   throughput and generating a Kaldor–Hicks / Pareto welfare surplus via
   `NarDistributed.KaldorHicks`.
-/

namespace NarDistributed.FleetQueueing

open NarDistributed
open NarDistributed.KaldorHicks

/-! ## Section 1: Fleet Workload & Hardware Cost Model -/

/-- A single builder host participating in an orchestrator NAR snapshot epoch. -/
structure HostTask where
  /-- Canonical `nix-archive-1` directory entry produced by this host. -/
  entry : NarEntry
  /-- Wall-clock completion time of this host's local artifact build step. -/
  finishTime : Nat
  /-- Whether this host's artifact mutated since the previous snapshot epoch. -/
  mutated : Bool := true
  deriving Repr

/-- Hardware and protocol timing parameters (in uniform time units, e.g., ns). -/
structure CostParams where
  /-- Sequential SHA-256 hashing cost per byte. -/
  hashCostPerByte : Nat
  /-- `nix-archive-1` serialization cost per byte. -/
  serCostPerByte : Nat
  /-- Cost of a single MS-SMT branch hash/merge operation along a root path. -/
  branchMergeCost : Nat
  /-- MS-SMT depth `D` (`O(log M)` compacted radix or bounded lexicographic depth). -/
  smtDepth : Nat
  deriving DecidableEq, Repr

/-- Exact canonical serialized NAR entry byte length owned by host `h`. -/
def hostBytes (h : HostTask) : Nat :=
  (serializeEntry h.entry).length

theorem hostBytes_ge_160 (h : HostTask) : hostBytes h ≥ 160 :=
  serializeEntry_length_ge_160 h.entry

theorem hostBytes_pos (h : HostTask) : 0 < hostBytes h :=
  serializeEntry_length_pos h.entry

/-- Total serialized directory-entry bytes across a fleet of hosts. -/
def totalHostBytes (hosts : List HostTask) : Nat :=
  (hosts.map hostBytes).sum

theorem totalHostBytes_nil : totalHostBytes [] = 0 := rfl

theorem totalHostBytes_cons (h : HostTask) (hs : List HostTask) :
    totalHostBytes (h :: hs) = hostBytes h + totalHostBytes hs := rfl

theorem totalHostBytes_append (xs ys : List HostTask) :
    totalHostBytes (xs ++ ys) = totalHostBytes xs + totalHostBytes ys := by
  simp [totalHostBytes, List.map_append, List.sum_append]

/-- Exact link to `NarSpec.serializeDirEntries`: `totalHostBytes` equals the
    exact byte length of the serialized directory-entry stream. -/
theorem totalHostBytes_eq_serializeDirEntries (hosts : List HostTask) :
    totalHostBytes hosts = (serializeDirEntries (hosts.map HostTask.entry)).length := by
  rw [serializeDirEntries_length_eq_sum]
  simp only [totalHostBytes, List.map_map, Function.comp_def]
  rfl

theorem totalHostBytes_ge_mul_160 : ∀ (hosts : List HostTask),
    totalHostBytes hosts ≥ hosts.length * 160
  | [] => by simp [totalHostBytes]
  | h :: hs => by
      rw [totalHostBytes_cons, List.length_cons, Nat.succ_mul]
      have h1 := hostBytes_ge_160 h
      have h2 := totalHostBytes_ge_mul_160 hs
      omega

/-- Maximum build completion time (straggler arrival time) across the fleet. -/
def maxFinishTime : List HostTask → Nat
  | [] => 0
  | h :: hs => max h.finishTime (maxFinishTime hs)

theorem le_maxFinishTime : ∀ {h : HostTask} {hosts : List HostTask},
    h ∈ hosts → h.finishTime ≤ maxFinishTime hosts
  | _, [], hm => by cases hm
  | h, x :: xs, hm => by
      simp only [List.mem_cons] at hm
      simp only [maxFinishTime]
      rcases hm with rfl | htail
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_maxFinishTime htail) (Nat.le_max_right _ _)

theorem maxFinishTime_le_of_forall : ∀ {hosts : List HostTask} {B : Nat},
    (∀ h ∈ hosts, h.finishTime ≤ B) → maxFinishTime hosts ≤ B
  | [], _, _ => Nat.zero_le _
  | x :: xs, B, hall => by
      simp only [maxFinishTime]
      have hx := hall x (List.mem_cons_self ..)
      have hxs := maxFinishTime_le_of_forall (fun y hy => hall y (List.mem_cons_of_mem x hy))
      omega

theorem exists_attains_maxFinishTime : ∀ {hosts : List HostTask},
    hosts ≠ [] → ∃ s ∈ hosts, s.finishTime = maxFinishTime hosts
  | [], hne => absurd rfl hne
  | [x], _ => ⟨x, List.mem_cons_self .., by simp [maxFinishTime]⟩
  | x :: y :: rest, _ => by
      rcases exists_attains_maxFinishTime (hosts := y :: rest) (by simp) with ⟨s, hsMem, hsEq⟩
      by_cases hcmp : x.finishTime ≥ maxFinishTime (y :: rest)
      · refine ⟨x, List.mem_cons_self .., ?_⟩
        change x.finishTime = max x.finishTime (maxFinishTime (y :: rest))
        omega
      · refine ⟨s, List.mem_cons_of_mem x hsMem, ?_⟩
        change s.finishTime = max x.finishTime (maxFinishTime (y :: rest))
        omega

/-- Sequential SHA-256 hashing time over `bytes` bytes. -/
def serialHashTime (c : CostParams) (bytes : Nat) : Nat :=
  c.hashCostPerByte * bytes

/-- Sequential serialization time over `bytes` bytes. -/
def serialSerTime (c : CostParams) (bytes : Nat) : Nat :=
  c.serCostPerByte * bytes

/-- Cost of merging a single host's local subtree into an MS-SMT of depth `D`. -/
def smtBranchMergeTime (c : CostParams) : Nat :=
  c.smtDepth * c.branchMergeCost

/-- Wall-clock completion time of host `h`'s local subtree hash and MS-SMT merge. -/
def hostReadyTime (c : CostParams) (h : HostTask) : Nat :=
  h.finishTime + serialHashTime c (hostBytes h) + smtBranchMergeTime c

/-! ## Section 2: Legacy NAR Epoch Latency Lower Bound vs. Overlapped MS-SMT Upper Bound -/

/-- A causally valid sequential SHA-256 hashing schedule over an ordered host list
    `hosts`, modeling the Merkle–Damgård sequential chain forced by
    `FunctionalAnalysis.md_no_combiner_of_entanglement`:
    - `startTime i`: wall-clock time when hashing of entry `i` starts;
    - `endTime i`: wall-clock time when hashing of entry `i` finishes;
    - `epochEnd`: wall-clock time when the full epoch `narHash` is finalized. -/
structure SequentialHashSchedule (c : CostParams) (hosts : List HostTask) where
  startTime : Nat → Nat
  endTime : Nat → Nat
  epochEnd : Nat
  /-- Each entry cannot be hashed before its producing host finishes building. -/
  build_before_hash :
    ∀ (i : Nat) (h : HostTask), hosts[i]? = some h → h.finishTime ≤ startTime i
  /-- Merkle–Damgård sequential dependency: entry `i + 1` awaits entry `i`'s state. -/
  md_chain :
    ∀ (i : Nat), i + 1 < hosts.length → endTime i ≤ startTime (i + 1)
  /-- Each entry requires at least `serialHashTime c (hostBytes h)` hashing work. -/
  hash_work :
    ∀ (i : Nat) (h : HostTask), hosts[i]? = some h →
      startTime i + serialHashTime c (hostBytes h) ≤ endTime i
  /-- The epoch completes no earlier than every entry's hash finishes (and no earlier
      than `maxFinishTime` if empty). -/
  epoch_after_all :
    (∀ (i : Nat), i < hosts.length → endTime i ≤ epochEnd) ∧ maxFinishTime hosts ≤ epochEnd

/-- Barrier-synchronized Legacy NAR schedule (forced in open-world discovery by
    `FunctionalAnalysis.open_world_offset_uncomputable`): sequential `narHash`
    begins only after all hosts finish and global directory closure is known. -/
structure LegacyBarrierSchedule (c : CostParams) (hosts : List HostTask)
    extends SequentialHashSchedule c hosts where
  barrier_before_hash :
    hosts ≠ [] → maxFinishTime hosts ≤ startTime 0

/-- Helper: cumulative sequential hashing work across a prefix of `k` entries. -/
private theorem seq_schedule_prefix_bound {c : CostParams} {hosts : List HostTask}
    (sched : SequentialHashSchedule c hosts) :
    ∀ (k : Nat), k < hosts.length →
      sched.startTime 0 + serialHashTime c (totalHostBytes (hosts.take (k + 1))) ≤
        sched.endTime k
  | 0, hk => by
      cases hget : hosts[0]? with
      | none =>
          have := List.getElem?_eq_none_iff.mp hget
          omega
      | some h0 =>
          have htake : hosts.take 1 = [h0] := by
            cases hosts with
            | nil => simp at hk
            | cons x xs =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
                subst hget
                rfl
          rw [htake]
          have hw := sched.hash_work 0 h0 hget
          simpa [totalHostBytes, serialHashTime] using hw
  | k + 1, hk => by
      have hk' : k < hosts.length := by omega
      have ih := seq_schedule_prefix_bound sched k hk'
      have hchain := sched.md_chain k hk
      cases hget : hosts[k + 1]? with
      | none =>
          have := List.getElem?_eq_none_iff.mp hget
          omega
      | some hk1 =>
          have hw := sched.hash_work (k + 1) hk1 hget
          have htake : hosts.take (k + 2) = hosts.take (k + 1) ++ [hk1] :=
            List.take_succ_eq_append_getElem hk ▸ by
              have hval : hosts[k + 1] = hk1 := by
                have := List.getElem?_eq_getElem hk
                rw [this] at hget
                exact Option.some.inj hget
              rw [hval]
          rw [htake, totalHostBytes_append]
          simp only [totalHostBytes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero, serialHashTime, Nat.mul_add] at ih hw ⊢
          omega

/-- **Theorem 1 (`legacy_epoch_latency_lower_bound`)**:
    Any causally valid barrier-synchronized Legacy NAR schedule has wall-clock
    epoch latency at least `maxFinishTime hosts + serialHashTime c (totalHostBytes hosts)`
    — sequential `SHA-256` over the full NAR byte stream cannot overlap with
    straggler compile latency. -/
theorem legacy_epoch_latency_lower_bound (c : CostParams) (hosts : List HostTask)
    (sched : LegacyBarrierSchedule c hosts) :
    maxFinishTime hosts + serialHashTime c (totalHostBytes hosts) ≤ sched.epochEnd := by
  cases hosts with
  | nil =>
      simp [maxFinishTime, totalHostBytes, serialHashTime]
  | cons h0 rest =>
      have hne : (h0 :: rest) ≠ [] := by simp
      have hbar : maxFinishTime (h0 :: rest) ≤ sched.startTime 0 :=
        sched.barrier_before_hash hne
      have hlen : rest.length < (h0 :: rest).length := by simp
      have hpref := seq_schedule_prefix_bound sched.toSequentialHashSchedule rest.length hlen
      have htake : (h0 :: rest).take (rest.length + 1) = h0 :: rest :=
        List.take_of_length_le (by simp)
      rw [htake] at hpref
      have hend : sched.endTime rest.length ≤ sched.epochEnd :=
        sched.epoch_after_all.1 rest.length hlen
      omega

/-- **Stronger Streaming Lower Bound (`legacy_streaming_lex_first_lower_bound`)**:
    EVEN WITHOUT a global open-world barrier (i.e., an omniscient streaming Legacy
    NAR pipeline), whenever the slowest straggler `h0` sits at lexicographic index `0`,
    ANY causally valid sequential SHA-256 schedule STILL suffers the exact full
    lower bound `maxFinishTime + serialHashTime(totalBytes)`. -/
theorem legacy_streaming_lex_first_lower_bound (c : CostParams)
    (h0 : HostTask) (rest : List HostTask)
    (hstraggler : h0.finishTime = maxFinishTime (h0 :: rest))
    (sched : SequentialHashSchedule c (h0 :: rest)) :
    maxFinishTime (h0 :: rest) + serialHashTime c (totalHostBytes (h0 :: rest)) ≤
      sched.epochEnd := by
  have hbuild0 : h0.finishTime ≤ sched.startTime 0 :=
    sched.build_before_hash 0 h0 rfl
  have hlen : rest.length < (h0 :: rest).length := by simp
  have hpref := seq_schedule_prefix_bound sched rest.length hlen
  have htake : (h0 :: rest).take (rest.length + 1) = h0 :: rest :=
    List.take_of_length_le (by simp)
  rw [htake] at hpref
  have hend : sched.endTime rest.length ≤ sched.epochEnd :=
    sched.epoch_after_all.1 rest.length hlen
  omega

/-- Canonical Legacy NAR epoch latency (matching the tight lower bound). -/
def legacyEpochLatency (c : CostParams) (hosts : List HostTask) : Nat :=
  maxFinishTime hosts + serialHashTime c (totalHostBytes hosts)

/-- Opportunistic MS-SMT (`⊕`) epoch wall-clock latency: each host `h` hashes its
    own subtree and merges commutatively/associatively as soon as `h.finishTime`
    arrives, overlapping non-straggler hashing & merges with straggler builds. -/
def narSmtEpochLatency (c : CostParams) : List HostTask → Nat
  | [] => 0
  | h :: hs => max (hostReadyTime c h) (narSmtEpochLatency c hs)

theorem narSmtEpochLatency_le_of_forall (c : CostParams) :
    ∀ {hosts : List HostTask} {B : Nat},
      (∀ h ∈ hosts, hostReadyTime c h ≤ B) → narSmtEpochLatency c hosts ≤ B
  | [], _, _ => Nat.zero_le _
  | x :: xs, B, hall => by
      simp only [narSmtEpochLatency]
      have hx := hall x (List.mem_cons_self ..)
      have hxs := narSmtEpochLatency_le_of_forall c (fun y hy => hall y (List.mem_cons_of_mem x hy))
      omega

/-- **Theorem 2 (`narsmt_overlapped_latency_upper_bound`)**:
    When opportunistic MS-SMT (`⊕`) overlaps non-straggler subtree hashing/merges
    with the straggler `s`'s build (so every non-straggler finishes its local hash
    and branch merge by the time `s` finishes its own local finalization), the
    entire epoch completes by `maxFinishTime + serialHashTime(stragglerBytes) + O(depth)`. -/
theorem narsmt_overlapped_latency_upper_bound (c : CostParams) (hosts : List HostTask)
    (s : HostTask) (_hs : s ∈ hosts)
    (hmax : s.finishTime = maxFinishTime hosts)
    (hoverlap : ∀ h ∈ hosts, h ≠ s → hostReadyTime c h ≤ hostReadyTime c s) :
    narSmtEpochLatency c hosts ≤
      maxFinishTime hosts + serialHashTime c (hostBytes s) + smtBranchMergeTime c := by
  have htarget : hostReadyTime c s =
      maxFinishTime hosts + serialHashTime c (hostBytes s) + smtBranchMergeTime c := by
    simp [hostReadyTime, hmax]
  rw [← htarget]
  apply narSmtEpochLatency_le_of_forall
  intro h hh
  by_cases heq : h = s
  · subst heq; exact Nat.le_refl _
  · exact hoverlap h hh heq

/-- Unconditional worst-case MS-SMT upper bound (no straggler-overlap assumption):
    even under perfectly symmetric builds, post-build finalization is bounded by
    the single largest host's local subtree hash + `O(depth)` merge, never the sum. -/
def maxSubtreeBytes : List HostTask → Nat
  | [] => 0
  | h :: hs => max (hostBytes h) (maxSubtreeBytes hs)

theorem hostBytes_le_maxSubtreeBytes : ∀ {h : HostTask} {hosts : List HostTask},
    h ∈ hosts → hostBytes h ≤ maxSubtreeBytes hosts
  | _, [], hm => by cases hm
  | _, x :: xs, hm => by
      simp only [List.mem_cons] at hm
      simp only [maxSubtreeBytes]
      rcases hm with rfl | htail
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (hostBytes_le_maxSubtreeBytes htail) (Nat.le_max_right _ _)

theorem narsmt_unconditional_upper_bound (c : CostParams) (hosts : List HostTask) :
    narSmtEpochLatency c hosts ≤
      maxFinishTime hosts + serialHashTime c (maxSubtreeBytes hosts) + smtBranchMergeTime c := by
  apply narSmtEpochLatency_le_of_forall
  intro h hh
  have hf := le_maxFinishTime hh
  have hb := hostBytes_le_maxSubtreeBytes hh
  have hmul : serialHashTime c (hostBytes h) ≤ serialHashTime c (maxSubtreeBytes hosts) :=
    Nat.mul_le_mul_left c.hashCostPerByte hb
  unfold hostReadyTime
  omega

/-- Strict latency separation corollary: whenever the `O(depth)` MS-SMT branch merge
    overhead is smaller than serially hashing all non-straggler hosts' bytes,
    opportunistic MS-SMT is strictly faster than Legacy NAR. -/
theorem narsmt_strictly_faster_than_legacy (c : CostParams)
    (s : HostTask) (others : List HostTask)
    (hmax : s.finishTime = maxFinishTime (s :: others))
    (hoverlap : ∀ h ∈ s :: others, h ≠ s → hostReadyTime c h ≤ hostReadyTime c s)
    (hoverhead : smtBranchMergeTime c < serialHashTime c (totalHostBytes others)) :
    narSmtEpochLatency c (s :: others) < legacyEpochLatency c (s :: others) := by
  have hub := narsmt_overlapped_latency_upper_bound c (s :: others) s
    (List.mem_cons_self ..) hmax hoverlap
  have hleg : legacyEpochLatency c (s :: others) =
      maxFinishTime (s :: others) + serialHashTime c (hostBytes s) +
        serialHashTime c (totalHostBytes others) := by
    simp only [legacyEpochLatency, totalHostBytes_cons, serialHashTime, Nat.mul_add]
    omega
  omega

/-! ### Multi-Host Parallel Tree-Reduction Merge Depth (`FunctionalAnalysis.ceilLog2`) -/

/-- Wall-clock completion time of host `h`'s local build + local subtree hash
    (before multi-host parallel binary reduction-tree merging). -/
def hostLocalLeafTime (c : CostParams) (h : HostTask) : Nat :=
  h.finishTime + serialHashTime c (hostBytes h)

/-- Maximum local leaf-completion time across the fleet. -/
def maxLocalLeafTime (c : CostParams) : List HostTask → Nat
  | [] => 0
  | h :: hs => max (hostLocalLeafTime c h) (maxLocalLeafTime c hs)

theorem maxLocalLeafTime_le_of_forall (c : CostParams) :
    ∀ {hosts : List HostTask} {B : Nat},
      (∀ h ∈ hosts, hostLocalLeafTime c h ≤ B) → maxLocalLeafTime c hosts ≤ B
  | [], _, _ => Nat.zero_le _
  | x :: xs, B, hall => by
      simp only [maxLocalLeafTime]
      have hx := hall x (List.mem_cons_self ..)
      have hxs := maxLocalLeafTime_le_of_forall c (fun y hy => hall y (List.mem_cons_of_mem x hy))
      omega

theorem maxSubtreeBytes_le_totalHostBytes : ∀ (hosts : List HostTask),
    maxSubtreeBytes hosts ≤ totalHostBytes hosts
  | [] => Nat.zero_le _
  | h :: hs => by
      simp only [maxSubtreeBytes, totalHostBytes_cons]
      have ih := maxSubtreeBytes_le_totalHostBytes hs
      omega

/-- Multi-host parallel reduction-tree MS-SMT epoch latency:
    concurrent local subtree builds & hashes (`maxLocalLeafTime`) followed by
    `ceilLog2 hosts.length` parallel binary reduction-tree merge levels (connecting
    directly to `FunctionalAnalysis.ceilLog2` and `FunctionalAnalysis.treeSpan_le_log`). -/
def narSmtTreeEpochLatency (c : CostParams) (hosts : List HostTask) : Nat :=
  maxLocalLeafTime c hosts + ceilLog2 hosts.length * smtBranchMergeTime c

/-- Unconditional logarithmic upper bound on multi-host tree-reduction MS-SMT latency
    (holds for arbitrary symmetric or skewed fleets via `FunctionalAnalysis.treeSpan_le_log`). -/
theorem narSmtTreeEpochLatency_log_upper_bound (c : CostParams) (hosts : List HostTask)
    (hne : 1 ≤ hosts.length) :
    narSmtTreeEpochLatency c hosts ≤
      maxFinishTime hosts + serialHashTime c (maxSubtreeBytes hosts) +
        (Nat.log2 hosts.length + 1) * smtBranchMergeTime c := by
  have hleaf : maxLocalLeafTime c hosts ≤
      maxFinishTime hosts + serialHashTime c (maxSubtreeBytes hosts) := by
    apply maxLocalLeafTime_le_of_forall
    intro h hh
    have hf := le_maxFinishTime hh
    have hb := hostBytes_le_maxSubtreeBytes hh
    have hmul : serialHashTime c (hostBytes h) ≤ serialHashTime c (maxSubtreeBytes hosts) :=
      Nat.mul_le_mul_left c.hashCostPerByte hb
    unfold hostLocalLeafTime
    omega
  have hlog : ceilLog2 hosts.length ≤ Nat.log2 hosts.length + 1 :=
    treeSpan_le_log hosts.length hne
  have hmerge : ceilLog2 hosts.length * smtBranchMergeTime c ≤
      (Nat.log2 hosts.length + 1) * smtBranchMergeTime c :=
    Nat.mul_le_mul_right (smtBranchMergeTime c) hlog
  unfold narSmtTreeEpochLatency
  omega

/-- Overlapped straggler upper bound accounting for full `ceilLog2 M` multi-host
    parallel reduction-tree merge depth. -/
theorem narSmtTreeEpochLatency_overlapped_upper_bound (c : CostParams)
    (hosts : List HostTask) (s : HostTask) (_hs : s ∈ hosts)
    (hmax : s.finishTime = maxFinishTime hosts)
    (hoverlap : ∀ h ∈ hosts, h ≠ s → hostLocalLeafTime c h ≤ hostLocalLeafTime c s) :
    narSmtTreeEpochLatency c hosts ≤
      maxFinishTime hosts + serialHashTime c (hostBytes s) +
        ceilLog2 hosts.length * smtBranchMergeTime c := by
  have hleaf : maxLocalLeafTime c hosts ≤ hostLocalLeafTime c s := by
    apply maxLocalLeafTime_le_of_forall
    intro h hh
    by_cases heq : h = s
    · subst heq; exact Nat.le_refl _
    · exact hoverlap h hh heq
  unfold narSmtTreeEpochLatency
  unfold hostLocalLeafTime at hleaf
  omega

/-- Strict latency speedup under full `ceilLog2 M` multi-host parallel tree-reduction
    merge depth (straggler-overlapped fleet). -/
theorem narsmt_tree_reduction_strictly_faster_than_legacy (c : CostParams)
    (s : HostTask) (others : List HostTask)
    (hmax : s.finishTime = maxFinishTime (s :: others))
    (hoverlap : ∀ h ∈ s :: others, h ≠ s → hostLocalLeafTime c h ≤ hostLocalLeafTime c s)
    (hoverhead :
      ceilLog2 (s :: others).length * smtBranchMergeTime c <
        serialHashTime c (totalHostBytes others)) :
    narSmtTreeEpochLatency c (s :: others) < legacyEpochLatency c (s :: others) := by
  have hub := narSmtTreeEpochLatency_overlapped_upper_bound c (s :: others) s
    (List.mem_cons_self ..) hmax hoverlap
  have hleg : legacyEpochLatency c (s :: others) =
      maxFinishTime (s :: others) + serialHashTime c (hostBytes s) +
        serialHashTime c (totalHostBytes others) := by
    simp only [legacyEpochLatency, totalHostBytes_cons, serialHashTime, Nat.mul_add]
    omega
  omega

/-- Unconditional symmetric-fleet speedup under full `ceilLog2 M` multi-host parallel
    tree-reduction merge depth (requires NO straggler-overlap assumption at all). -/
theorem narsmt_tree_reduction_symmetric_faster_than_legacy (c : CostParams)
    (hosts : List HostTask)
    (hoverhead :
      ceilLog2 hosts.length * smtBranchMergeTime c <
        serialHashTime c (totalHostBytes hosts - maxSubtreeBytes hosts)) :
    narSmtTreeEpochLatency c hosts < legacyEpochLatency c hosts := by
  have hleaf : maxLocalLeafTime c hosts ≤
      maxFinishTime hosts + serialHashTime c (maxSubtreeBytes hosts) := by
    apply maxLocalLeafTime_le_of_forall
    intro h hh
    have hf := le_maxFinishTime hh
    have hb := hostBytes_le_maxSubtreeBytes hh
    have hmul : serialHashTime c (hostBytes h) ≤ serialHashTime c (maxSubtreeBytes hosts) :=
      Nat.mul_le_mul_left c.hashCostPerByte hb
    unfold hostLocalLeafTime
    omega
  have hsub : maxSubtreeBytes hosts ≤ totalHostBytes hosts :=
    maxSubtreeBytes_le_totalHostBytes hosts
  have hsplit : totalHostBytes hosts =
      maxSubtreeBytes hosts + (totalHostBytes hosts - maxSubtreeBytes hosts) := by omega
  have hhash : serialHashTime c (totalHostBytes hosts) =
      serialHashTime c (maxSubtreeBytes hosts) +
      serialHashTime c (totalHostBytes hosts - maxSubtreeBytes hosts) := by
    unfold serialHashTime
    rw [← Nat.mul_add, ← hsplit]
  have hleg : legacyEpochLatency c hosts =
      maxFinishTime hosts + serialHashTime c (maxSubtreeBytes hosts) +
        serialHashTime c (totalHostBytes hosts - maxSubtreeBytes hosts) := by
    unfold legacyEpochLatency
    omega
  unfold narSmtTreeEpochLatency
  omega

/-! ## Section 3: Lexicographically-First Straggler Head-of-Line Blocking -/

/-- Stable lexicographic insertion of a `HostTask` by `NarSpec.byteListLe` entry name. -/
def insertHostTask (h : HostTask) : List HostTask → List HostTask
  | [] => [h]
  | x :: xs =>
      if byteListLe h.entry.1 x.entry.1 then h :: x :: xs
      else x :: insertHostTask h xs

/-- Canonical unsigned-byte lexicographic sort of a distributed host fleet. -/
def sortHostTasks : List HostTask → List HostTask
  | [] => []
  | h :: hs => insertHostTask h (sortHostTasks hs)

private theorem insertHostTask_mem_iff (h y : HostTask) :
    ∀ (hs : List HostTask), y ∈ insertHostTask h hs ↔ y = h ∨ y ∈ hs
  | [] => by simp [insertHostTask]
  | x :: xs => by
      unfold insertHostTask
      split
      · simp
      · rw [List.mem_cons, insertHostTask_mem_iff h y xs, List.mem_cons]
        constructor
        · rintro (rfl | rfl | hy)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hy)
        · rintro (rfl | rfl | hy)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hy)

private theorem sortHostTasks_mem_iff (y : HostTask) :
    ∀ (hs : List HostTask), y ∈ sortHostTasks hs ↔ y ∈ hs
  | [] => by simp [sortHostTasks]
  | x :: xs => by
      simp [sortHostTasks, insertHostTask_mem_iff, sortHostTasks_mem_iff y xs]

/-- Any host `s` whose entry name is strictly lexicographically smaller than all
    other distinct-named entries in `hosts` is forced to position `0` of
    `sortHostTasks hosts`, regardless of network arrival order. -/
theorem sortHostTasks_head_of_lex_min :
    ∀ (hosts : List HostTask) (s : HostTask),
      s ∈ hosts →
      (∀ h ∈ hosts, h.entry.1 ≠ s.entry.1 → byteListLt s.entry.1 h.entry.1 = true) →
      (∀ h ∈ hosts, h.entry.1 = s.entry.1 → h.finishTime = s.finishTime) →
      ∃ h0 tail,
        sortHostTasks hosts = h0 :: tail ∧
        h0.entry.1 = s.entry.1 ∧
        h0.finishTime = s.finishTime
  | [], _, hs, _, _ => by cases hs
  | x :: xs, s, hs, hmin, heqFin => by
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hsTail
      · cases hsort : sortHostTasks xs with
        | nil =>
            exact ⟨s, [], by simp [sortHostTasks, hsort, insertHostTask], rfl, rfl⟩
        | cons y ys =>
            have hyIn : y ∈ xs := (sortHostTasks_mem_iff y xs).mp (by rw [hsort]; simp)
            have hle : byteListLe s.entry.1 y.entry.1 = true := by
              by_cases hne : y.entry.1 = s.entry.1
              · rw [hne]; exact byteListLe_refl _
              · exact byteListLe_of_lt (hmin y (List.mem_cons_of_mem s hyIn) hne)
            refine ⟨s, y :: ys, ?_, rfl, rfl⟩
            simp [sortHostTasks, hsort, insertHostTask, hle]
      · have hrec := sortHostTasks_head_of_lex_min xs s hsTail
          (fun h hh hne => hmin h (List.mem_cons_of_mem x hh) hne)
          (fun h hh heq => heqFin h (List.mem_cons_of_mem x hh) heq)
        rcases hrec with ⟨h0, tail, hsortEq, h0Name, h0Fin⟩
        by_cases hxeq : x.entry.1 = s.entry.1
        · have hxFin : x.finishTime = s.finishTime := heqFin x (List.mem_cons_self ..) hxeq
          unfold sortHostTasks
          rw [hsortEq]
          unfold insertHostTask
          split
          · exact ⟨x, h0 :: tail, rfl, hxeq, hxFin⟩
          · exact ⟨h0, insertHostTask x tail, rfl, h0Name, h0Fin⟩
        · have hlt : byteListLt h0.entry.1 x.entry.1 = true := by
            rw [h0Name]
            exact hmin x (List.mem_cons_self ..) hxeq
          have hnle : byteListLe x.entry.1 h0.entry.1 = false := by
            simp [byteListLe, hlt]
          refine ⟨h0, insertHostTask x tail, ?_, h0Name, h0Fin⟩
          simp [sortHostTasks, hsortEq, insertHostTask, hnle]

/-- Bytes verified and emitted by Legacy NAR strictly before wall-clock time `t`:
    constrained to the longest contiguous lexicographically-sorted prefix whose
    producing hosts have all finished strictly before `t`. -/
def legacyVerifiedBytesBefore (hosts : List HostTask) (t : Nat) : Nat :=
  (((sortHostTasks hosts).takeWhile (fun h => decide (h.finishTime < t))).map hostBytes).sum

/-- Bytes verified and committed into the opportunistic MS-SMT strictly before
    wall-clock time `t`: every host whose build + local subtree commit finished
    before `t` contributes regardless of lexicographic position. -/
def narSmtVerifiedBytesBefore (c : CostParams) (hosts : List HostTask) (t : Nat) : Nat :=
  ((hosts.filter (fun h => decide (hostReadyTime c h < t))).map hostBytes).sum

/-- **Theorem 3 (`lex_first_straggler_zero_progress`)**:
    When the slowest straggler `s` owns the lexicographically minimal entry in
    ANY arrival order `hosts` (containing `s` and non-straggler peers `others`),
    Legacy NAR's canonical lexicographic sorting forces `s` to position `0`,
    achieving **0** verified emitted bytes strictly before `t_straggler = s.finishTime`,
    whereas opportunistic `NarSmt` verifies and commits **100%** of all other
    hosts' bytes (`totalHostBytes others`) strictly before `t_straggler`! -/
theorem lex_first_straggler_zero_progress (c : CostParams)
    (s : HostTask) (others : List HostTask)
    (hlexMin : ∀ h ∈ others, byteListLt s.entry.1 h.entry.1 = true)
    (hothersReady : ∀ h ∈ others, hostReadyTime c h < s.finishTime) :
    legacyVerifiedBytesBefore (s :: others) s.finishTime = 0 ∧
    narSmtVerifiedBytesBefore c (s :: others) s.finishTime = totalHostBytes others ∧
    (others ≠ [] → 0 < narSmtVerifiedBytesBefore c (s :: others) s.finishTime) := by
  have hhead : ∃ h0 tail,
      sortHostTasks (s :: others) = h0 :: tail ∧
      h0.entry.1 = s.entry.1 ∧
      h0.finishTime = s.finishTime := by
    apply sortHostTasks_head_of_lex_min (s :: others) s (List.mem_cons_self ..)
    · intro h hh hne
      simp only [List.mem_cons] at hh
      rcases hh with rfl | htail
      · exact absurd rfl hne
      · exact hlexMin h htail
    · intro h hh heq
      simp only [List.mem_cons] at hh
      rcases hh with rfl | htail
      · rfl
      · have hlt := hlexMin h htail
        rw [heq, byteListLt_irrefl] at hlt
        contradiction
  rcases hhead with ⟨h0, tail, hsortEq, _, h0Fin⟩
  have hleg : legacyVerifiedBytesBefore (s :: others) s.finishTime = 0 := by
    simp [legacyVerifiedBytesBefore, hsortEq, h0Fin]
  have hsNotReady : ¬ (hostReadyTime c s < s.finishTime) := by
    unfold hostReadyTime
    omega
  have hfilterOthers :
      others.filter (fun h => decide (hostReadyTime c h < s.finishTime)) = others :=
    List.filter_eq_self.mpr (fun h hh => decide_eq_true (hothersReady h hh))
  have hsmt : narSmtVerifiedBytesBefore c (s :: others) s.finishTime = totalHostBytes others := by
    simp only [narSmtVerifiedBytesBefore, List.filter_cons, decide_eq_true_eq,
      hsNotReady, ↓reduceIte, hfilterOthers, totalHostBytes]
  refine ⟨hleg, hsmt, ?_⟩
  intro hne
  rw [hsmt]
  cases others with
  | nil => exact absurd rfl hne
  | cons x xs =>
      rw [totalHostBytes_cons]
      have hx := hostBytes_pos x
      omega

/-- Arrival-order-independent Head-of-Line blocking corollary: for ANY arrival
    permutation `hosts` containing a unique lex-minimal straggler `s`, Legacy NAR
    still emits `0` verified bytes before `s.finishTime`. -/
theorem lex_first_straggler_zero_progress_any_order
    (hosts : List HostTask) (s : HostTask)
    (hs : s ∈ hosts)
    (hlexMin : ∀ h ∈ hosts, h.entry.1 ≠ s.entry.1 → byteListLt s.entry.1 h.entry.1 = true)
    (huniqFin : ∀ h ∈ hosts, h.entry.1 = s.entry.1 → h.finishTime = s.finishTime) :
    legacyVerifiedBytesBefore hosts s.finishTime = 0 := by
  rcases sortHostTasks_head_of_lex_min hosts s hs hlexMin huniqFin with
    ⟨h0, tail, hsortEq, _, h0Fin⟩
  simp [legacyVerifiedBytesBefore, hsortEq, h0Fin]

/-- Concrete realistic builder-fleet witness (`00-libHEIV` straggler blocking
    `a-openssh`, `openssl`, `zlib`): Legacy NAR emits `0` bytes before `t = 10000`,
    while `NarSmt` verifies and commits all 3 peer hosts (`> 480` bytes) ahead of time. -/
theorem lex_first_openssh_libHEIV_witness :
    let c : CostParams := ⟨1, 1, 2, 16⟩
    let hLibHEIV : HostTask :=
      ⟨(charListBytes ['0','0','-','l','i','b','H','E','I','V'], .regular false [1, 2, 3, 4]), 10000, true⟩
    let hOpenSSH : HostTask :=
      ⟨(charListBytes ['a','-','o','p','e','n','s','s','h'], .regular true [5, 6, 7, 8]), 1000, true⟩
    let hOpenSSL : HostTask :=
      ⟨(charListBytes ['o','p','e','n','s','s','l'], .regular false [9, 10]), 1200, true⟩
    let hZlib : HostTask :=
      ⟨(charListBytes ['z','l','i','b'], .regular false [11]), 1100, true⟩
    let fleet : List HostTask := [hLibHEIV, hOpenSSH, hOpenSSL, hZlib]
    (fleet.map HostTask.entry).Pairwise (fun a b => byteListLt a.1 b.1 = true) ∧
    legacyVerifiedBytesBefore fleet hLibHEIV.finishTime = 0 ∧
    narSmtVerifiedBytesBefore c fleet hLibHEIV.finishTime =
      totalHostBytes [hOpenSSH, hOpenSSL, hZlib] ∧
    narSmtVerifiedBytesBefore c fleet hLibHEIV.finishTime ≥ 480 := by
  intro c hLibHEIV hOpenSSH hOpenSSL hZlib fleet
  have hlt1 : byteListLt hLibHEIV.entry.1 hOpenSSH.entry.1 = true := by decide
  have hlt2 : byteListLt hLibHEIV.entry.1 hOpenSSL.entry.1 = true := by decide
  have hlt3 : byteListLt hLibHEIV.entry.1 hZlib.entry.1 = true := by decide
  have hlt4 : byteListLt hOpenSSH.entry.1 hOpenSSL.entry.1 = true := by decide
  have hlt5 : byteListLt hOpenSSH.entry.1 hZlib.entry.1 = true := by decide
  have hlt6 : byteListLt hOpenSSL.entry.1 hZlib.entry.1 = true := by decide
  have hpw : (fleet.map HostTask.entry).Pairwise (fun a b => byteListLt a.1 b.1 = true) := by
    simp only [fleet, List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨hlt1, hlt2, hlt3⟩, ⟨hlt4, hlt5⟩, hlt6, ⟨fun _ h => h.elim, List.Pairwise.nil⟩⟩
  have hbSSH : hostBytes hOpenSSH = 232 := by
    unfold hostBytes hOpenSSH; simp only [serializeEntry, serializeObj, List.length_append]; decide
  have hbSSL : hostBytes hOpenSSL = 192 := by
    unfold hostBytes hOpenSSL; simp only [serializeEntry, serializeObj, List.length_append]; decide
  have hbZ : hostBytes hZlib = 192 := by
    unfold hostBytes hZlib; simp only [serializeEntry, serializeObj, List.length_append]; decide
  have hothersReady : ∀ h ∈ [hOpenSSH, hOpenSSL, hZlib], hostReadyTime c h < hLibHEIV.finishTime := by
    intro h hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · simp only [hostReadyTime, serialHashTime, smtBranchMergeTime, c, hbSSH, hOpenSSH, hLibHEIV]; omega
    · simp only [hostReadyTime, serialHashTime, smtBranchMergeTime, c, hbSSL, hOpenSSL, hLibHEIV]; omega
    · simp only [hostReadyTime, serialHashTime, smtBranchMergeTime, c, hbZ, hZlib, hLibHEIV]; omega
  have hlexMin : ∀ h ∈ [hOpenSSH, hOpenSSL, hZlib], byteListLt hLibHEIV.entry.1 h.entry.1 = true := by
    intro h hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact hlt1
    · exact hlt2
    · exact hlt3
  have hmain := lex_first_straggler_zero_progress c hLibHEIV [hOpenSSH, hOpenSSL, hZlib]
    hlexMin hothersReady
  have hge480 : totalHostBytes [hOpenSSH, hOpenSSL, hZlib] ≥ 480 := by
    have := totalHostBytes_ge_mul_160 [hOpenSSH, hOpenSSL, hZlib]
    simpa using this
  exact ⟨hpw, hmain.1, hmain.2.1, by rw [hmain.2.1]; exact hge480⟩

/-! ## Section 4: Periodic Dispatch Queueing Instability Separation -/

/-- Lindley queueing backlog after `e` periodic orchestrator epoch dispatches
    at cadence `ΔT` with per-epoch service time `serviceTime`. -/
def epochBacklog (serviceTime dispatchPeriod : Nat) : Nat → Nat
  | 0 => 0
  | e + 1 => (epochBacklog serviceTime dispatchPeriod e + serviceTime) - dispatchPeriod

/-- Stable regime (`ρ = S / ΔT ≤ 1`): zero queue backlog for every epoch `e`. -/
theorem epochBacklog_stable_zero {S ΔT : Nat} (hstable : S ≤ ΔT) :
    ∀ (e : Nat), epochBacklog S ΔT e = 0
  | 0 => rfl
  | e + 1 => by
      simp only [epochBacklog, epochBacklog_stable_zero hstable e]
      omega

/-- Unstable regime (`ρ = S / ΔT > 1`): backlog grows linearly and unboundedly
    as `e * (S - ΔT)` after `e` periodic dispatches. -/
theorem epochBacklog_unstable_exact {S ΔT : Nat} (hunstable : ΔT < S) :
    ∀ (e : Nat), epochBacklog S ΔT e = e * (S - ΔT)
  | 0 => by simp [epochBacklog]
  | e + 1 => by
      rw [epochBacklog, epochBacklog_unstable_exact hunstable e, Nat.succ_mul]
      omega

/-- Lindley backlog over a variable-service multi-epoch trace (e.g., stochastic
    Pareto straggler realizations across epochs). -/
def traceBacklog (services : List Nat) (ΔT : Nat) : Nat :=
  services.foldl (fun b s => (b + s) - ΔT) 0

private theorem traceBacklog_foldl_zero {ΔT : Nat} :
    ∀ (ss : List Nat), (∀ s ∈ ss, s ≤ ΔT) →
      ss.foldl (fun b s => (b + s) - ΔT) 0 = 0
  | [], _ => rfl
  | s :: rest, hall => by
      simp only [List.foldl_cons]
      have hs : s ≤ ΔT := hall s (List.mem_cons_self ..)
      have h0 : (0 + s) - ΔT = 0 := by omega
      rw [h0]
      exact traceBacklog_foldl_zero rest (fun x hx => hall x (List.mem_cons_of_mem s hx))

theorem traceBacklog_stable_zero {services : List Nat} {ΔT : Nat}
    (hall : ∀ s ∈ services, s ≤ ΔT) :
    traceBacklog services ΔT = 0 :=
  traceBacklog_foldl_zero services hall

private theorem traceBacklog_foldl_lower {ΔT excess : Nat} :
    ∀ (ss : List Nat) (b0 : Nat), (∀ s ∈ ss, ΔT + excess ≤ s) →
      b0 + ss.length * excess ≤ ss.foldl (fun b s => (b + s) - ΔT) b0
  | [], b0, _ => by simp
  | s :: rest, b0, hall => by
      simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
      have hs : ΔT + excess ≤ s := hall s (List.mem_cons_self ..)
      have hstep : b0 + excess ≤ (b0 + s) - ΔT := by omega
      have ih := traceBacklog_foldl_lower rest ((b0 + s) - ΔT)
        (fun x hx => hall x (List.mem_cons_of_mem s hx))
      omega

theorem traceBacklog_unstable_lower_bound {services : List Nat} {ΔT excess : Nat}
    (hall : ∀ s ∈ services, ΔT + excess ≤ s) :
    services.length * excess ≤ traceBacklog services ΔT := by
  have h := traceBacklog_foldl_lower services 0 hall
  simpa [traceBacklog] using h

/-- General Lindley work-conservation invariant: even when individual epochs are
    fast and drain the queue to `0`, resetting to `0` only adds slack relative to
    cumulative service minus cumulative dispatch capacity. -/
private theorem traceBacklog_foldl_ge_total_excess (ΔT : Nat) :
    ∀ (ss : List Nat) (b0 : Nat),
      b0 + ss.sum ≤ ss.foldl (fun b s => (b + s) - ΔT) b0 + ss.length * ΔT
  | [], b0 => by simp
  | s :: rest, b0 => by
      simp only [List.foldl_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have ih := traceBacklog_foldl_ge_total_excess ΔT rest ((b0 + s) - ΔT)
      omega

/-- **Unconditional Lindley Total-Work Lower Bound (`traceBacklog_ge_total_excess`)**:
    For ANY variable-service trace `services` (including heavy-tail bursts where
    most epochs finish faster than `ΔT` and only occasional straggler spikes push
    cumulative work above `services.length * ΔT`), the final queue backlog is
    bounded below by `services.sum - services.length * ΔT`. -/
theorem traceBacklog_ge_total_excess (services : List Nat) (ΔT : Nat) :
    services.sum - services.length * ΔT ≤ traceBacklog services ΔT := by
  have h := traceBacklog_foldl_ge_total_excess ΔT services 0
  simp only [Nat.zero_add] at h
  unfold traceBacklog
  omega

/-- Heavy-tail mean-overload instability corollary: whenever the empirical mean
    service time exceeds `ΔT` by at least `excess` (`n * (ΔT + excess) ≤ sum`),
    the Lindley backlog is at least `n * excess` regardless of burst ordering. -/
theorem traceBacklog_unstable_of_mean_gt (services : List Nat) (ΔT excess : Nat)
    (hmean : services.length * (ΔT + excess) ≤ services.sum) :
    services.length * excess ≤ traceBacklog services ΔT := by
  have htot := traceBacklog_ge_total_excess services ΔT
  rw [Nat.mul_add] at hmean
  omega

/-- Strict positive backlog whenever empirical mean service time strictly exceeds `ΔT`. -/
theorem traceBacklog_pos_of_mean_gt (services : List Nat) (ΔT : Nat)
    (hmean : services.length * ΔT < services.sum) :
    0 < traceBacklog services ΔT := by
  have htot := traceBacklog_ge_total_excess services ΔT
  omega

private theorem replicate_flatten_length {α : Type} :
    ∀ (r : Nat) (xs : List α), (List.replicate r xs).flatten.length = r * xs.length
  | 0, _ => by simp
  | r + 1, xs => by
      simp [List.replicate_succ, List.flatten_cons, replicate_flatten_length r xs,
        Nat.succ_mul, Nat.add_comm]

private theorem replicate_flatten_sum :
    ∀ (r : Nat) (xs : List Nat), (List.replicate r xs).flatten.sum = r * xs.sum
  | 0, _ => by simp
  | r + 1, xs => by
      simp [List.replicate_succ, List.flatten_cons, List.sum_append,
        replicate_flatten_sum r xs, Nat.succ_mul, Nat.add_comm]

/-- Unbounded divergence under repeated heavy-tail burst cycles: repeating any
    mixed cycle `cycle` whose aggregate work exceeds `cycle.length * ΔT` (even if
    most individual epochs in `cycle` are strictly `< ΔT`) `r` times produces
    backlog `≥ r * (cycle.sum - cycle.length * ΔT)` with strictly positive rate
    `cycle.sum - cycle.length * ΔT > 0`. -/
theorem heavy_tail_burst_unbounded (cycle : List Nat) (ΔT r : Nat)
    (hcycle : cycle.length * ΔT < cycle.sum) :
    0 < cycle.sum - cycle.length * ΔT ∧
    r * (cycle.sum - cycle.length * ΔT) ≤ traceBacklog (List.replicate r cycle).flatten ΔT := by
  have htot := traceBacklog_ge_total_excess (List.replicate r cycle).flatten ΔT
  rw [replicate_flatten_sum, replicate_flatten_length, Nat.mul_assoc] at htot
  rw [← Nat.mul_sub_left_distrib] at htot
  exact ⟨by omega, htot⟩

/-- **Theorem 4 (`queue_stability_separation`)**:
    Whenever `narSmtLatency < legacyLatency` (e.g., via `narsmt_strictly_faster_than_legacy`),
    there exists a non-empty periodic dispatch-cadence regime `ΔT` (specifically
    every `ΔT` with `narSmtLatency ≤ ΔT < legacyLatency`) and a strictly positive
    per-epoch overflow `excess > 0` such that:
    - Legacy NAR backlog grows unboundedly (`≥ e * excess` after `e` epochs), while
    - `NarSmt` maintains identically `0` backlog for every epoch `e`. -/
theorem queue_stability_separation (narSmtLatency legacyLatency : Nat)
    (hsep : narSmtLatency < legacyLatency) :
    ∃ (ΔT excess : Nat),
      narSmtLatency ≤ ΔT ∧
      ΔT < legacyLatency ∧
      0 < excess ∧
      (∀ e : Nat, epochBacklog legacyLatency ΔT e ≥ e * excess) ∧
      (∀ e : Nat, epochBacklog narSmtLatency ΔT e = 0) := by
  refine ⟨narSmtLatency, legacyLatency - narSmtLatency,
    Nat.le_refl _, hsep, by omega, ?_, ?_⟩
  · intro e
    rw [epochBacklog_unstable_exact hsep e]
    exact Nat.le_refl _
  · exact epochBacklog_stable_zero (Nat.le_refl _)

/-- Fleet-level instantiation of `queue_stability_separation`: directly connects
    an overlapped straggler fleet (`s :: others`) to the periodic queueing collapse
    of Legacy NAR vs. zero-backlog stability of `NarSmt`. -/
theorem fleet_queue_stability_separation (c : CostParams)
    (s : HostTask) (others : List HostTask)
    (hmax : s.finishTime = maxFinishTime (s :: others))
    (hoverlap : ∀ h ∈ s :: others, h ≠ s → hostReadyTime c h ≤ hostReadyTime c s)
    (hoverhead : smtBranchMergeTime c < serialHashTime c (totalHostBytes others)) :
    ∃ (ΔT excess : Nat),
      narSmtEpochLatency c (s :: others) ≤ ΔT ∧
      ΔT < legacyEpochLatency c (s :: others) ∧
      0 < excess ∧
      (∀ e : Nat, epochBacklog (legacyEpochLatency c (s :: others)) ΔT e ≥ e * excess) ∧
      (∀ e : Nat, epochBacklog (narSmtEpochLatency c (s :: others)) ΔT e = 0) :=
  queue_stability_separation _ _
    (narsmt_strictly_faster_than_legacy c s others hmax hoverlap hoverhead)

/-- Tree-reduction fleet instantiation of `queue_stability_separation`: even when
    charging the full `ceilLog2 M` multi-host parallel reduction-tree merge depth,
    a non-empty dispatch-period regime separates unbounded Legacy NAR backlog
    from identically zero `NarSmt` backlog. -/
theorem narsmt_tree_reduction_queue_stability_separation (c : CostParams)
    (s : HostTask) (others : List HostTask)
    (hmax : s.finishTime = maxFinishTime (s :: others))
    (hoverlap : ∀ h ∈ s :: others, h ≠ s → hostLocalLeafTime c h ≤ hostLocalLeafTime c s)
    (hoverhead :
      ceilLog2 (s :: others).length * smtBranchMergeTime c <
        serialHashTime c (totalHostBytes others)) :
    ∃ (ΔT excess : Nat),
      narSmtTreeEpochLatency c (s :: others) ≤ ΔT ∧
      ΔT < legacyEpochLatency c (s :: others) ∧
      0 < excess ∧
      (∀ e : Nat, epochBacklog (legacyEpochLatency c (s :: others)) ΔT e ≥ e * excess) ∧
      (∀ e : Nat, epochBacklog (narSmtTreeEpochLatency c (s :: others)) ΔT e = 0) :=
  queue_stability_separation _ _
    (narsmt_tree_reduction_strictly_faster_than_legacy c s others hmax hoverlap hoverhead)

/-! ## Section 5: 100%-Occupancy LLM Builder CPU Tax & Kaldor–Hicks Welfare Bridge -/

/-- Subset of fleet hosts whose artifacts mutated since the previous epoch. -/
def mutatedHosts (hosts : List HostTask) : List HostTask :=
  hosts.filter HostTask.mutated

/-- Subset of fleet hosts whose artifacts are unchanged since the previous epoch. -/
def unchangedHosts (hosts : List HostTask) : List HostTask :=
  hosts.filter (fun h => !h.mutated)

theorem totalHostBytes_partition : ∀ (hosts : List HostTask),
    totalHostBytes hosts =
      totalHostBytes (mutatedHosts hosts) + totalHostBytes (unchangedHosts hosts)
  | [] => rfl
  | h :: hs => by
      have ih := totalHostBytes_partition hs
      cases hm : h.mutated with
      | true =>
          simp only [totalHostBytes_cons, mutatedHosts, unchangedHosts, List.filter_cons,
            hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ih ⊢
          omega
      | false =>
          simp only [totalHostBytes_cons, mutatedHosts, unchangedHosts, List.filter_cons,
            hm, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at ih ⊢
          omega

theorem hosts_length_partition : ∀ (hosts : List HostTask),
    hosts.length = (mutatedHosts hosts).length + (unchangedHosts hosts).length
  | [] => rfl
  | h :: hs => by
      have ih := hosts_length_partition hs
      cases hm : h.mutated with
      | true =>
          simp only [List.length_cons, mutatedHosts, unchangedHosts, List.filter_cons,
            hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ih ⊢
          omega
      | false =>
          simp only [List.length_cons, mutatedHosts, unchangedHosts, List.filter_cons,
            hm, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at ih ⊢
          omega

/-- Total fleet CPU tax of a Legacy NAR epoch: full re-serialization and sequential
    SHA-256 re-hashing of ALL `M` hosts' bytes every epoch. -/
def legacyCpuTax (c : CostParams) (hosts : List HostTask) : Nat :=
  (c.serCostPerByte + c.hashCostPerByte) * totalHostBytes hosts

/-- Total fleet CPU tax of an incremental MS-SMT epoch: only the `k` mutated hosts
    re-serialize and re-hash their subtrees, plus `k * D` branch-merge updates;
    unchanged hosts reuse cached subtree roots at zero serialization/hash cost. -/
def narSmtCpuTax (c : CostParams) (hosts : List HostTask) : Nat :=
  (c.serCostPerByte + c.hashCostPerByte) * totalHostBytes (mutatedHosts hosts) +
    (mutatedHosts hosts).length * smtBranchMergeTime c

/-- Under 100% continuous CPU occupancy, every cycle not taxed by NAR packaging
    remains available for LLM feature-development and artifact rebuild throughput. -/
def llmBuildThroughput (cpuBudget cpuTax : Nat) : Nat :=
  cpuBudget - cpuTax

/-- **Theorem 5 (`occupancy_cpu_tax_reduction`)**:
    Under 100%-occupied LLM builder hosts, whenever the incremental MS-SMT
    branch-merge overhead on the `k` mutated hosts is strictly smaller than the
    saved serialization + hashing work on the unchanged hosts (which automatically
    entails partial churn `k < M`!):
    1. Partial churn holds strictly (`(mutatedHosts hosts).length < hosts.length`).
    2. Incremental MS-SMT CPU tax is strictly smaller than full Legacy NAR CPU tax.
    3. For any 100%-occupied fleet CPU budget `cpuBudget ≥ legacyCpuTax c hosts`,
       `NarSmt` strictly preserves more LLM feature-build throughput!
    4. Exact recovered LLM build cycles equal `savedUnchangedWork - branchOverhead > 0`. -/
theorem occupancy_cpu_tax_reduction (c : CostParams) (hosts : List HostTask)
    (cpuBudget : Nat)
    (hbudget : legacyCpuTax c hosts ≤ cpuBudget)
    (hgain :
      (mutatedHosts hosts).length * smtBranchMergeTime c <
        (c.serCostPerByte + c.hashCostPerByte) * totalHostBytes (unchangedHosts hosts)) :
    (mutatedHosts hosts).length < hosts.length ∧
    narSmtCpuTax c hosts < legacyCpuTax c hosts ∧
    llmBuildThroughput cpuBudget (legacyCpuTax c hosts) <
      llmBuildThroughput cpuBudget (narSmtCpuTax c hosts) ∧
    llmBuildThroughput cpuBudget (narSmtCpuTax c hosts) -
        llmBuildThroughput cpuBudget (legacyCpuTax c hosts) =
      (c.serCostPerByte + c.hashCostPerByte) * totalHostBytes (unchangedHosts hosts) -
        (mutatedHosts hosts).length * smtBranchMergeTime c := by
  have hunchPos : 0 < (unchangedHosts hosts).length := by
    cases hu : unchangedHosts hosts with
    | nil =>
        rw [hu, totalHostBytes_nil, Nat.mul_zero] at hgain
        omega
    | cons _ _ => simp
  have hlenPart := hosts_length_partition hosts
  have hkLtM : (mutatedHosts hosts).length < hosts.length := by omega
  have hpart := totalHostBytes_partition hosts
  have hleg : legacyCpuTax c hosts =
      (c.serCostPerByte + c.hashCostPerByte) * totalHostBytes (mutatedHosts hosts) +
      (c.serCostPerByte + c.hashCostPerByte) * totalHostBytes (unchangedHosts hosts) := by
    simp only [legacyCpuTax, hpart, Nat.mul_add]
  have htaxLt : narSmtCpuTax c hosts < legacyCpuTax c hosts := by
    unfold narSmtCpuTax
    omega
  refine ⟨hkLtM, htaxLt, ?_, ?_⟩
  · unfold llmBuildThroughput
    omega
  · unfold llmBuildThroughput narSmtCpuTax
    omega

/-- Uniform per-host algebraic specialization (`k < M` hosts mutated, each owning
    at least `B` bytes, with `perByteCost = serCost + hashCost`): explicitly shows
    the exact break-even threshold `k * D * branchCost < (M - k) * perByteCost * B`. -/
theorem occupancy_cpu_tax_reduction_uniform (c : CostParams) (hosts : List HostTask)
    (B : Nat)
    (hminBytes : ∀ h ∈ hosts, B ≤ hostBytes h)
    (hthresh :
      (mutatedHosts hosts).length * smtBranchMergeTime c <
        (c.serCostPerByte + c.hashCostPerByte) * ((hosts.length - (mutatedHosts hosts).length) * B)) :
    (mutatedHosts hosts).length < hosts.length ∧
    narSmtCpuTax c hosts < legacyCpuTax c hosts := by
  have hlenPart := hosts_length_partition hosts
  have hunchLen : (unchangedHosts hosts).length = hosts.length - (mutatedHosts hosts).length := by
    omega
  have hunchBytes : (unchangedHosts hosts).length * B ≤ totalHostBytes (unchangedHosts hosts) := by
    have hmem : ∀ h ∈ unchangedHosts hosts, B ≤ hostBytes h := fun h hh =>
      hminBytes h (List.mem_filter.mp hh).1
    have hgen : ∀ (hs : List HostTask), (∀ h ∈ hs, B ≤ hostBytes h) →
        hs.length * B ≤ totalHostBytes hs := by
      intro hs
      induction hs with
      | nil => intro _; simp [totalHostBytes]
      | cons x xs ih =>
          intro hall
          simp only [List.length_cons, Nat.succ_mul, totalHostBytes_cons]
          have hx := hall x (List.mem_cons_self ..)
          have hxs := ih (fun y hy => hall y (List.mem_cons_of_mem x hy))
          omega
    exact hgen (unchangedHosts hosts) hmem
  have hmul : (c.serCostPerByte + c.hashCostPerByte) * ((unchangedHosts hosts).length * B) ≤
      (c.serCostPerByte + c.hashCostPerByte) * totalHostBytes (unchangedHosts hosts) :=
    Nat.mul_le_mul_left _ hunchBytes
  rw [hunchLen] at hmul
  have hgain :
      (mutatedHosts hosts).length * smtBranchMergeTime c <
        (c.serCostPerByte + c.hashCostPerByte) * totalHostBytes (unchangedHosts hosts) := by
    omega
  have hres := occupancy_cpu_tax_reduction c hosts (legacyCpuTax c hosts) (Nat.le_refl _) hgain
  exact ⟨hres.1, hres.2.1⟩

/-- Honest break-even / crossover boundary theorem: at 100% churn (`k = M`, zero
    unchanged hosts) with positive MS-SMT branch-merge overhead, incremental
    MS-SMT CPU tax strictly EXCEEDS Legacy NAR CPU tax — documenting the exact
    small/high-churn regime where Legacy NAR wins on raw single-host CPU work. -/
theorem full_churn_crossover_legacy_wins (c : CostParams) (hosts : List HostTask)
    (hne : hosts ≠ [])
    (hallMutated : ∀ h ∈ hosts, h.mutated = true)
    (hbranchPos : 0 < smtBranchMergeTime c) :
    legacyCpuTax c hosts < narSmtCpuTax c hosts := by
  have hmutEq : mutatedHosts hosts = hosts :=
    List.filter_eq_self.mpr hallMutated
  have hlenPos : 0 < hosts.length := by
    cases hosts with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hprodPos : 0 < hosts.length * smtBranchMergeTime c :=
    Nat.mul_pos hlenPos hbranchPos
  unfold legacyCpuTax narSmtCpuTax
  rw [hmutEq]
  omega

/-! ### Direct Kaldor–Hicks Welfare & Additive Backwards-Compatible Pareto Bridge for the LLM Fleet -/

/-- Four-stakeholder welfare-delta vector for deploying `NAR-MS-SMT v1` across a
    100%-occupied LLM builder fleet under the additive, backwards-compatible `.narinfo` extension:
    `[LegacyClients (0), LLMBuilderFleet (+ΔCPU), CacheEgress (+ΔNet), CoreMaintainers (-M)]`. -/
def fleetWelfareVector (c : CostParams) (hosts : List HostTask)
    (egressSaved maintenanceCost : Nat) : List Int :=
  [ (0 : Int)
  , (legacyCpuTax c hosts : Int) - (narSmtCpuTax c hosts : Int)
  , (egressSaved : Int)
  , -(maintenanceCost : Int)
  ]

/-- **Kaldor–Hicks & Constructive Pareto Theorem for 100%-Occupied LLM Fleets**:
    Under partial churn, whenever preserved LLM feature-build CPU cycles plus
    authenticated subtree delta egress savings exceed amortized maintainer cost:
    1. Legacy Nix clients experience zero breakage (`ΔU_legacy = 0`).
    2. The fleet upgrade is a strict `KaldorHicks.isKaldorHicksImprovement`.
    3. By `KaldorHicks.kaldorHicks_to_pareto_via_compensation`, there exists an
       explicit budget-balanced compensation schedule `tau` converting the upgrade
       into a strict `KaldorHicks.isParetoImprovement`! -/
theorem fleet_occupancy_kaldorHicks_pareto (c : CostParams) (hosts : List HostTask)
    (egressSaved maintenanceCost : Nat)
    (hsurplus :
      narSmtCpuTax c hosts + maintenanceCost < legacyCpuTax c hosts + egressSaved) :
    isKaldorHicksImprovement (fleetWelfareVector c hosts egressSaved maintenanceCost) ∧
    ∃ tau : List Int,
      tau.length = (fleetWelfareVector c hosts egressSaved maintenanceCost).length ∧
      isBudgetBalanced tau ∧
      isParetoImprovement
        (applyTransfer (fleetWelfareVector c hosts egressSaved maintenanceCost) tau) := by
  have hkh : isKaldorHicksImprovement (fleetWelfareVector c hosts egressSaved maintenanceCost) := by
    simp only [isKaldorHicksImprovement, fleetWelfareVector, totalNetWelfare]
    omega
  exact ⟨hkh, kaldorHicks_to_pareto_via_compensation _ hkh⟩

/-- Zero-cost-maintainer additive-extension corollary: once maintainer cost is
    zero/pre-funded and `narSmtCpuTax < legacyCpuTax`, the additive backwards-compatible
    fleet upgrade is IMMEDIATELY a strict Pareto improvement with zero transfers
    needed (`ΔU_legacy = 0`). -/
theorem fleet_softFork_direct_pareto (c : CostParams) (hosts : List HostTask)
    (egressSaved : Nat)
    (htaxLt : narSmtCpuTax c hosts < legacyCpuTax c hosts) :
    isParetoImprovement (fleetWelfareVector c hosts egressSaved 0) := by
  apply zero_losers_kaldorHicks_is_pareto
  · intro x hx
    simp only [fleetWelfareVector, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  · simp only [isKaldorHicksImprovement, fleetWelfareVector, totalNetWelfare]
    omega

end NarDistributed.FleetQueueing
