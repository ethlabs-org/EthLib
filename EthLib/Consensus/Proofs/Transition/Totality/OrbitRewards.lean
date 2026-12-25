module

public import EthLib.Consensus.Proofs.Transition.OrbitScale
public import EthLib.Consensus.Proofs.Transition.RewardDeltas
public import EthLib.Consensus.Proofs.Transition.Totality.PqFlagBalance
public import EthLib.Consensus.Proofs.Participation
public import EthLib.Consensus.Proofs.Transition.EpochRewards
import EthLib.Base.Proofs.MapM
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-!
# From PQ, the flag deltas under the orbit scaling

From PQ, `processRewardsAndPenalties` scales some flag deltas by `C / K`.

They are the deltas of the previous orbit's unslashed members.

Slashed members keep their deltas.

Here `C = orbitCandidateCount`, and `K` is the number of validators in the orbit.

PQ `get_flag_index_deltas` (6a1619b43) gives both reward and penalty at most `b * w / 64`.

Only before PQ does the reward bound need a comparison with the current active set.

`OrbitScaleFit` names what the scaling then needs: `K ≤ C`, `C < 2^26` and `C ≤ scale * K`.

The attesting set laws (`AttestingSetsWellFormed`) give an orbit without repeats in the registry.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- A list of distinct indices in the registry marks the sum of their effective balances. -/
theorem sumMarked_markIndices_eq_sum (state : BeaconState preset fork)
    {indices : List ValidatorIndex} (distinct : indices.Nodup)
    (inside : ∀ index ∈ indices, index.toNat < state.validators.data.size) :
    sumMarked state.validators.data (markIndices state.validators.data.size indices) =
      (indices.map fun index => (effectiveBalanceOf state index).toNat).sum := by
  classical
  set n := state.validators.data.size
  let f : Nat → Nat := fun j => ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0
  have positions : (indices.map (·.toNat)).Nodup :=
    distinct.map_on fun a _ b _ same => UInt64.toNat_inj.mp same
  rw [sumMarked_eq_sum]
  have lhs : ((List.range n).map fun j =>
      if ((markIndices n indices)[j]?).getD false then f j else 0) =
      (List.range n).map fun j => if j ∈ indices.map (·.toNat) then f j else 0 := by
    refine List.map_congr_left fun j member => ?_
    have lt := List.mem_range.mp member
    simp only [getElem?_markIndices, lt, ↓reduceIte, Option.getD_some, List.any_eq_true,
      beq_iff_eq, List.mem_map]
  rw [lhs]
  have asFinset : ((List.range n).map fun j =>
      if j ∈ indices.map (·.toNat) then f j else 0).sum =
      ∑ j ∈ Finset.range n, if j ∈ (indices.map (·.toNat)).toFinset then f j else 0 := by
    rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
      Multiset.sum_coe]
    simp only [List.mem_toFinset]
  have within : (indices.map (·.toNat)).toFinset ⊆ Finset.range n := fun j member => by
    obtain ⟨index, listed, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    exact Finset.mem_range.mpr (inside index listed)
  rw [asFinset, Finset.sum_ite_mem, Finset.inter_eq_right.mpr within,
    List.sum_toFinset f positions, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun index member => ?_)
  simp only [Function.comp, f, effectiveBalanceOf]
  cases state.validators.data[index.toNat]? <;> rfl

/-- The stake of a set with distinct members in the registry is their marked effective balance. -/
theorem AttestingSet.stake_eq_sumMarked (state : BeaconState preset fork)
    {set : AttestingSet preset} (distinct : set.members.Nodup)
    (inside : ∀ index ∈ set.members, index.toNat < state.validators.data.size) :
    set.stake state =
      sumMarked state.validators.data (markIndices state.validators.data.size set.members) := by
  rw [sumMarked_markIndices_eq_sum state distinct inside, AttestingSet.stake]
  exact ((Base.mergeSort_perm _ _).map _).sum_eq.symm

/-- From PQ, under the stake ratio, the balance that set a flag is at most five times the active.
-/
theorem sumMarked_participating_le_five (pq : .pq ≤ fork) {state : BeaconState preset fork}
    {altair : .altair ≤ fork} (wellFormed : AttestingSetsWellFormed state)
    (held : AttestingSetHeld state (getCurrentEpoch state))
    (previousHeld : AttestingSetHeld state (getPreviousEpoch state))
    (ratio : PrevSetStakeWithin state pq) {flagIndex : UInt64} {participating : List ValidatorIndex}
    (computed : getUnslashedParticipatingIndices state altair flagIndex (getPreviousEpoch state) =
      .ok participating) :
    sumMarked state.validators.data (markIndices state.validators.data.size participating) ≤
      5 * sumMarked state.validators.data (markIndices state.validators.data.size
        (getActiveValidatorIndices state (getCurrentEpoch state))) := by
  obtain ⟨previous, previousOk⟩ := previousHeld pq
  obtain ⟨current, currentOk⟩ := held pq
  have members : ∀ {epoch set}, getAttestingSet state pq epoch = .ok set →
      getActiveValidatorIndices state epoch = set.members := fun ok => by
    simp only [getActiveValidatorIndices, pq, ↓reduceDIte, ok]
  -- The participants, without repeats, are members of the previous set.
  have drawn : participating.dedup ⊆ previous.core.data.toList ++ previous.orbit.data.toList :=
    fun index member => by
      have active := (mem_getUnslashedParticipatingIndices computed index
        (List.mem_dedup.mp member)).1
      rw [members previousOk] at active
      exact (Base.mergeSort_perm _ _).subset active
  have insideP : ∀ index ∈ participating.dedup, index.toNat < state.validators.data.size :=
    fun index member => wellFormed.inRange pq _ previous previousOk index
      ((Base.mergeSort_perm _ _).symm.subset (drawn member))
  rw [markIndices_congr (second := participating.dedup) fun _ => List.mem_dedup.symm,
    sumMarked_markIndices_eq_sum state (List.nodup_dedup _) insideP, members currentOk,
    ← AttestingSet.stake_eq_sumMarked state (wellFormed.nodup pq _ current currentOk)
      (wellFormed.inRange pq _ current currentOk)]
  exact (sum_le_of_subset _ (List.nodup_dedup _) drawn).trans
    (ratio previous current previousOk currentOk)

/-- Each measured flag of the previous epoch weighs at most the current active set. -/
def MeasuredParticipationLeActive (state : BeaconState preset fork) (altair : .altair ≤ fork) : Prop :=
  ∀ (flag : Fin PARTICIPATION_FLAG_WEIGHTS.length) {indices : List ValidatorIndex} {p n : Gwei},
    getUnslashedParticipatingIndices state altair flag.val.toUInt64 (getPreviousEpoch state) = .ok indices →
    getTotalBalance state indices = .ok p → getTotalActiveBalance state = .ok n → p ≤ n

/-- The measured balances of the epoch head witness the bound on successful reads. -/
theorem MeasuredParticipationLeActive.of_reads {state : BeaconState preset fork} {altair : .altair ≤ fork}
    {n : Gwei} (active : getTotalActiveBalance state = .ok n)
    {p : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flag, ∃ indices,
      getUnslashedParticipatingIndices state altair flag.val.toUInt64 (getPreviousEpoch state) = .ok indices ∧
      getTotalBalance state indices = .ok (p flag)) (kept : ∀ flag, p flag ≤ n) :
    MeasuredParticipationLeActive state altair := by
  intro flag indices balance total listed amount totalOk
  obtain ⟨_, same, weighs⟩ := weighed flag
  cases Except.ok.inj (same.symm.trans listed)
  cases Except.ok.inj (weighs.symm.trans amount)
  cases Except.ok.inj (active.symm.trans totalOk)
  exact kept flag

/-- Altair `get_flag_index_deltas`: a share of at most one cannot raise a weighted base reward. -/
theorem getFlagIndexDeltas_le_of_measured {config : Config} {state : BeaconState preset fork}
    -- The fork is Altair or later, and the registry is within its limit.
    {altair : .altair ≤ fork} (within : state.RegistryWithinLimit)
    -- Before PQ, the measured balance of each flag is at most the active balance.
    (measured : fork < .pq → MeasuredParticipationLeActive state altair) {bound : Nat}
    -- Each base reward of the registry is at most `bound`.
    (baseLe : ∀ {baseTotal base : Gwei} {index : ValidatorIndex},
      index.toNat < state.validators.data.size → getBaseRewardTotal config state = .ok baseTotal →
      getBaseReward state baseTotal index = .ok base → base.toNat ≤ bound)
    {flag : Fin PARTICIPATION_FLAG_WEIGHTS.length} {rewards penalties : Array Gwei}
    -- The deltas of the flag are `rewards` and `penalties`.
    (computed : getFlagIndexDeltas config state altair flag = .ok { rewards, penalties })
    -- The position `j` is in the registry.
    (j : Nat) (inside : j < state.validators.data.size) :
    -- The reward times the weight denominator is at most `bound` times the weight of the flag.
    (rewards.getD j 0).toNat * WEIGHT_DENOMINATOR.toNat ≤
        bound * (participationFlagWeight fork flag).toNat ∧
      -- The penalty times the weight denominator is at most `bound` times the weight of the flag.
      (penalties.getD j 0).toNat * WEIGHT_DENOMINATOR.toNat ≤
        bound * (participationFlagWeight fork flag).toNat := by
  obtain ⟨indices, p, n, _, listed, weighed, active, based, entries⟩ :=
    getFlagIndexDeltas_getD within.indexable computed
  have share : p ≤ n := by
    by_cases pq : .pq ≤ fork
    · exact participating_le_flagRewardBalance pq listed weighed active
    · exact measured (Nat.lt_of_not_le pq) flag listed weighed
        (by simpa [flagRewardBalance, pq] using active)
  obtain ⟨eligible, _, no, yes⟩ := entries j inside
  cases eligible
  · obtain ⟨hr, hp⟩ := no rfl
    simp [hr, hp]
  obtain ⟨base, baseOk, present, absent⟩ := yes rfl
  have weighted := Nat.mul_le_mul_right (participationFlagWeight fork flag).toNat
    (baseLe (by rwa [toNat_toUInt64_of_lt within inside]) based baseOk)
  by_cases mem : j.toUInt64 ∈ indices
  · obtain ⟨_, _, hr, hp⟩ := present mem
    rw [hr, hp]
    refine ⟨?_, by simp⟩
    split
    · simp
    · rw [← Nat.div_div_eq_div_mul]
      refine (Nat.div_mul_le_self _ _).trans (Nat.div_le_of_le_mul ?_)
      rw [Nat.mul_comm (n.toNat / _)]
      exact Nat.mul_le_mul weighted (Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp share))
  · obtain ⟨hr, hp⟩ := absent mem
    rw [hr, hp]
    refine ⟨by simp, ?_⟩
    split
    · simp
    · exact (Nat.div_mul_le_self _ _).trans weighted

/-! ## The scaling of one flag -/

/-- One step of the flag deltas keeps the number of rewards and of penalties. -/
private theorem addFlagDelta_sizes {state : BeaconState preset fork}
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    {participated : Array Bool} {total participatingIncrements activeIncrements : Gwei}
    {deltas next : RewardsAndPenalties} {index : ValidatorIndex}
    (computed : addFlagDelta state flagIndex participated total participatingIncrements
      activeIncrements deltas index = .ok next) :
    next.rewards.size = deltas.rewards.size ∧ next.penalties.size = deltas.penalties.size := by
  obtain ⟨rewards, penalties⟩ := deltas
  simp only [addFlagDelta, bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact ⟨rfl, rfl⟩
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨_, _, _, _, _, _, _, ok, rfl⟩ := computed
      exact ⟨addDelta_size ok, rfl⟩
  · split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact ⟨rfl, rfl⟩
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
      obtain ⟨_, _, _, ok, rfl⟩ := computed
      exact ⟨rfl, addDelta_size ok⟩

/-- The flag deltas have one reward and one penalty for each validator. -/
theorem getFlagIndexDeltas_sizes {config : Config} {state : BeaconState preset fork}
    {altair : .altair ≤ fork} {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    {rewards penalties : Array Gwei}
    (computed : getFlagIndexDeltas config state altair flagIndex = .ok { rewards, penalties }) :
    rewards.size = state.validators.data.size ∧ penalties.size = state.validators.data.size := by
  simp only [getFlagIndexDeltas, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, folded⟩ := computed
  exact foldlM_ok_invariant
    (fun deltas : RewardsAndPenalties =>
      deltas.rewards.size = state.validators.data.size ∧
        deltas.penalties.size = state.validators.data.size)
    (fun _ _ _ ⟨one, two⟩ step => by
      have := addFlagDelta_sizes step
      exact ⟨this.1.trans one, this.2.trans two⟩)
    (by simp) folded

/-- From PQ, the orbit of a set that the state holds has no repeats and lies in the registry. -/
theorem AttestingSetsWellFormed.orbit {state : BeaconState preset fork} (pq : .pq ≤ fork)
    (wellFormed : AttestingSetsWellFormed state) {epoch : Epoch} {set : AttestingSet preset}
    (read : getAttestingSet state pq epoch = .ok set) :
    set.orbit.data.toList.Nodup ∧ ∀ i ∈ set.orbit.data, i.toNat < state.validators.data.size := by
  have members := wellFormed.nodup pq epoch set read
  have perm := Base.mergeSort_perm (set.core.data.toList ++ set.orbit.data.toList)
    (fun a b => decide (a ≤ b))
  refine ⟨(List.nodup_append.mp (perm.nodup_iff.mp members)).2.1, fun i member => ?_⟩
  exact wellFormed.inRange pq epoch set read i
    (perm.symm.subset (List.mem_append_right _ (Array.mem_toList_iff.mpr member)))

/-- From PQ, what the orbit scaling of the set of an epoch needs, for a bound `scale` on `C / K`.

The orbit is at most its candidates, fewer than `2^26` and at most `scale` times the orbit.
An empty orbit with no candidates meets it for every `scale`, including 0.
-/
def OrbitScaleFitAt (state : BeaconState preset fork) (pq : .pq ≤ fork) (epoch : Epoch)
    (scale : Nat) : Prop :=
  ∀ set : AttestingSet preset, getAttestingSet state pq epoch = .ok set →
    set.orbit.data.size ≤ set.orbitCandidateCount.toNat ∧
      set.orbitCandidateCount.toNat < 2 ^ 26 ∧
      set.orbitCandidateCount.toNat ≤ scale * set.orbit.data.size

/-- From PQ, `OrbitScaleFitAt` for the set of the previous epoch, which the epoch rewards read. -/
def OrbitScaleFit (state : BeaconState preset fork) (pq : .pq ≤ fork) (scale : Nat) : Prop :=
  OrbitScaleFitAt state pq (getPreviousEpoch state) scale

/-- Take the flag reward ceiling `max B (B * C / K)`, under `OrbitScaleFitAt`.

It is at most `B * max 1 scale`.

`max 1` covers `scale = 0`, which an empty orbit allows. -/
theorem OrbitScaleFitAt.ceiling_le {state : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {scale : Nat} (fit : OrbitScaleFitAt state pq epoch scale)
    {set : AttestingSet preset} (read : getAttestingSet state pq epoch = .ok set) (B : Nat) :
    max B (B * set.orbitCandidateCount.toNat / set.orbit.data.size) ≤ B * max 1 scale := by
  obtain ⟨-, -, scaled⟩ := fit set read
  refine Nat.max_le.mpr ⟨Nat.le_mul_of_pos_right _ (by omega), ?_⟩
  rcases Nat.eq_zero_or_pos set.orbit.data.size with empty | positive
  · rw [empty, Nat.div_zero]
    exact Nat.zero_le _
  · refine Nat.div_le_of_le_mul ?_
    calc B * set.orbitCandidateCount.toNat ≤ B * (max 1 scale * set.orbit.data.size) :=
          Nat.mul_le_mul_left _ (scaled.trans (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)))
      _ = set.orbit.data.size * (B * max 1 scale) := by ring

/-- Under `OrbitScaleFitAt`, the product `B * C` fits when `B * 2^26` does. -/
theorem OrbitScaleFitAt.product_lt {state : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {scale : Nat} (fit : OrbitScaleFitAt state pq epoch scale)
    {set : AttestingSet preset} (read : getAttestingSet state pq epoch = .ok set) {B : Nat}
    (wide : B * 2 ^ 26 < 2 ^ 64) : B * set.orbitCandidateCount.toNat < 2 ^ 64 := by
  obtain ⟨-, few, -⟩ := fit set read
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ few.le) wide

/-- From PQ, a flag's deltas are scaled when each delta times 64 is below `2^38 · 64`.

Each unslashed orbit entry becomes `d * C / K`, and every other entry stays. -/
theorem scaleOrbitDeltas_flag_ok {state : BeaconState preset fork} (pq : .pq ≤ fork)
    -- The attesting sets are well formed, and the orbit fits the scale `scale`.
    (wellFormed : AttestingSetsWellFormed state) {scale : Nat} (fit : OrbitScaleFit state pq scale)
    {set : AttestingSet preset}
    -- The attesting set of the previous epoch is `set`.
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    {rewards penalties : Array Gwei}
    -- The rewards and the penalties have one entry for each validator.
    (sizes : rewards.size = state.validators.data.size ∧
      penalties.size = state.validators.data.size)
    -- Each entry times 64 is below `2^38 * 64`.
    (small : ∀ j < state.validators.data.size,
      (rewards.getD j 0).toNat * 64 < 2 ^ 38 * 64 ∧ (penalties.getD j 0).toNat * 64 < 2 ^ 38 * 64) :
    -- The scaling succeeds, and scales the entries of the unslashed orbit members.
    scaleOrbitDeltas state pq { rewards, penalties } =
      .ok { rewards := set.scaledAtUnslashed state rewards
            penalties := set.scaledAtUnslashed state penalties } := by
  -- The orbit's `Nodup` and every registry lookup come from the well-formed read.
  obtain ⟨nodup, inside⟩ := wellFormed.orbit pq read
  obtain ⟨-, count, -⟩ := fit set read
  have orbit : ∀ i ∈ set.unslashedOrbit state, i ∈ set.orbit.data := fun _ member =>
    (AttestingSet.mem_unslashedOrbit.mp member).1
  -- The sizes, the small bounds and the fits are used for unslashed members only.
  refine scaleOrbitDeltas_ok state pq set rewards penalties read nodup inside
    (fun i member => ⟨sizes.1 ▸ inside i (orbit i member), sizes.2 ▸ inside i (orbit i member)⟩)
    fun i member => ?_
  have lt := inside i (orbit i member)
  obtain ⟨r, p⟩ := small i.toNat lt
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (sizes.1 ▸ lt),
    Array.getElem?_eq_getElem (sizes.2 ▸ lt), Option.getD_some] at r p
  simp only [getElem!_def, Array.getElem?_eq_getElem (sizes.1 ▸ lt),
    Array.getElem?_eq_getElem (sizes.2 ▸ lt)]
  exact ⟨fit_of_lt (by omega) count, fit_of_lt (by omega) count⟩

/-- A scaled entry times 64 is at most the raw bound off the orbit, or `bw * scale` on it.

The raw entry times 64 must be at most both `bw` and that bound. -/
theorem scaledAt_getD_le {state : BeaconState preset fork} {pq : .pq ≤ fork} {scale : Nat}
    (fit : OrbitScaleFit state pq scale) {set : AttestingSet preset}
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    {deltas : Array Gwei} {j bw low : Nat} (lt : j < deltas.size)
    (raw : (deltas.getD j 0).toNat * 64 ≤ bw)
    (bounded : (deltas.getD j 0).toNat * 64 ≤ low) (small : (deltas.getD j 0).toNat < 2 ^ 38) :
    ((set.scaledAt deltas).getD j 0).toNat * 64 ≤ max low (bw * scale) := by
  obtain ⟨size, count, scaled⟩ := fit set read
  simp only [AttestingSet.scaledAt, Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx,
    Array.getElem?_eq_getElem lt, Option.map_some, Option.getD_some] at raw bounded small ⊢
  split
  · rename_i member
    have positive : 0 < set.orbit.data.size := by
      obtain ⟨i, inOrbit, -⟩ := List.mem_map.mp member
      exact Array.size_pos_of_mem (Array.mem_toList_iff.mp inOrbit)
    rw [AttestingSet.toNat_scaled (fit_of_lt small count)]
    refine Nat.le_trans ?_ (Nat.le_max_right _ _)
    -- `d * C / K * 64 ≤ d * 64 * C / K ≤ bw * C / K ≤ bw * scale`.
    have step : deltas[j].toNat * set.orbitCandidateCount.toNat / set.orbit.data.size * 64 ≤
        bw * set.orbitCandidateCount.toNat / set.orbit.data.size := by
      rw [Nat.le_div_iff_mul_le positive]
      have := Nat.div_mul_le_self (deltas[j].toNat * set.orbitCandidateCount.toNat)
        set.orbit.data.size
      calc _ = deltas[j].toNat * set.orbitCandidateCount.toNat / set.orbit.data.size *
              set.orbit.data.size * 64 := by ring
        _ ≤ deltas[j].toNat * set.orbitCandidateCount.toNat * 64 := Nat.mul_le_mul_right _ this
        _ = deltas[j].toNat * 64 * set.orbitCandidateCount.toNat := by ring
        _ ≤ bw * set.orbitCandidateCount.toNat := Nat.mul_le_mul_right _ raw
    refine step.trans ((Nat.div_le_iff_le_mul_add_pred positive).mpr ?_)
    calc bw * set.orbitCandidateCount.toNat ≤ bw * (scale * set.orbit.data.size) :=
          Nat.mul_le_mul_left _ scaled
      _ = set.orbit.data.size * (bw * scale) := by ring
      _ ≤ _ := Nat.le_add_right _ _
  · exact Nat.le_trans bounded (Nat.le_max_left _ _)


/-- A mixed entry times 64 is at most the raw bound off the unslashed orbit.

On it, the bound is `bw * scale`.

Slashed members keep their raw entry, so `low` covers them. -/
theorem scaledAtUnslashed_getD_le {state : BeaconState preset fork} {pq : .pq ≤ fork}
    {scale : Nat} (fit : OrbitScaleFit state pq scale) {set : AttestingSet preset}
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    {deltas : Array Gwei} {j bw low : Nat} (lt : j < deltas.size)
    (raw : (deltas.getD j 0).toNat * 64 ≤ bw)
    (bounded : (deltas.getD j 0).toNat * 64 ≤ low) (small : (deltas.getD j 0).toNat < 2 ^ 38) :
    ((set.scaledAtUnslashed state deltas).getD j 0).toNat * 64 ≤ max low (bw * scale) := by
  obtain ⟨size, count, scaled⟩ := fit set read
  simp only [AttestingSet.scaledAtUnslashed, Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx,
    Array.getElem?_eq_getElem lt, Option.map_some, Option.getD_some] at raw bounded small ⊢
  split
  · rename_i member
    have positive : 0 < set.orbit.data.size := by
      obtain ⟨i, inOrbit, -⟩ := List.mem_map.mp member
      exact Array.size_pos_of_mem (AttestingSet.mem_unslashedOrbit.mp inOrbit).1
    rw [AttestingSet.toNat_scaled (fit_of_lt small count)]
    refine Nat.le_trans ?_ (Nat.le_max_right _ _)
    -- `d * C / K * 64 ≤ d * 64 * C / K ≤ bw * C / K ≤ bw * scale`.
    have step : deltas[j].toNat * set.orbitCandidateCount.toNat / set.orbit.data.size * 64 ≤
        bw * set.orbitCandidateCount.toNat / set.orbit.data.size := by
      rw [Nat.le_div_iff_mul_le positive]
      have := Nat.div_mul_le_self (deltas[j].toNat * set.orbitCandidateCount.toNat)
        set.orbit.data.size
      calc _ = deltas[j].toNat * set.orbitCandidateCount.toNat / set.orbit.data.size *
              set.orbit.data.size * 64 := by ring
        _ ≤ deltas[j].toNat * set.orbitCandidateCount.toNat * 64 := Nat.mul_le_mul_right _ this
        _ = deltas[j].toNat * 64 * set.orbitCandidateCount.toNat := by ring
        _ ≤ bw * set.orbitCandidateCount.toNat := Nat.mul_le_mul_right _ raw
    refine step.trans ((Nat.div_le_iff_le_mul_add_pred positive).mpr ?_)
    calc bw * set.orbitCandidateCount.toNat ≤ bw * (scale * set.orbit.data.size) :=
          Nat.mul_le_mul_left _ scaled
      _ = set.orbit.data.size * (bw * scale) := by ring
      _ ≤ _ := Nat.le_add_right _ _
  -- A slashed member or an index off the orbit keeps its raw entry.
  · exact Nat.le_trans bounded (Nat.le_max_left _ _)

/-! ## The measure from PQ -/

/-- Over the registry, the scaled rewards are at most the raw ones plus the orbit's scaled ones. -/
theorem sum_scaledAt_le (set : AttestingSet preset) {deltas : Array Gwei} {n : Nat}
    (nodup : set.orbit.data.toList.Nodup) (inside : ∀ i ∈ set.orbit.data, i.toNat < n) :
    ((List.range n).map fun j => ((set.scaledAt deltas).getD j 0).toNat).sum ≤
      ((List.range n).map fun j => (deltas.getD j 0).toNat).sum +
        (set.orbit.data.toList.map fun i => ((set.scaledAt deltas).getD i.toNat 0).toNat).sum := by
  classical
  let O := set.orbit.data.toList.map (·.toNat)
  have positions : O.Nodup := nodup.map_on fun a _ b _ same => UInt64.toNat_inj.mp same
  let s : Nat → Nat := fun j => ((set.scaledAt deltas).getD j 0).toNat
  have point : ∀ j ∈ List.range n, s j ≤ (deltas.getD j 0).toNat + if j ∈ O then s j else 0 := by
    intro j _
    by_cases member : j ∈ O
    · simp [member]
    · simp only [member, ↓reduceIte, Nat.add_zero, s, AttestingSet.scaledAt,
        Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx]
      cases deltas[j]? with
      | none => simp
      | some d =>
        simp only [Option.map_some, Option.getD_some]
        rw [ite_eq_right member]
  have split := sum_map_le_sum_map point
  rw [List.sum_map_add] at split
  refine split.trans (Nat.add_le_add_left (Nat.le_of_eq ?_) _)
  have asFinset : ((List.range n).map fun j => if j ∈ O then s j else 0).sum =
      ∑ j ∈ Finset.range n, if j ∈ O.toFinset then s j else 0 := by
    rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
      Multiset.sum_coe]
    simp only [List.mem_toFinset]
  have within : O.toFinset ⊆ Finset.range n := fun j member => by
    obtain ⟨i, listed, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    exact Finset.mem_range.mpr (inside i (Array.mem_toList_iff.mp listed))
  rw [asFinset, Finset.sum_ite_mem, Finset.inter_eq_right.mpr within,
    List.sum_toFinset s positions, List.map_map]
  rfl

/-- An unslashed orbit entry inside the array is scaled: it reads `d * C / K`. -/
theorem scaledAtUnslashed_getD_of_mem {state : BeaconState preset fork}
    {set : AttestingSet preset} {deltas : Array Gwei} {i : ValidatorIndex}
    (member : i ∈ set.unslashedOrbit state) (lt : i.toNat < deltas.size) :
    (set.scaledAtUnslashed state deltas).getD i.toNat 0 = set.scaled deltas[i.toNat] := by
  simp only [AttestingSet.scaledAtUnslashed, Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx,
    Array.getElem?_eq_getElem lt, Option.map_some, Option.getD_some]
  rw [ite_eq_left (List.mem_map.mpr ⟨i, member, rfl⟩)]

/-- Over the registry, the mixed deltas are at most the raw ones plus the unslashed scaled ones.

Slashed members and indices outside the orbit keep their raw entries, which the raw sum covers.
-/
theorem sum_scaledAtUnslashed_le (state : BeaconState preset fork) (set : AttestingSet preset)
    {deltas : Array Gwei} {n : Nat} (nodup : set.orbit.data.toList.Nodup)
    (inside : ∀ i ∈ set.orbit.data, i.toNat < n) :
    ((List.range n).map fun j => ((set.scaledAtUnslashed state deltas).getD j 0).toNat).sum ≤
      ((List.range n).map fun j => (deltas.getD j 0).toNat).sum +
        ((set.unslashedOrbit state).map fun i =>
          ((set.scaledAtUnslashed state deltas).getD i.toNat 0).toNat).sum := by
  classical
  let O := (set.unslashedOrbit state).map (·.toNat)
  have positions : O.Nodup := (nodup.filter _).map_on fun a _ b _ same => UInt64.toNat_inj.mp same
  let s : Nat → Nat := fun j => ((set.scaledAtUnslashed state deltas).getD j 0).toNat
  -- An index off the unslashed orbit keeps its raw entry.
  have point : ∀ j ∈ List.range n, s j ≤ (deltas.getD j 0).toNat + if j ∈ O then s j else 0 := by
    intro j _
    by_cases member : j ∈ O
    · simp [member]
    · simp only [member, ↓reduceIte, Nat.add_zero, s, AttestingSet.scaledAtUnslashed,
        Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx]
      cases deltas[j]? with
      | none => simp
      | some d =>
        simp only [Option.map_some, Option.getD_some]
        rw [ite_eq_right member]
  have split := sum_map_le_sum_map point
  rw [List.sum_map_add] at split
  refine split.trans (Nat.add_le_add_left (Nat.le_of_eq ?_) _)
  have asFinset : ((List.range n).map fun j => if j ∈ O then s j else 0).sum =
      ∑ j ∈ Finset.range n, if j ∈ O.toFinset then s j else 0 := by
    rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
      Multiset.sum_coe]
    simp only [List.mem_toFinset]
  have within : O.toFinset ⊆ Finset.range n := fun j member => by
    obtain ⟨i, listed, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    exact Finset.mem_range.mpr (inside i (AttestingSet.mem_unslashedOrbit.mp listed).1)
  rw [asFinset, Finset.sum_ite_mem, Finset.inter_eq_right.mpr within,
    List.sum_toFinset s positions, List.map_map]
  rfl

/-- The unslashed scaled orbit rewards total at most `C * r` for raw entries at most `r`.

There are at most `K` of them, each at most `r * C / K`. -/
theorem sum_unslashed_scaled_le_count {state : BeaconState preset fork}
    {set : AttestingSet preset} {rewards : Array Gwei} {r : Nat}
    (inside : ∀ i ∈ set.unslashedOrbit state, i.toNat < rewards.size)
    (fits : ∀ i ∈ set.unslashedOrbit state,
      (rewards[i.toNat]!).toNat * set.orbitCandidateCount.toNat < 2 ^ 64)
    (bounded : ∀ i ∈ set.unslashedOrbit state, (rewards[i.toNat]!).toNat ≤ r) :
    ((set.unslashedOrbit state).map fun i =>
        ((set.scaledAtUnslashed state rewards).getD i.toNat 0).toNat).sum ≤
      set.orbitCandidateCount.toNat * r := by
  have each : ∀ i ∈ set.unslashedOrbit state,
      ((set.scaledAtUnslashed state rewards).getD i.toNat 0).toNat ≤
        r * set.orbitCandidateCount.toNat / set.orbit.data.size := by
    intro i member
    have lt := inside i member
    have fit := fits i member
    have bound := bounded i member
    simp only [getElem!_def, Array.getElem?_eq_getElem lt] at fit bound
    rw [scaledAtUnslashed_getD_of_mem member lt, AttestingSet.toNat_scaled fit]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _ bound)
  -- The unslashed members are at most the `K` seats of the orbit.
  have fewer : (set.unslashedOrbit state).length ≤ set.orbit.data.size :=
    (List.length_filter_le _ _).trans (Array.length_toList ▸ Nat.le_refl _)
  calc _ ≤ (set.unslashedOrbit state).length *
        (r * set.orbitCandidateCount.toNat / set.orbit.data.size) := sum_map_le each
    _ ≤ set.orbit.data.size * (r * set.orbitCandidateCount.toNat / set.orbit.data.size) :=
        Nat.mul_le_mul_right _ fewer
    _ ≤ r * set.orbitCandidateCount.toNat := Nat.mul_div_le _ _
    _ = set.orbitCandidateCount.toNat * r := Nat.mul_comm _ _

/-- Assume `C ≤ scale * K`.

The unslashed scaled orbit rewards total at most `scale` times the raw orbit rewards.

Each unslashed entry `d * C / K` is at most `scale * d`, and slashed entries are not counted. -/
theorem sum_unslashed_scaled_le_scale {state : BeaconState preset fork}
    {set : AttestingSet preset} {rewards : Array Gwei} {scale : Nat}
    (inside : ∀ i ∈ set.unslashedOrbit state, i.toNat < rewards.size)
    (fits : ∀ i ∈ set.unslashedOrbit state,
      (rewards[i.toNat]!).toNat * set.orbitCandidateCount.toNat < 2 ^ 64)
    (scaled : set.orbitCandidateCount.toNat ≤ scale * set.orbit.data.size) :
    ((set.unslashedOrbit state).map fun i =>
        ((set.scaledAtUnslashed state rewards).getD i.toNat 0).toNat).sum ≤
      scale * (set.orbit.data.toList.map fun i => (rewards.getD i.toNat 0).toNat).sum := by
  rw [← sum_map_mul_left]
  calc _ ≤ ((set.unslashedOrbit state).map fun i => scale * (rewards.getD i.toNat 0).toNat).sum :=
        sum_map_le_sum_map fun i member => ?_
    -- The unslashed members are a sublist of the orbit.
    _ ≤ _ := (List.filter_sublist.map _).sum_le_sum fun _ _ => Nat.zero_le _
  have lt := inside i member
  have positive : 0 < set.orbit.data.size :=
    Array.size_pos_of_mem (AttestingSet.mem_unslashedOrbit.mp member).1
  have fit := fits i member
  simp only [getElem!_def, Array.getElem?_eq_getElem lt] at fit
  rw [scaledAtUnslashed_getD_of_mem member lt, AttestingSet.toNat_scaled fit]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem lt, Option.getD_some]
  -- `d * C / K ≤ d * (scale * K) / K = scale * d`.
  calc (rewards[i.toNat]).toNat * set.orbitCandidateCount.toNat / set.orbit.data.size
      ≤ (rewards[i.toNat]).toNat * (scale * set.orbit.data.size) / set.orbit.data.size :=
        Nat.div_le_div_right (Nat.mul_le_mul_left _ scaled)
    _ = scale * (rewards[i.toNat]).toNat := by
        rw [← Nat.mul_assoc, Nat.mul_div_cancel _ positive, Nat.mul_comm]

/-- Deltas applied in turn raise a measure by at most all their rewards. -/
private theorem DeltasRaise.applyAll_le {fork : Base.Fork} {measure : BeaconState preset fork → Nat}
    (raise : DeltasRaise measure) :
    ∀ {deltas : List RewardsAndPenalties} {state after : BeaconState preset fork},
      deltas.foldlM applyAllDeltas state = .ok after →
        measure after ≤ measure state + (deltas.map fun delta =>
          ((List.range state.validators.data.size).map fun index =>
            (delta.rewards.getD index 0).toNat).sum).sum
  | [], state, after, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp
  | delta :: rest, state, after, computed => by
    simp only [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨next, step, folded⟩ := computed
    have first : measure next ≤ measure state +
        ((List.range state.validators.data.size).map fun index =>
          (delta.rewards.getD index 0).toNat).sum :=
      raise.foldlM_applyDeltas_le step
    have others := DeltasRaise.applyAll_le raise folded
    rw [(sameSizes_applyAllDeltas step).1] at others
    simp only [List.map_cons, List.sum_cons]
    omega

/-- From PQ, the rewards raise a measure by at most the raw bounds plus `C * r` per flag.

The raw bounds are those of `getFlagIndexDeltas_rewards_le`, times 64 per active increment.

The orbit's scaled rewards of a flag add at most `C * r`, for raw rewards at most `r`.
-/
theorem processRewardsAndPenalties_measure_le_pq {config : Config} {fork : Base.Fork}
    {state after : BeaconState preset fork}
    {measure : BeaconState preset fork → Nat} (raise : DeltasRaise measure)
    (altair : .altair ≤ fork) (pq : .pq ≤ fork) (indexable : state.RegistryIndexable)
    (wellFormed : AttestingSetsWellFormed state) {set : AttestingSet preset}
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    (computed : processRewardsAndPenalties config state = .ok after)
    {total baseBalance perIncrement : Gwei} (active : flagRewardBalance state = .ok total)
    (baseRead : getBaseRewardTotal config state = .ok baseBalance)
    (per : getBaseRewardPerIncrement preset baseBalance = .ok perIncrement)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- Take a bound `r` for each flag.
    {r : Fin PARTICIPATION_FLAG_WEIGHTS.length → Nat}
    -- Each raw reward of a flag is at most `r`.
    (bounded : ∀ flagIndex (d : RewardsAndPenalties),
      getFlagIndexDeltas config state altair flagIndex = .ok d →
      ∀ j < state.validators.data.size, (d.rewards.getD j 0).toNat ≤ r flagIndex) :
    measure after *
        (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) ≤
      measure state *
          (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) +
        ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
          (participationFlagWeight fork flagIndex).toNat * perIncrement.toNat *
            ((participatingBalance flagIndex).toNat /
              preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2 +
          total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat *
            (set.orbitCandidateCount.toNat * r flagIndex)).sum := by
  set D := total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · rw [processRewardsAndPenalties_genesis config genesis] at computed
    cases computed
    exact Nat.le_add_right _ _
  obtain ⟨raw, flagDeltas, ⟨inactivityRewards, inactivityPenalties⟩, flagged, scaledOk, -,
    penalized, applied⟩ := processRewardsAndPenalties_altair_steps altair genesis computed
  obtain ⟨nodup, inside⟩ := wellFormed.orbit pq read
  let g : RewardsAndPenalties → RewardsAndPenalties :=
    fun d => { rewards := set.scaledAtUnslashed state d.rewards
               penalties := set.scaledAtUnslashed state d.penalties }
  -- The applied deltas are the raw ones, scaled at the unslashed orbit members only.
  have rawScaled : raw.mapM (scaleOrbitDeltas state pq) = .ok (raw.map g) :=
    mapM_eq_ok_map fun d member => by
      obtain ⟨y, ok⟩ := mapM_ok_of_mem (scaledOk pq) d member
      obtain ⟨rewards, penalties⟩ := d
      obtain ⟨rfl, -⟩ := scaleOrbitDeltas_eq_of_ok state pq set rewards penalties read nodup ok
      exact ok
  obtain rfl : flagDeltas = raw.map g := Except.ok.inj ((scaledOk pq).symm.trans rawScaled)
  have raised := DeltasRaise.applyAll_le raise applied
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, getInactivityPenaltyDeltas_rewards penalized, UInt64.toNat_zero, List.map_const',
    List.sum_replicate_nat, Nat.mul_zero, Nat.add_zero, List.map_map] at raised
  have flags := sum_map_le_sum_map_of_mapM_ok
    (value := fun d : RewardsAndPenalties =>
      ((List.range state.validators.data.size).map fun index =>
        ((g d).rewards.getD index 0).toNat).sum * D)
    (bound := fun flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length =>
      (participationFlagWeight fork flagIndex).toNat * perIncrement.toNat *
        ((participatingBalance flagIndex).toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2 +
      D * (set.orbitCandidateCount.toNat * r flagIndex))
    (fun flagIndex d step => by
      obtain ⟨indices, listed, weighs⟩ := weighed flagIndex
      obtain ⟨rewards, penalties⟩ := d
      have rawBound := getFlagIndexDeltas_rewards_le indexable step listed
        weighs active baseRead per
      have sizes := getFlagIndexDeltas_sizes step
      -- The scaling of these deltas succeeded, so each unslashed orbit delta times `C` fits.
      obtain ⟨y, yMember, yStep⟩ := exists_mem_of_mapM_ok flagged (List.mem_finRange flagIndex)
      obtain rfl : y = { rewards, penalties } := Except.ok.inj (yStep.symm.trans step)
      obtain ⟨_, scaledY⟩ := mapM_ok_of_mem (scaledOk pq) _ yMember
      have conv :=
        (scaleOrbitDeltas_eq_of_ok state pq set rewards penalties read nodup scaledY).2.2
      -- Slashed members keep their raw entries, which the raw part covers.
      have split := sum_scaledAtUnslashed_le state set (deltas := rewards) nodup inside
      have orbitSum := sum_unslashed_scaled_le_count (rewards := rewards) (r := r flagIndex)
        (fun i member => (conv i member).1)
        (fun i member => (conv i member).2.2.1)
        (fun i member => by
          have lt := inside i (AttestingSet.mem_unslashedOrbit.mp member).1
          have := bounded flagIndex _ step i.toNat lt
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (sizes.1 ▸ lt),
            Option.getD_some] at this
          simp only [getElem!_def, Array.getElem?_eq_getElem (sizes.1 ▸ lt)]
          exact this)
      have := Nat.mul_le_mul_right D (split.trans (Nat.add_le_add_left orbitSum _))
      rw [Nat.add_mul] at this
      calc _ ≤ _ := this
        _ ≤ _ := Nat.add_le_add rawBound (Nat.le_of_eq (Nat.mul_comm _ _)))
    flagged
  have scaledRaise := Nat.mul_le_mul_right D raised
  rw [Nat.add_mul, ← sum_map_mul_right _ _ raw] at scaledRaise
  exact Nat.le_trans scaledRaise (Nat.add_le_add_left flags _)

/-- From PQ, the rewards raise a measure by at most the raw bounds plus `scale * o` per flag.

The raw bounds are those of `getFlagIndexDeltas_rewards_le`, times 64 per active increment.

The orbit's scaled rewards of a flag add at most `scale * o`.

This holds for raw orbit rewards summing to at most `o` and `C ≤ scale * K`.
-/
theorem processRewardsAndPenalties_measure_le_pq_scaled {config : Config} {fork : Base.Fork}
    {state after : BeaconState preset fork}
    {measure : BeaconState preset fork → Nat} (raise : DeltasRaise measure)
    (altair : .altair ≤ fork) (pq : .pq ≤ fork) (indexable : state.RegistryIndexable)
    (wellFormed : AttestingSetsWellFormed state) {set : AttestingSet preset}
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    (computed : processRewardsAndPenalties config state = .ok after)
    {total baseBalance perIncrement : Gwei} (active : flagRewardBalance state = .ok total)
    (baseRead : getBaseRewardTotal config state = .ok baseBalance)
    (per : getBaseRewardPerIncrement preset baseBalance = .ok perIncrement)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- The candidates are at most `scale` per orbit seat.
    {scale : Nat} (scaleFit : set.orbitCandidateCount.toNat ≤ scale * set.orbit.data.size)
    -- Take a bound `o` for each flag.
    {o : Fin PARTICIPATION_FLAG_WEIGHTS.length → Nat}
    -- The raw rewards of a flag at the orbit sum to at most `o`.
    (orbitBounded : ∀ flagIndex (d : RewardsAndPenalties),
      getFlagIndexDeltas config state altair flagIndex = .ok d →
      (set.orbit.data.toList.map fun i => (d.rewards.getD i.toNat 0).toNat).sum ≤ o flagIndex) :
    measure after *
        (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) ≤
      measure state *
          (total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat) +
        ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun flagIndex =>
          (participationFlagWeight fork flagIndex).toNat * perIncrement.toNat *
            ((participatingBalance flagIndex).toNat /
              preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2 +
          total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat *
            (scale * o flagIndex)).sum := by
  set D := total.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * WEIGHT_DENOMINATOR.toNat
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · rw [processRewardsAndPenalties_genesis config genesis] at computed
    cases computed
    exact Nat.le_add_right _ _
  obtain ⟨raw, flagDeltas, ⟨inactivityRewards, inactivityPenalties⟩, flagged, scaledOk, -,
    penalized, applied⟩ := processRewardsAndPenalties_altair_steps altair genesis computed
  obtain ⟨nodup, inside⟩ := wellFormed.orbit pq read
  let g : RewardsAndPenalties → RewardsAndPenalties :=
    fun d => { rewards := set.scaledAtUnslashed state d.rewards
               penalties := set.scaledAtUnslashed state d.penalties }
  -- The applied deltas are the raw ones, scaled at the unslashed orbit members only.
  have rawScaled : raw.mapM (scaleOrbitDeltas state pq) = .ok (raw.map g) :=
    mapM_eq_ok_map fun d member => by
      obtain ⟨y, ok⟩ := mapM_ok_of_mem (scaledOk pq) d member
      obtain ⟨rewards, penalties⟩ := d
      obtain ⟨rfl, -⟩ := scaleOrbitDeltas_eq_of_ok state pq set rewards penalties read nodup ok
      exact ok
  obtain rfl : flagDeltas = raw.map g := Except.ok.inj ((scaledOk pq).symm.trans rawScaled)
  have raised := DeltasRaise.applyAll_le raise applied
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil, getInactivityPenaltyDeltas_rewards penalized, UInt64.toNat_zero, List.map_const',
    List.sum_replicate_nat, Nat.mul_zero, Nat.add_zero, List.map_map] at raised
  have flags := sum_map_le_sum_map_of_mapM_ok
    (value := fun d : RewardsAndPenalties =>
      ((List.range state.validators.data.size).map fun index =>
        ((g d).rewards.getD index 0).toNat).sum * D)
    (bound := fun flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length =>
      (participationFlagWeight fork flagIndex).toNat * perIncrement.toNat *
        ((participatingBalance flagIndex).toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) ^ 2 +
      D * (scale * o flagIndex))
    (fun flagIndex d step => by
      obtain ⟨indices, listed, weighs⟩ := weighed flagIndex
      obtain ⟨rewards, penalties⟩ := d
      have rawBound := getFlagIndexDeltas_rewards_le indexable step listed
        weighs active baseRead per
      have sizes := getFlagIndexDeltas_sizes step
      -- The scaling of these deltas succeeded, so each unslashed orbit delta times `C` fits.
      obtain ⟨y, yMember, yStep⟩ := exists_mem_of_mapM_ok flagged (List.mem_finRange flagIndex)
      obtain rfl : y = { rewards, penalties } := Except.ok.inj (yStep.symm.trans step)
      obtain ⟨_, scaledY⟩ := mapM_ok_of_mem (scaledOk pq) _ yMember
      have conv :=
        (scaleOrbitDeltas_eq_of_ok state pq set rewards penalties read nodup scaledY).2.2
      -- Slashed members keep their raw entries, which the raw part covers.
      have split := sum_scaledAtUnslashed_le state set (deltas := rewards) nodup inside
      have orbitSum := sum_unslashed_scaled_le_scale (rewards := rewards) (scale := scale)
        (fun i member => (conv i member).1)
        (fun i member => (conv i member).2.2.1) scaleFit
      have orbitSum' := orbitSum.trans (Nat.mul_le_mul_left scale (orbitBounded flagIndex _ step))
      have := Nat.mul_le_mul_right D (split.trans (Nat.add_le_add_left orbitSum' _))
      rw [Nat.add_mul] at this
      calc _ ≤ _ := this
        _ ≤ _ := Nat.add_le_add rawBound (Nat.le_of_eq (Nat.mul_comm _ _)))
    flagged
  have scaledRaise := Nat.mul_le_mul_right D raised
  rw [Nat.add_mul, ← sum_map_mul_right _ _ raw] at scaledRaise
  exact Nat.le_trans scaledRaise (Nat.add_le_add_left flags _)

/-- Cancel the previous-set denominator in the two PQ supply bounds (6a1619b43, `get_flag_index_deltas`).
One copy of the participating increments is at most the denominator; the other is priced at the current rate.
The three PQ weights total 56, so a flag base envelope of 35,217,026,560 gives 30,814,898,240 Gwei. -/
theorem pqFlagRise_le {fork : Base.Fork} (pq : .pq ≤ fork) {before after denom per base scale orbit : Nat}
    (positive : 0 < denom) (part extra : Fin PARTICIPATION_FLAG_WEIGHTS.length → Nat)
    (share : ∀ i, part i ≤ denom) (priced : ∀ i, per * part i ≤ base)
    (extras : (List.finRange PARTICIPATION_FLAG_WEIGHTS.length |>.map extra).sum ≤ orbit)
    (rise : after * (denom * 64) ≤ before * (denom * 64) +
      ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun i =>
        (participationFlagWeight fork i).toNat * per * (part i)^2 + denom * 64 * (scale * extra i)).sum) :
    after ≤ before + base * 56 / 64 + scale * orbit := by
  let w := fun i => (participationFlagWeight fork i).toNat
  have weights : ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map w).sum = 56 := by
    simp only [w, participationFlagWeight, pq, ↓reduceIte]
    decide
  have flags : ((List.finRange PARTICIPATION_FLAG_WEIGHTS.length).map fun i => w i * per * (part i)^2).sum ≤
      56 * (base * denom) := by
    rw [← weights, ← sum_map_mul_right]
    apply sum_map_le_sum_map
    intro i _
    calc _ = w i * ((per * part i) * part i) := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul (priced i) (share i))
  rw [List.sum_map_add, sum_map_mul_left, sum_map_mul_left] at rise
  have combined : after * 64 * denom ≤ (before * 64 + base * 56 + scale * orbit * 64) * denom := by
    calc _ = after * (denom * 64) := by ring
         _ ≤ _ := rise
         _ ≤ before * (denom * 64) + (56 * (base * denom) + denom * 64 * (scale * orbit)) :=
           Nat.add_le_add_left (Nat.add_le_add flags (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ extras))) _
         _ = _ := by ring
  have := Nat.le_of_mul_le_mul_right combined positive
  omega

end EthLib.Consensus
