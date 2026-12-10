module

public import EthLib.Consensus.Proofs.Transition.OrbitScale
public import EthLib.Consensus.Proofs.Transition.RewardDeltas
public import EthLib.Consensus.Proofs.Participation
import EthLib.Base.Proofs.MapM
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-!
# From PQ, the flag deltas under the orbit scaling (r658, r659)

From PQ, `processRewardsAndPenalties` scales the flag deltas of the previous orbit by `C / K`.

Here `C = orbitCandidateCount` and `K = len(orbit)`.

Under the scenario assumption `PrevSetStakeWithin` (r589), a flag reward is at most `9·b·w / 64`.

A penalty is at most `b * w / 64` (`getFlagIndexDeltas_le_of_within`).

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
  exact ((List.mergeSort_perm _ _).map _).sum_eq.symm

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
      exact (List.mergeSort_perm _ _).subset active
  have insideP : ∀ index ∈ participating.dedup, index.toNat < state.validators.data.size :=
    fun index member => wellFormed.inRange pq _ previous previousOk index
      ((List.mergeSort_perm _ _).symm.subset (drawn member))
  rw [markIndices_congr (second := participating.dedup) fun _ => List.mem_dedup.symm,
    sumMarked_markIndices_eq_sum state (List.nodup_dedup _) insideP, members currentOk,
    ← AttestingSet.stake_eq_sumMarked state (wellFormed.nodup pq _ current currentOk)
      (wellFormed.inRange pq _ current currentOk)]
  exact (sum_le_of_subset _ (List.nodup_dedup _) drawn).trans
    (ratio previous current previousOk currentOk)

/-- From PQ, under the stake ratio, a flag reward is at most `9 * b * w / 64`.

A flag penalty is at most `b * w / 64`, for a bound `b` on the base rewards. -/
theorem getFlagIndexDeltas_le_of_within {config : Config} (pq : .pq ≤ fork)
    {state : BeaconState preset fork} {altair : .altair ≤ fork}
    (positive : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0) (within : state.RegistryWithinLimit)
    (wellFormed : AttestingSetsWellFormed state)
    (held : AttestingSetHeld state (getCurrentEpoch state))
    (previousHeld : AttestingSetHeld state (getPreviousEpoch state))
    (ratio : PrevSetStakeWithin state pq) {bound : Nat}
    (baseLe : ∀ {baseTotal base : Gwei} {index : ValidatorIndex},
      index.toNat < state.validators.data.size → getBaseRewardTotal config state = .ok baseTotal →
      getBaseReward state baseTotal index = .ok base → base.toNat ≤ bound)
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length} {rewards penalties : Array Gwei}
    (computed : getFlagIndexDeltas config state altair flagIndex = .ok (rewards, penalties))
    (j : Nat) (inside : j < state.validators.data.size) :
    (rewards.getD j 0).toNat * WEIGHT_DENOMINATOR.toNat ≤
        9 * (bound * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat) ∧
      (penalties.getD j 0).toNat * WEIGHT_DENOMINATOR.toNat ≤
        bound * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat := by
  have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.pos_of_ne_zero fun zero => positive (UInt64.toNat_inj.mp (by simpa using zero))
  have denominator : WEIGHT_DENOMINATOR.toNat = 64 := by decide
  obtain ⟨participating, participatingBalance, total, baseTotal, participatingOk, balanceOk,
    totalOk, baseTotalOk, entries⟩ := getFlagIndexDeltas_getD within.indexable computed
  -- The balance that set the flag is at most five times the active balance.
  obtain ⟨-, fitP, rfl⟩ := getTotalBalance_ok_iff.mp balanceOk
  rw [getTotalActiveBalance, getActiveValidatorIndicesChecked_of_within within held] at totalOk
  obtain ⟨-, fitA, rfl⟩ := getTotalBalance_ok_iff.mp totalOk
  have five := sumMarked_participating_le_five pq wellFormed held previousHeld ratio
    participatingOk
  set sP := sumMarked state.validators.data (markIndices state.validators.data.size
    participating)
  set sA := sumMarked state.validators.data (markIndices state.validators.data.size
    (getActiveValidatorIndices state (getCurrentEpoch state)))
  have toNatMax : ∀ s : Nat, s < 2 ^ 64 →
      (max preset.EFFECTIVE_BALANCE_INCREMENT s.toUInt64).toNat =
        max preset.EFFECTIVE_BALANCE_INCREMENT.toNat s := fun s lt => by
    rw [UInt64.max_def]
    have lt' : s < 18446744073709551616 := lt
    have : s.toUInt64.toNat = s := by simp [Nat.toUInt64_eq, Nat.mod_eq_of_lt lt']
    split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le, this] at h <;> simp [this] <;> omega
  have increments := increments_le
    (participating := max preset.EFFECTIVE_BALANCE_INCREMENT.toNat sP)
    (total := max preset.EFFECTIVE_BALANCE_INCREMENT.toNat sA) incPos (by omega)
  rw [show max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      (max preset.EFFECTIVE_BALANCE_INCREMENT.toNat sA) =
      max preset.EFFECTIVE_BALANCE_INCREMENT.toNat sA by omega] at increments
  have activePos : 0 < max preset.EFFECTIVE_BALANCE_INCREMENT.toNat sA /
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat := Nat.div_pos (by omega) incPos
  obtain ⟨eligible, -, notEligible, isEligible⟩ := entries j inside
  cases eligible
  · obtain ⟨zeroR, zeroP⟩ := notEligible rfl
    simp [zeroR, zeroP]
  obtain ⟨base, baseOk, present, absent⟩ := isEligible rfl
  have baseBound := baseLe (by rw [toNat_toUInt64_of_lt within inside]; exact inside)
    baseTotalOk baseOk
  have weighted : base.toNat * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat ≤
      bound * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat := Nat.mul_le_mul_right _ baseBound
  by_cases member : j.toUInt64 ∈ participating
  · obtain ⟨leak, -, value, penalty⟩ := present member
    rw [value, penalty, toNatMax _ fitP, toNatMax _ fitA, denominator]
    refine ⟨?_, by simp⟩
    split
    · simp
    · have quotient := reward_le_of_ratio
        (bw := base.toNat * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat) activePos increments
      have := Nat.div_mul_le_self
        ((5 + 4) * (base.toNat * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat)) 64
      calc _ ≤ (5 + 4) * (base.toNat * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat) / 64 * 64 :=
            Nat.mul_le_mul_right _ quotient
        _ ≤ 9 * (bound * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat) := by omega
  · obtain ⟨zero, penalty⟩ := absent member
    rw [zero, penalty, denominator]
    refine ⟨by simp, ?_⟩
    split
    · simp
    · have := Nat.div_mul_le_self (base.toNat * PARTICIPATION_FLAG_WEIGHTS[flagIndex].toNat) 64
      omega

/-! ## The scaling of one flag -/

/-- One step of the flag deltas keeps the number of rewards and of penalties. -/
private theorem addFlagDelta_sizes {state : BeaconState preset fork}
    {flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length}
    {participated : Array Bool} {total participatingIncrements activeIncrements : Gwei}
    {deltas next : Array Gwei × Array Gwei} {index : ValidatorIndex}
    (computed : addFlagDelta state flagIndex participated total participatingIncrements
      activeIncrements deltas index = .ok next) :
    next.1.size = deltas.1.size ∧ next.2.size = deltas.2.size := by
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
    (computed : getFlagIndexDeltas config state altair flagIndex = .ok (rewards, penalties)) :
    rewards.size = state.validators.data.size ∧ penalties.size = state.validators.data.size := by
  simp only [getFlagIndexDeltas, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, -, _, -, _, -, _, -, _, -, folded⟩ := computed
  exact foldlM_ok_invariant
    (fun deltas : Array Gwei × Array Gwei =>
      deltas.1.size = state.validators.data.size ∧ deltas.2.size = state.validators.data.size)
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
  have perm := List.mergeSort_perm (set.core.data.toList ++ set.orbit.data.toList)
    (fun a b => decide (a ≤ b))
  refine ⟨(List.nodup_append.mp (perm.nodup_iff.mp members)).2.1, fun i member => ?_⟩
  exact wellFormed.inRange pq epoch set read i
    (perm.symm.subset (List.mem_append_right _ (Array.mem_toList_iff.mpr member)))

/-- From PQ, what the orbit scaling of the previous set needs, for a bound `scale` on `C / K`.

The orbit is at most its candidates, fewer than `2^26` and at most `scale` times the orbit.
-/
def OrbitScaleFit (state : BeaconState preset fork) (pq : .pq ≤ fork) (scale : Nat) : Prop :=
  ∀ set : AttestingSet preset, getAttestingSet state pq (getPreviousEpoch state) = .ok set →
    set.orbit.data.size ≤ set.orbitCandidateCount.toNat ∧
      set.orbitCandidateCount.toNat < 2 ^ 26 ∧
      set.orbitCandidateCount.toNat ≤ scale * set.orbit.data.size

/-- From PQ, a flag's deltas are scaled when each delta times 64 is below `2^38 · 64`.

Each orbit entry becomes `d * C / K`, and every other entry stays. -/
theorem scaleOrbitDeltas_flag_ok {state : BeaconState preset fork} (pq : .pq ≤ fork)
    (wellFormed : AttestingSetsWellFormed state) {scale : Nat} (fit : OrbitScaleFit state pq scale)
    {set : AttestingSet preset}
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    {rewards penalties : Array Gwei}
    (sizes : rewards.size = state.validators.data.size ∧
      penalties.size = state.validators.data.size)
    (small : ∀ j < state.validators.data.size,
      (rewards.getD j 0).toNat * 64 < 2 ^ 38 * 64 ∧ (penalties.getD j 0).toNat * 64 < 2 ^ 38 * 64) :
    scaleOrbitDeltas state pq (rewards, penalties) =
      .ok (set.scaledAt rewards, set.scaledAt penalties) := by
  obtain ⟨nodup, inside⟩ := wellFormed.orbit pq read
  obtain ⟨size, count, -⟩ := fit set read
  refine scaleOrbitDeltas_ok state pq set rewards penalties read nodup
    (fun i member => ⟨sizes.1 ▸ inside i member, sizes.2 ▸ inside i member⟩) size
    fun i member => ?_
  have lt := inside i member
  obtain ⟨r, p⟩ := small i.toNat lt
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (sizes.1 ▸ lt),
    Array.getElem?_eq_getElem (sizes.2 ▸ lt), Option.getD_some] at r p
  simp only [getElem!_def, Array.getElem?_eq_getElem (sizes.1 ▸ lt),
    Array.getElem?_eq_getElem (sizes.2 ▸ lt)]
  exact ⟨fit_of_lt (by omega) count, fit_of_lt (by omega) count⟩

/-- A scaled entry times 64 is at most the raw bound off the orbit, or `9 * bw * scale` on it.

The raw entry times 64 must be at most both `9 * bw` and that bound. -/
theorem scaledAt_getD_le {state : BeaconState preset fork} {pq : .pq ≤ fork} {scale : Nat}
    (fit : OrbitScaleFit state pq scale) {set : AttestingSet preset}
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    {deltas : Array Gwei} {j bw low : Nat} (lt : j < deltas.size)
    (ratio : (deltas.getD j 0).toNat * 64 ≤ 9 * bw)
    (bounded : (deltas.getD j 0).toNat * 64 ≤ low) (small : (deltas.getD j 0).toNat < 2 ^ 38) :
    ((set.scaledAt deltas).getD j 0).toNat * 64 ≤ max low (9 * bw * scale) := by
  obtain ⟨size, count, scaled⟩ := fit set read
  simp only [AttestingSet.scaledAt, Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx,
    Array.getElem?_eq_getElem lt, Option.map_some, Option.getD_some] at ratio bounded small ⊢
  split
  · rename_i member
    have positive : 0 < set.orbit.data.size := by
      obtain ⟨i, inOrbit, -⟩ := List.mem_map.mp member
      exact Array.size_pos_of_mem (Array.mem_toList_iff.mp inOrbit)
    rw [AttestingSet.toNat_scaled size (fit_of_lt small count)]
    refine Nat.le_trans ?_ (Nat.le_max_right _ _)
    -- `d * C / K * 64 ≤ d * 64 * C / K ≤ 9 * bw * C / K ≤ 9 * bw * scale`.
    have step : deltas[j].toNat * set.orbitCandidateCount.toNat / set.orbit.data.size * 64 ≤
        9 * bw * set.orbitCandidateCount.toNat / set.orbit.data.size := by
      rw [Nat.le_div_iff_mul_le positive]
      have := Nat.div_mul_le_self (deltas[j].toNat * set.orbitCandidateCount.toNat)
        set.orbit.data.size
      calc _ = deltas[j].toNat * set.orbitCandidateCount.toNat / set.orbit.data.size *
              set.orbit.data.size * 64 := by ring
        _ ≤ deltas[j].toNat * set.orbitCandidateCount.toNat * 64 := Nat.mul_le_mul_right _ this
        _ = deltas[j].toNat * 64 * set.orbitCandidateCount.toNat := by ring
        _ ≤ 9 * bw * set.orbitCandidateCount.toNat := Nat.mul_le_mul_right _ ratio
    refine step.trans ((Nat.div_le_iff_le_mul_add_pred positive).mpr ?_)
    calc 9 * bw * set.orbitCandidateCount.toNat ≤ 9 * bw * (scale * set.orbit.data.size) :=
          Nat.mul_le_mul_left _ scaled
      _ = set.orbit.data.size * (9 * bw * scale) := by ring
      _ ≤ _ := Nat.le_add_right _ _
  · exact Nat.le_trans bounded (Nat.le_max_left _ _)

end EthLib.Consensus
