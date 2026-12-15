module

public import EthLib.Consensus.Proofs.CoreDisplacement
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The honest core quorum across a core update

`plausible_liveness_pq` takes as its premise `quorum` that a core's honest members hold two thirds.

The stake is that of the core.

This module carries that quorum across one core update from one state.

One update of `compute_core_indices_and_update_churn` spends `A` on admitted stake.

It spends `2D` on displaced stake, within the carry and the churn `β`.

That is `computeCoreIndicesFrom_leaves`.

Let honest members of the previous core hold `H` of its stake `B`, with `3H ≥ 2B + 2β`.

Then they still hold two thirds of the new core, before balance changes.

They must be active at the epoch of the update.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config}

/-- A sum over the distinct elements of a list is at most the sum over the list. -/
private theorem stake_toFinset_le {l : List ValidatorIndex} (w : ValidatorIndex → Nat) :
    stake w l.toFinset ≤ (l.map w).sum := by
  classical
  induction l with
  | nil => simp [stake]
  | cons a rest ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    unfold stake at ih ⊢
    by_cases present : a ∈ rest.toFinset
    · rw [Finset.insert_eq_of_mem present]
      omega
    · rw [Finset.sum_insert present]
      omega

/-- **One core update keeps the honest two thirds, given a margin of twice its budget.**

Take the core update of `epoch` at `state`, reading the previous core of `previousSet`.

Let `honest` be members of that previous core, active at `epoch`.

Let three times their stake reach twice the previous core's stake, plus twice the carry and churn.

Then they hold two thirds of the new core's stake.

Stakes are effective balances at `state`.

During a leak with a nonempty core nothing enters, so the margin is not used. -/
theorem computeCoreIndicesFrom_honestQuorum {state after : BeaconState preset fork}
    {pq : .pq ≤ fork} {epoch previousEpoch : Epoch} {candidates core : List ValidatorIndex}
    {previousSet : AttestingSet preset}
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core))
    (previousEpochOk : liftArith (Uint64.subChecked epoch 1) = .ok previousEpoch)
    (previousOk : getAttestingSet state pq previousEpoch = .ok previousSet)
    (honest : Finset ValidatorIndex)
    (members : ∀ v ∈ honest, v ∈ previousSet.core.data.toList)
    (active : ∀ v ∈ honest, ∃ validator, state.validators.data[v.toNat]? = some validator ∧
      isActiveValidator validator epoch = true)
    {churn : Gwei} (churnOk : getCoreEntryChurnLimit config state = .ok churn)
    (margin : 2 * stake (effectiveBalanceNat state) previousSet.core.data.toList.toFinset +
        2 * ((state.coreEntryBalance pq).toNat + churn.toNat) ≤
      3 * stake (effectiveBalanceNat state) honest) :
    2 * stake (effectiveBalanceNat state) core.toFinset ≤
      3 * stake (effectiveBalanceNat state) (honest.filter (· ∈ core)) := by
  classical
  set w := effectiveBalanceNat state
  obtain ⟨previousEpoch', previousSet', displaced, admitted, epochOk', setOk', leaves, outside,
      nodup, -, origin, spent⟩ := computeCoreIndicesFrom_leaves computed
  obtain rfl : previousEpoch' = previousEpoch := by
    rw [previousEpochOk] at epochOk'
    exact (Except.ok.inj epochOk').symm
  obtain rfl : previousSet' = previousSet := by
    rw [previousOk] at setOk'
    exact (Except.ok.inj setOk').symm
  set P := previousSet'.core.data.toList.toFinset
  set Dset := displaced.toFinset
  -- An honest member stays in the core unless it is displaced.
  have kept : honest \ Dset ⊆ honest.filter (· ∈ core) := by
    intro v member
    obtain ⟨isHonest, notDisplaced⟩ := Finset.mem_sdiff.mp member
    refine Finset.mem_filter.mpr ⟨isHonest, ?_⟩
    by_contra gone
    rcases leaves v (members v isHonest) gone with displacedV | inactive
    · exact notDisplaced (List.mem_toFinset.mpr displacedV)
    · exact inactive (active v isHonest)
  -- The new core lies in the admitted members and the previous core without the displaced.
  have covered : core.toFinset ⊆ admitted.toFinset ∪ (P \ Dset) := by
    intro v member
    rcases origin v (List.mem_toFinset.mp member) with isAdmitted | inPrevious
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr isAdmitted)
    · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr inPrevious, ?_⟩)
      intro displacedV
      exact (outside v (List.mem_toFinset.mp displacedV)).2 (List.mem_toFinset.mp member)
  have inP : Dset ⊆ P := fun v member =>
    List.mem_toFinset.mpr (outside v (List.mem_toFinset.mp member)).1
  -- The stakes of the pieces.
  have honestLe : stake w honest ≤ stake w (honest.filter (· ∈ core)) + stake w Dset := by
    have split := stake_add_stake_sdiff (w := w) Dset honest
    have sub : stake w (honest \ Dset) ≤ stake w (honest.filter (· ∈ core)) := stake_mono kept
    have small : stake w (Dset \ honest) ≤ stake w Dset := stake_mono Finset.sdiff_subset
    omega
  have coreLe : stake w core.toFinset ≤ stake w admitted.toFinset + (stake w P - stake w Dset) := by
    have union := (stake_mono (w := w) covered).trans (stake_union_le _ _)
    have split := stake_add_stake_sdiff (w := w) Dset P
    have empty : Dset \ P = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr inP
    rw [empty, stake_empty] at split
    omega
  have displacedSum : stake w Dset = (displaced.map w).sum := by
    unfold stake
    exact List.sum_toFinset w nodup
  have admittedSum := stake_toFinset_le (l := admitted) w
  have dLe : stake w Dset ≤ stake w P := stake_mono inP
  rcases spent with ⟨rfl, rfl, -⟩ | ⟨churn', churnOk', budget⟩
  · -- Nothing enters or is displaced.
    have noDisplaced : stake w Dset = 0 := by simp [Dset, stake]
    have noAdmitted : stake w ([] : List ValidatorIndex).toFinset = 0 := by simp [stake]
    omega
  · obtain rfl : churn' = churn := by
      rw [churnOk] at churnOk'
      exact (Except.ok.inj churnOk').symm
    change (admitted.map w).sum + 2 * (displaced.map w).sum + _ ≤ _ at budget
    omega

end EthLib.Consensus
