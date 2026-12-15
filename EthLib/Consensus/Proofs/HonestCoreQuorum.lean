module

public import EthLib.Consensus.Proofs.CoreDisplacement
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreChain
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

/-- **The attesting-set update keeps the honest two thirds, given a margin of twice its budget.**

The update reads the core of `E + 1` and writes that of `E + 2`, for the update input's epoch `E`.

Let `honest` be members of the core read, active at `E + 2`.

Let three times their stake reach twice the read core's stake, plus twice the carry and churn.

Then they hold two thirds of the written core's stake, at the input's effective balances. -/
theorem updateWritten_honestQuorum {update after : BeaconState preset fork} {pq : .pq ≤ fork}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (computed : processAttestingSetUpdate config update pq = .ok after)
    (honest : Finset ValidatorIndex) (members : honest ⊆ Models.Network.updateRead pq update)
    (active : ∀ v ∈ honest, ∃ validator, update.validators.data[v.toNat]? = some validator ∧
      isActiveValidator validator (getCurrentEpoch update + 2) = true)
    {churn : Gwei} (churnOk : getCoreEntryChurnLimit config update = .ok churn)
    (margin : 2 * stake (effectiveBalanceNat update) (Models.Network.updateRead pq update) +
        2 * ((update.coreEntryBalance pq).toNat + churn.toNat) ≤
      3 * stake (effectiveBalanceNat update) honest) :
    2 * stake (effectiveBalanceNat update) (Models.Network.updateWritten config pq update) ≤
      3 * stake (effectiveBalanceNat update)
        (honest.filter (· ∈ Models.Network.updateWritten config pq update)) := by
  classical
  have writtenEq : Models.Network.updateWritten config pq update =
      Models.Network.heldCore pq after (getCurrentEpoch update + 2) := by
    unfold Models.Network.updateWritten
    rw [computed]
  rw [processAttestingSetUpdate_eq] at computed
  obtain ⟨epoch, epochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, writtenOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨⟨kept, rfl⟩, -, -⟩ := computeCoreIndicesFrom_spec coreOk
  obtain ⟨writtenEpoch, -, -⟩ := computeAttestingSet_spec writtenOk
  obtain ⟨previousEpoch, previous, previousEpochOk, previousOk, -, -⟩ :=
    computeCoreIndicesFrom_bounds coreOk
  -- The epoch written is the current one plus two, and the one read is one before it.
  obtain ⟨sum, sumOk, oneOk⟩ := bind_ok_iff.mp (mapError_ok_iff.mp epochOk)
  have sumEq := (addChecked_ok_iff.mp sumOk).2
  have epochEq := (addChecked_ok_iff.mp oneOk).2
  rw [lookahead] at sumEq
  simp only [UInt64.toNat_one] at sumEq epochEq
  have previousEq := (Uint64.subChecked_ok_iff.mp (mapError_ok_iff.mp previousEpochOk)).2
  simp only [UInt64.toNat_one] at previousEq
  have epochBound := epoch.toNat_lt
  have epochIs : epoch = getCurrentEpoch update + 2 := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega)
  have previousIs : previousEpoch = getCurrentEpoch update + 1 := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    omega)
  subst epochIs previousIs
  -- The written set holds the new core.
  have coreEq : written.core.data.toList = core := by
    unfold computeAttestingSet at writtenOk
    obtain ⟨_, -, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨storedCore, storedOk, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨_, -, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨_, -, writtenOk⟩ := bind_ok_iff.mp writtenOk
    simp only [pure, Except.pure, Except.ok.injEq] at writtenOk
    subst writtenOk
    exact toAttestingSetIndices_ok storedOk
  have read : getAttestingSet { { update with coreEntryBalance := fun _ => kept } with
      attestingSets := fun _ => ring } pq (getCurrentEpoch update + 2) = .ok written := by
    unfold getAttestingSet
    dsimp only
    rw [readCircular_writeCircular ringOk]
    simp [writtenEpoch, bind, Except.bind, pure, Except.pure]
  have writtenSet : Models.Network.updateWritten config pq update = core.toFinset := by
    rw [writtenEq, Models.Network.heldCore_of_ok read, coreEq]
  have readSet : Models.Network.updateRead pq update = previous.core.data.toList.toFinset :=
    Models.Network.heldCore_of_ok previousOk
  rw [writtenSet]
  rw [readSet] at members margin
  have filterEq : honest.filter (· ∈ core.toFinset) = honest.filter (· ∈ core) := by
    ext v
    simp
  rw [filterEq]
  exact computeCoreIndicesFrom_honestQuorum coreOk previousEpochOk previousOk
    honest (fun v member => List.mem_toFinset.mp (members member)) active churnOk margin

end EthLib.Consensus
