module

public import EthLib.Consensus.Proofs.CoreDisplacement
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreChain
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinKeyPath
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreReserves
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.WindowCapacity
import EthLib.Consensus.Proofs.Transition.SlashedPersistence
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The honest core quorum across a core update

`plausible_liveness_pq` takes as its premise `quorum` that a core's honest members hold two thirds.

The stake is that of the core.

This module carries that quorum across one core update from one state.

One update of `compute_core_indices_and_update_churn` spends `A` on admitted stake.

It spends `2D` on displaced stake, within `β`, the carry plus the churn.

That is `computeCoreIndicesFrom_leaves`.

Let honest members of the previous core hold `H` of its stake `B`, with `3H ≥ 2B + 2β`.

Then they still hold two thirds of the new core, before balance changes.

They must be active at the epoch of the update.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config}

/-- No honest validator is slashed in the state.

This is a premise of the honesty model, not a protocol fact.

A run checks that signatures verify, and it does not know what an honest validator signed.

So a bound on balances over every run can ask only of runs that end in such a state. -/
def HonestUnslashed (honest : Finset ValidatorIndex) (state : BeaconState preset fork) : Prop :=
  ∀ v ∈ honest, ∀ w, state.validators.data[v.toNat]? = some w → w.slashed = false

/-- A slashed flag never clears, so honest validators unslashed at a run's end are so before. -/
theorem HonestUnslashed.of_run {checks : SignatureChecks} {honest : Finset ValidatorIndex}
    {first last : ForkedBeaconState preset} (clean : HonestUnslashed honest last.state)
    (run : Run config checks first last) : HonestUnslashed honest first.state := by
  intro v member w found
  by_contra flag
  obtain ⟨later, read, marked⟩ := run.slashedPersistence _ _ found (by simpa using flag)
  exact absurd (clean v member later read) (by simp [marked])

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

During a leak with a nonempty core nothing enters, so the margin's budget part is not used.

A slack `S` added to the margin carries over to the result.

`C` bounds the core entry churn, wherever it is read. -/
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
    {C : Nat}
    (churnLe : ∀ churn, getCoreEntryChurnLimit config state = .ok churn → churn.toNat ≤ C)
    (S : Nat)
    (margin : 2 * stake (effectiveBalanceNat state) previousSet.core.data.toList.toFinset +
        2 * ((state.coreEntryBalance pq).toNat + C) + S ≤
      3 * stake (effectiveBalanceNat state) honest) :
    2 * stake (effectiveBalanceNat state) core.toFinset + S ≤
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
  · have bound := churnLe churn' churnOk'
    change (admitted.map w).sum + 2 * (displaced.map w).sum + _ ≤ _ at budget
    omega

/-- An attesting-set update is the core update of `E + 2` from the core of `E + 1`.

`E` is the update input's epoch.

It writes the core that `computeCoreIndicesFrom` returns, and reads the previous core. -/
theorem updateWritten_cases {update after : BeaconState preset fork} {pq : .pq ≤ fork}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (computed : processAttestingSetUpdate config update pq = .ok after) :
    ∃ (candidates core : List ValidatorIndex) (middle : BeaconState preset fork)
      (previous : AttestingSet preset),
      computeCoreIndicesFrom config update pq (getCurrentEpoch update + 2) candidates =
        .ok (middle, core) ∧
      liftArith (Uint64.subChecked (getCurrentEpoch update + 2) 1) =
        .ok (getCurrentEpoch update + 1) ∧
      getAttestingSet update pq (getCurrentEpoch update + 1) = .ok previous ∧
      Models.Network.updateWritten config pq update = core.toFinset ∧
      Models.Network.updateRead pq update = previous.core.data.toList.toFinset := by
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
  exact ⟨candidates, core, _, previous, coreOk, previousEpochOk, previousOk, writtenSet, readSet⟩

/-- **The attesting-set update keeps the honest two thirds, given a margin of twice its budget.**

The update reads the core of `E + 1` and writes that of `E + 2`, for the update input's epoch `E`.

Let `honest` be members of the core read, active at `E + 2`.

Let three times their stake reach twice the read core's stake, plus twice the carry and churn.

Then they hold two thirds of the written core's stake, at the input's effective balances.

A slack `S` added to the margin carries over to the result. -/
theorem updateWritten_honestQuorum {update after : BeaconState preset fork} {pq : .pq ≤ fork}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (computed : processAttestingSetUpdate config update pq = .ok after)
    (honest : Finset ValidatorIndex) (members : honest ⊆ Models.Network.updateRead pq update)
    (active : ∀ v ∈ honest, ∃ validator, update.validators.data[v.toNat]? = some validator ∧
      isActiveValidator validator (getCurrentEpoch update + 2) = true)
    {C : Nat}
    (churnLe : ∀ churn, getCoreEntryChurnLimit config update = .ok churn → churn.toNat ≤ C)
    (S : Nat)
    (margin : 2 * stake (effectiveBalanceNat update) (Models.Network.updateRead pq update) +
        2 * ((update.coreEntryBalance pq).toNat + C) + S ≤
      3 * stake (effectiveBalanceNat update) honest) :
    2 * stake (effectiveBalanceNat update) (Models.Network.updateWritten config pq update) + S ≤
      3 * stake (effectiveBalanceNat update)
        (honest.filter (· ∈ Models.Network.updateWritten config pq update)) := by
  classical
  obtain ⟨candidates, core, middle, previous, coreOk, previousEpochOk, previousOk, writtenSet,
    readSet⟩ := updateWritten_cases lookahead computed
  rw [writtenSet]
  rw [readSet] at members margin
  have filterEq : honest.filter (· ∈ core.toFinset) = honest.filter (· ∈ core) := by
    ext v
    simp
  rw [filterEq]
  exact computeCoreIndicesFrom_honestQuorum coreOk previousEpochOk previousOk
    honest (fun v member => List.mem_toFinset.mp (members member)) active churnLe S margin

/-- Two states with the same validators weigh every set alike. -/
theorem stake_balanceAt_of_validators {fork' : Fork} {state : BeaconState preset fork}
    {other : BeaconState preset fork'} (same : other.validators.data = state.validators.data)
    (S : Finset ValidatorIndex) :
    stake (fun v => balanceAt other v.toNat) S = stake (effectiveBalanceNat state) S := by
  refine stake_congr fun v _ => ?_
  rw [Models.Network.effectiveBalanceNat_eq_balanceAt]
  unfold balanceAt
  rw [same]

/-- **A run's update keeps the honest two thirds at the state after its slot.**

Take an attesting-set update of a run, at its step from `mid`.

Under the margin of `updateWritten_honestQuorum`, the honest members hold two thirds of it.

That is the core the update writes.

The stakes are read at the state after the slot step, which has the update input's validators.

A slack `S` added to the margin carries over to the result. -/
theorem _root_.EthLib.Consensus.Models.Network.Run.UpdateAt.honestQuorum
    {first last : ForkedBeaconState preset}
    {run : Run config checks first last} {mid update : BeaconState preset fork} {pq : .pq ≤ fork}
    (input : Models.Network.Run.UpdateAt run mid update) (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (honest : Finset ValidatorIndex) (members : honest ⊆ Models.Network.updateRead pq update)
    (active : ∀ v ∈ honest, ∃ validator, update.validators.data[v.toNat]? = some validator ∧
      isActiveValidator validator (getCurrentEpoch update + 2) = true)
    {C : Nat}
    (churnLe : ∀ churn, getCoreEntryChurnLimit config update = .ok churn → churn.toNat ≤ C)
    (S : Nat)
    (margin : 2 * stake (effectiveBalanceNat update) (Models.Network.updateRead pq update) +
        2 * ((update.coreEntryBalance pq).toNat + C) + S ≤
      3 * stake (effectiveBalanceNat update) honest) :
    ∃ (after : BeaconState preset fork)
      (computed : advanceSlotAcross config checks ⟨fork, mid⟩ = .ok ⟨fork, after⟩)
      (pre : Run config checks first ⟨fork, mid⟩) (post : Run config checks ⟨fork, after⟩ last),
      run = (pre.snoc (Step.slot computed)).append post ∧
      2 * stake (fun v => balanceAt after v.toNat) (Models.Network.updateWritten config pq update) +
          S ≤ 3 * stake (fun v => balanceAt after v.toNat)
          (honest.filter (· ∈ Models.Network.updateWritten config pq update)) := by
  obtain ⟨after, computed, pre, post, split, same⟩ := input.validators_eq
  obtain ⟨slotRun, next, -, -, -, -, -, updated⟩ := input
  have updatedPq : processAttestingSetUpdate config update pq = .ok next := by
    have edge := EpochStage.action_cases.mp updated
    simpa only [EpochStage.Edge, pq, ↓reduceDIte] using edge
  have quorum := updateWritten_honestQuorum lookahead updatedPq honest members active churnLe
    S margin
  refine ⟨after, computed, pre, post, split, ?_⟩
  rw [stake_balanceAt_of_validators (congrArg (·.data) same),
    stake_balanceAt_of_validators (congrArg (·.data) same)]
  exact quorum

/-- The state after a run's update slot holds the written core as its core of `E + 2`.

Here `E` is the update input's epoch.

The stages after the update keep every set. -/
theorem _root_.EthLib.Consensus.Models.Network.Run.UpdateAt.heldCore_after
    {first last : ForkedBeaconState preset}
    {run : Run config checks first last} {mid update : BeaconState preset fork} {pq : .pq ≤ fork}
    (input : Models.Network.Run.UpdateAt run mid update) :
    ∃ (after : BeaconState preset fork)
      (computed : advanceSlotAcross config checks ⟨fork, mid⟩ = .ok ⟨fork, after⟩)
      (pre : Run config checks first ⟨fork, mid⟩) (post : Run config checks ⟨fork, after⟩ last),
      run = (pre.snoc (Step.slot computed)).append post ∧
      after.validators = update.validators ∧
      (getCurrentEpoch after).toNat = (getCurrentEpoch update).toNat + 1 ∧
      Models.Network.heldCore pq after (getCurrentEpoch update + 2) =
        Models.Network.updateWritten config pq update := by
  obtain ⟨after, computed, pre, post, split, same⟩ := input.validators_eq
  obtain ⟨slotRun, next, computed', -, lastSlot, epochOk, head, updated⟩ := input
  -- The slot step is a function, so both splits end at the same state.
  have result : after = slotRun.result := by
    have := Except.ok.inj (computed.symm.trans computed')
    cases this
    rfl
  subst result
  -- The slot step moves to the next epoch, and the update input keeps `mid`'s slot.
  have moved : (getCurrentEpoch slotRun.result).toNat = (getCurrentEpoch update).toNat + 1 := by
    have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
    obtain ⟨_, cachedEq⟩ := processSlot_ok slotRun.cachedOk
    have cachedSlot : slotRun.cached.slot = mid.slot := by rw [cachedEq]
    have slot := (stepKeeps_epochTrace altair head).2.1
    have updateSlot : update.slot = mid.slot := slot.trans cachedSlot
    have nextSlot := slotRun.next_toNat
    have divides : preset.SLOTS_PER_EPOCH.toNat ∣ slotRun.next.toNat := by
      have := congrArg UInt64.toNat lastSlot
      rw [UInt64.toNat_mod] at this
      exact Nat.dvd_of_mod_eq_zero this
    have resultSlot : slotRun.result.slot = slotRun.next := rfl
    rw [getCurrentEpoch_toNat slotRun.result, getCurrentEpoch_toNat update, resultSlot,
      updateSlot, nextSlot, Nat.succ_div]
    simp only [nextSlot ▸ divides, ↓reduceIte]
  refine ⟨_, computed, pre, post, split, same, moved, ?_⟩
  obtain ⟨before, next', head', updated', tail⟩ := processEpoch_cut .attestingSetUpdate epochOk
  have sameInput : update = before := by
    have := (EpochTrace.run_ok_iff.mpr head).symm.trans (EpochTrace.run_ok_iff.mpr head')
    exact Except.ok.inj this
  subst sameInput
  have sameNext : next = next' := Except.ok.inj (updated.symm.trans updated')
  subst sameNext
  have edge := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  have tailSets : SetsKept next slotRun.epoched :=
    tail.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  unfold Models.Network.updateWritten
  rw [edge]
  apply Models.Network.heldCore_congr
  rw [(SetsKept.of_eq (state := slotRun.epoched) (after := slotRun.result)).getAttestingSet_eq,
    tailSets.getAttestingSet_eq]

/-- A run from the state after an update slot keeps its core of `E + 2` through epoch `E + 2`.

The state after the slot is at `E + 1`, so `E + 2` is its next epoch (`Run.getAttestingSet_next`).
-/
theorem heldCore_of_run_next (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (three : preset.ATTESTING_SET_EPOCHS = 3) {after : BeaconState preset fork}
    {last : ForkedBeaconState preset} {checks : SignatureChecks}
    (post : Run config checks ⟨fork, after⟩ last) (pq : .pq ≤ fork) (pqLast : .pq ≤ last.fork)
    {E : Epoch} (moved : (getCurrentEpoch after).toNat = E.toNat + 1)
    (fits : E.toNat + 2 < 2 ^ 64)
    (high : (getCurrentEpoch last.state).toNat ≤ E.toNat + 2) :
    Models.Network.heldCore pqLast last.state (E + 2) =
      Models.Network.heldCore pq after (E + 2) := by
  have plusTwo : (E + 2).toNat = E.toNat + 2 := by
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt fits]
  unfold Models.Network.heldCore
  rw [Models.Network.Run.getAttestingSet_next lookahead three post pq pqLast
    (by change (E + 2).toNat = (getCurrentEpoch after).toNat + 1; omega)
    (by change _ ≤ (getCurrentEpoch after).toNat + 2; omega)]

/-- Removing a set of members costs at most their count times a bound on each weight.

This is the `L` term: the honest core members in the committees of the last slot. -/
theorem stake_le_sdiff_add_card {w : ValidatorIndex → Nat} {M : Nat} (bounded : ∀ v, w v ≤ M)
    (S T : Finset ValidatorIndex) : stake w S ≤ stake w (S \ T) + T.card * M := by
  classical
  have split : stake w (S \ T) + stake w (S ∩ T) = stake w S := by
    unfold stake
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have inter : stake w (S ∩ T) ≤ T.card * M := by
    calc stake w (S ∩ T) ≤ stake w T := stake_mono Finset.inter_subset_right
      _ ≤ ∑ _v ∈ T, M := Finset.sum_le_sum fun v _ => bounded v
      _ = T.card * M := Finset.sum_const_nat fun _ _ => rfl
  omega

/-- The committees that `plausible_liveness_pq`'s premise reads are `slotCommitteeMembers`.

So their distinct members are at most `slotCommitteeMembers`'s size.

Committees with no member read no shuffle, so then `slotCommitteeMembers` can fail.

`committees_card_le_slotCommitteeMembers_of_preset` rules that out on mainnet. -/
theorem committees_card_le_slotCommitteeMembers {state : BeaconState preset fork}
    {committees : List (Array ValidatorIndex)}
    (read : (List.range (getCommitteeCountPerSlot state (getCurrentEpoch state)).toNat).mapM
      (fun position => getBeaconCommittee state state.slot position.toUInt64) = .ok committees) :
    (committees.flatMap Array.toList).toFinset = ∅ ∨
      ∃ members, slotCommitteeMembers state state.slot = .ok members ∧
        (committees.flatMap Array.toList).toFinset.card ≤ members.size := by
  rcases Finset.eq_empty_or_nonempty (committees.flatMap Array.toList).toFinset with empty | some
  · exact .inl empty
  -- A committee with a member read the shuffle of the epoch.
  obtain ⟨_, inside⟩ := some
  obtain ⟨committee, listed, member⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp inside)
  obtain ⟨_, -, made⟩ := mapM_ok_mem read committee listed
  obtain ⟨_, _, shuffleOk⟩ := attesterShuffle_ok_of_getBeaconCommittee made
    (Array.size_pos_of_mem (Array.mem_toList_iff.mp member))
  refine .inr ⟨committees.toArray.flatten, ?_, ?_⟩
  · rw [slotCommitteeMembers_eq_of_attesterShuffle shuffleOk, foldlM_append_eq_flatten_mapM]
    rw [show computeEpochAtSlot preset state.slot = getCurrentEpoch state from rfl, read]
    simp [bind, Except.bind, pure, Except.pure]
  · refine (List.toFinset_card_le _).trans ?_
    apply le_of_eq
    rw [List.length_flatMap, Array.size_flatten, ← Array.sum_toList, Array.toList_map]
    simp

/-- For a preset within the shuffle's limits, the committees have at most the slot's member count.

This is `committees_card_le_slotCommitteeMembers` without its empty case.

Mainnet and minimal meet both limits, so a caller there needs no further premise. -/
theorem committees_card_le_slotCommitteeMembers_of_preset
    -- The shuffle runs at most 256 rounds.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256)
    -- An epoch has at most `2 ^ 40` slots.
    (slots : preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 40)
    {state : BeaconState preset fork} {committees : List (Array ValidatorIndex)}
    -- Every committee of the state's slot reads.
    (read : (List.range (getCommitteeCountPerSlot state (getCurrentEpoch state)).toNat).mapM
      (fun position => getBeaconCommittee state state.slot position.toUInt64) = .ok committees) :
    -- The members of the slot read, and the committees have at most that many distinct members.
    ∃ members, slotCommitteeMembers state state.slot = .ok members ∧
      (committees.flatMap Array.toList).toFinset.card ≤ members.size := by
  rcases committees_card_le_slotCommitteeMembers read with empty | found
  · obtain ⟨arr, arrOk⟩ := slotCommitteeMembers_ok_of_reads (slot := state.slot) rounds slots
      (mapM_ok_of_mem read)
    exact ⟨arr, arrOk, by rw [empty, Finset.card_empty]; exact Nat.zero_le _⟩
  · exact found

/-- **The quorum at a later state, from a margin at an earlier one.**

Take a core `C` and honest members `K`, weighed by `a` at an earlier state and `t` at a later one.

The core rises by at most `R`, and the honest members fall by at most `F`.

Each weight at `t` is at most `M`, and `T` holds the committee members of the last slot.

If `3 a(K) ≥ 2 a(C) + 2R + 3F + 3 |T| M`, the honest members outside `T` hold two thirds at `t`. -/
theorem quorum_of_margin {a t : ValidatorIndex → Nat} {C K T : Finset ValidatorIndex}
    {R F M : Nat} (rise : stake t C ≤ stake a C + R) (fall : stake a K ≤ stake t K + F)
    (bounded : ∀ v, t v ≤ M)
    (margin : 2 * stake a C + 2 * R + 3 * F + 3 * (T.card * M) ≤ 3 * stake a K) :
    2 * stake t C ≤ 3 * stake t (K \ T) := by
  have cut := stake_le_sdiff_add_card bounded K T
  omega

/-- **The quorum premise at the end of `e + 1`, from `x`.**

Take a PQ run from `x` in epoch `e` to `t` in epoch `e + 1`.

The core that `t` reads for its epoch is the core of `e + 1` that `x` holds.

That is `Run.getAttestingSet_next`.

Weigh it at `x`, with the honest members of `x`'s core of `e + 1` that are in it.

With the margin of `quorum_of_margin`, the premise of `plausible_liveness_pq` holds at `t`.

`R`, `F` and `M` bound the core's rise, the honest fall and each weight.

`N` bounds the committee members. -/
theorem quorum_next_epoch {checks : SignatureChecks} (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (three : preset.ATTESTING_SET_EPOCHS = 3) {x t : BeaconState preset .pq}
    (run : Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩)
    (next : (getCurrentEpoch t).toNat = (getCurrentEpoch x).toNat + 1)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet)
    {committees : List (Array ValidatorIndex)} (honest : Finset ValidatorIndex) {R F M N : Nat}
    (rise : stake (fun v => balanceAt t v.toNat) attestingSet.core.data.toList.toFinset ≤
      stake (fun v => balanceAt x v.toNat) attestingSet.core.data.toList.toFinset + R)
    (fall : stake (fun v => balanceAt x v.toNat) (honest.filter (· ∈ attestingSet.core.data)) ≤
      stake (fun v => balanceAt t v.toNat) (honest.filter (· ∈ attestingSet.core.data)) + F)
    (bounded : ∀ v : ValidatorIndex, balanceAt t v.toNat ≤ M)
    (count : (committees.flatMap Array.toList).toFinset.card ≤ N)
    (margin : 2 * stake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch t)) +
        2 * R + 3 * F + 3 * (N * M) ≤
      3 * stake (fun v => balanceAt x v.toNat)
        (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch t)))) :
    2 * stake (fun index => balanceAt t index.toNat) attestingSet.core.data.toList.toFinset ≤
      3 * stake (fun index => balanceAt t index.toNat)
        (honest.filter (· ∈ attestingSet.core.data) \ (committees.flatMap Array.toList).toFinset)
    := by
  classical
  -- `x` holds the core that `t` reads.
  have held : Models.Network.heldCore (by decide) x (getCurrentEpoch t) =
      attestingSet.core.data.toList.toFinset := by
    have same := Models.Network.Run.getAttestingSet_next (e := getCurrentEpoch t) lookahead three
      run (Nat.le_refl _) (Nat.le_refl _) next (Nat.le_trans (Nat.le_of_eq next) (Nat.le_succ _))
    unfold Models.Network.heldCore
    rw [← same, read]
  have filterEq : honest.filter (· ∈ attestingSet.core.data.toList.toFinset) =
      honest.filter (· ∈ attestingSet.core.data) := by
    ext v
    simp
  rw [held, filterEq] at margin
  refine quorum_of_margin rise fall bounded (Nat.le_trans ?_ margin)
  have := Nat.mul_le_mul_right M count
  omega

/-- Within one epoch a run from `x` holds at most `x`'s core-entry carry.

It runs no attesting-set update, so the core ledger's admitted bound reads only the carries. -/
theorem Run.coreEntryBalance_le_of_same_epoch {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (pq : .pq ≤ fork) {x mid : BeaconState preset fork}
    (run : Run config checks ⟨fork, x⟩ ⟨fork, mid⟩)
    (sized : AttestingSetsSized config x) (nodup : AttestingSetsNodup x)
    (same : getCurrentEpoch mid = getCurrentEpoch x) :
    (mid.coreEntryBalance pq).toNat ≤ (x.coreEntryBalance pq).toNat := by
  obtain ⟨updates, ledger⟩ := Models.Network.Run.coreLedger (churn := 2 ^ 64) lookahead three pq
    run sized nodup (fun _ _ limit _ => Nat.le_of_lt limit.toNat_lt)
  have empty : updates = [] := by
    have := ledger.length
    rw [same] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  have := ledger.admitted
  subst empty
  simpa [Models.Network.coreAdmittedSum, Models.Network.coreDepartedSlashedSum,
    Models.Network.coreDepartedUnslashedSum] using this

/-- The update input of a run's update holds the carry of the state its slot starts from.

The slot caching and the epoch stages before the update keep the carry. -/
theorem _root_.EthLib.Consensus.Models.Network.Run.UpdateAt.coreEntryBalance_eq
    {first last : ForkedBeaconState preset}
    {run : Run config checks first last} {mid update : BeaconState preset fork}
    (input : Models.Network.Run.UpdateAt run mid update) :
    update.coreEntryBalance = mid.coreEntryBalance := by
  obtain ⟨slotRun, -, -, -, -, -, head, -⟩ := input
  obtain ⟨_, cachedEq⟩ := processSlot_ok slotRun.cachedOk
  have cachedBank : slotRun.cached.coreEntryBalance = mid.coreEntryBalance := by rw [cachedEq]
  exact (coreKept_epochTrace (by decide) head).trans cachedBank

/-- **The core of `e + 2` is the one the run's first update writes.**

Take a PQ run from `x` in epoch `e` to `t` in epoch `e + 2`.

The run's first attesting-set update runs at `e` and reads `x`'s core of `e + 1`.

The core that `t` holds for `e + 2` is the one it writes.

The run splits at its slot step, and the state after it has the update input's validators.

The update input holds at most `x`'s core-entry carry. -/
theorem Run.core_two_epochs {checks : SignatureChecks} (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (three : preset.ATTESTING_SET_EPOCHS = 3) (pq : .pq ≤ fork) {x t : BeaconState preset fork}
    (run : Run config checks ⟨fork, x⟩ ⟨fork, t⟩)
    (sized : AttestingSetsSized config x) (nodup : AttestingSetsNodup x)
    (two : (getCurrentEpoch t).toNat = (getCurrentEpoch x).toNat + 2) :
    ∃ (mid update after : BeaconState preset fork),
      Models.Network.Run.UpdateAt run mid update ∧
      getCurrentEpoch update = getCurrentEpoch x ∧
      Models.Network.updateRead pq update =
        Models.Network.heldCore pq x (getCurrentEpoch x + 1) ∧
      Models.Network.heldCore pq t (getCurrentEpoch x + 2) =
        Models.Network.updateWritten config pq update ∧
      after.validators = update.validators ∧
      (getCurrentEpoch after).toNat = (getCurrentEpoch x).toNat + 1 ∧
      Nonempty (Run config checks ⟨fork, x⟩ ⟨fork, after⟩) ∧
      Nonempty (Run config checks ⟨fork, after⟩ ⟨fork, t⟩) ∧
      (update.coreEntryBalance pq).toNat ≤ (x.coreEntryBalance pq).toNat := by
  -- Only the ledger's shape is read, so any churn bound serves.
  obtain ⟨updates, ledger⟩ := Models.Network.Run.coreLedger (churn := 2 ^ 64) lookahead three pq
    run sized nodup (fun _ _ limit _ => Nat.le_of_lt limit.toNat_lt)
  have length : updates.length = 2 := by
    have := ledger.length
    omega
  have inside : 0 < updates.length := by omega
  obtain ⟨mid, input, midEpoch, ⟨toMid⟩⟩ := ledger.onRun 0 inside
  have epochZero := ledger.epochAt 0 inside
  have readZero := ledger.readAt 0 inside
  obtain ⟨after, computed, pre, post, -, same, moved, written⟩ := input.heldCore_after (pq := pq)
  have updateEpoch : getCurrentEpoch updates[0] = getCurrentEpoch x :=
    UInt64.toNat_inj.mp (by omega)
  rw [updateEpoch] at written moved
  have fits : (getCurrentEpoch x).toNat + 2 < 2 ^ 64 := two ▸ (getCurrentEpoch t).toNat_lt
  have carried := heldCore_of_run_next lookahead three post pq pq moved fits (by
    change (getCurrentEpoch t).toNat ≤ _
    omega)
  have carry : (updates[0].coreEntryBalance pq).toNat ≤ (x.coreEntryBalance pq).toNat := by
    rw [input.coreEntryBalance_eq]
    exact Run.coreEntryBalance_le_of_same_epoch lookahead three pq toMid sized nodup
      (midEpoch.trans updateEpoch)
  refine ⟨mid, updates[0], after, input, updateEpoch, ?_, carried.trans written, same, moved,
    ⟨pre.snoc (Step.slot computed)⟩, ⟨post⟩, carry⟩
  rw [readZero]
  rfl

/-- **The quorum premise at the end of `e + 2`, from the run's update.**

Take a PQ run from `x` in epoch `e` to `t` in epoch `e + 2`.

The core that `t` reads is the one the run's update at `e` writes (`Run.core_two_epochs`).

`atUpdate` asks the update's margin, with slack `2R + 3F + 3NM`, at that update's input.

Its carry term reads `x`'s carry, which bounds the update input's.

It may assume that the update reads `x`'s core of `e + 1`.

The honest members it counts are in the core read, and active at `e + 2`.

`rises` and `falls` bound the core's rise and the honest fall to `t`.

They are asked from each state reached from `x`.

Then the premise of `plausible_liveness_pq` holds at `t`. -/
theorem quorum_two_epochs {checks : SignatureChecks} (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (three : preset.ATTESTING_SET_EPOCHS = 3) (pq : .pq ≤ fork) {x t : BeaconState preset fork}
    (run : Run config checks ⟨fork, x⟩ ⟨fork, t⟩)
    (sized : AttestingSetsSized config x) (nodup : AttestingSetsNodup x)
    (two : (getCurrentEpoch t).toNat = (getCurrentEpoch x).toNat + 2)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet t pq (getCurrentEpoch t) = .ok attestingSet)
    {committees : List (Array ValidatorIndex)} (honest : Finset ValidatorIndex) {R F M N C : Nat}
    (atUpdate : ∀ mid update, Models.Network.Run.UpdateAt run mid update →
      getCurrentEpoch update = getCurrentEpoch x →
      Models.Network.updateRead pq update = Models.Network.heldCore pq x (getCurrentEpoch x + 1) →
      (∀ v ∈ honest.filter (· ∈ Models.Network.updateRead pq update), ∃ validator,
        update.validators.data[v.toNat]? = some validator ∧
          isActiveValidator validator (getCurrentEpoch update + 2) = true) ∧
      (∀ churn, getCoreEntryChurnLimit config update = .ok churn → churn.toNat ≤ C) ∧
        2 * stake (effectiveBalanceNat update) (Models.Network.updateRead pq update) +
            2 * ((x.coreEntryBalance pq).toNat + C) +
            (2 * R + 3 * F + 3 * (N * M)) ≤
          3 * stake (effectiveBalanceNat update)
            (honest.filter (· ∈ Models.Network.updateRead pq update)))
    (rises : ∀ s : BeaconState preset fork, Nonempty (Run config checks ⟨fork, x⟩ ⟨fork, s⟩) →
      Nonempty (Run config checks ⟨fork, s⟩ ⟨fork, t⟩) →
      stake (fun v => balanceAt t v.toNat) attestingSet.core.data.toList.toFinset ≤
        stake (fun v => balanceAt s v.toNat) attestingSet.core.data.toList.toFinset + R)
    (falls : ∀ s : BeaconState preset fork, Nonempty (Run config checks ⟨fork, x⟩ ⟨fork, s⟩) →
      Nonempty (Run config checks ⟨fork, s⟩ ⟨fork, t⟩) →
      stake (fun v => balanceAt s v.toNat) (honest.filter (· ∈ attestingSet.core.data)) ≤
        stake (fun v => balanceAt t v.toNat) (honest.filter (· ∈ attestingSet.core.data)) + F)
    (bounded : ∀ v : ValidatorIndex, balanceAt t v.toNat ≤ M)
    (count : (committees.flatMap Array.toList).toFinset.card ≤ N) :
    2 * stake (fun index => balanceAt t index.toNat) attestingSet.core.data.toList.toFinset ≤
      3 * stake (fun index => balanceAt t index.toNat)
        (honest.filter (· ∈ attestingSet.core.data) \ (committees.flatMap Array.toList).toFinset)
    := by
  classical
  obtain ⟨mid, update, after, input, updateEpoch, readEq, coreEq, same, -, toAfter, ⟨post⟩,
    carry⟩ :=
    Run.core_two_epochs lookahead three pq run sized nodup two
  obtain ⟨active, churnLe, marginX⟩ := atUpdate mid update input updateEpoch readEq
  have margin : 2 * stake (effectiveBalanceNat update) (Models.Network.updateRead pq update) +
      2 * ((update.coreEntryBalance pq).toNat + C) + (2 * R + 3 * F + 3 * (N * M)) ≤
      3 * stake (effectiveBalanceNat update)
        (honest.filter (· ∈ Models.Network.updateRead pq update)) := by
    omega
  obtain ⟨-, next, -, -, -, -, -, updated⟩ := input
  have edge : processAttestingSetUpdate config update pq = .ok next := by
    have := EpochStage.action_cases.mp updated
    simpa only [EpochStage.Edge, pq, ↓reduceDIte] using this
  have quorum := updateWritten_honestQuorum lookahead edge
    (honest.filter (· ∈ Models.Network.updateRead pq update))
    (fun _ member => (Finset.mem_filter.mp member).2) active churnLe _ margin
  -- The written core is the one `t` reads.
  have epochT : getCurrentEpoch x + 2 = getCurrentEpoch t := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (two ▸ (getCurrentEpoch t).toNat_lt)]
    omega)
  have written : Models.Network.updateWritten config pq update =
      attestingSet.core.data.toList.toFinset := by
    rw [← coreEq, epochT, Models.Network.heldCore_of_ok read]
  rw [written, ← stake_balanceAt_of_validators (other := after) (congrArg (·.data) same),
    ← stake_balanceAt_of_validators (other := after) (congrArg (·.data) same)] at quorum
  -- The honest members it counts are honest members of the core `t` reads.
  have sub : (honest.filter (· ∈ Models.Network.updateRead pq update)).filter
      (· ∈ attestingSet.core.data.toList.toFinset) ⊆
        honest.filter (· ∈ attestingSet.core.data) := by
    intro v member
    simp only [Finset.mem_filter, List.mem_toFinset, Array.mem_toList_iff] at member ⊢
    exact ⟨member.1.1, member.2⟩
  have more := stake_mono (w := fun v => balanceAt after v.toNat) sub
  refine quorum_of_margin (rises after toAfter ⟨post⟩) (falls after toAfter ⟨post⟩) bounded ?_
  have := Nat.mul_le_mul_right M count
  omega

/-- **The honest core quorum of `plausible_liveness_pq`, from margins along runs from `x`.**

Take a PQ state `x` in epoch `e`, and runs from it to the last slots of `e + 1` and `e + 2`.

The conclusion is the premise `quorum` of `plausible_liveness_pq`, for every such run.

`R` and `F` bound the core's rise and the honest fall between two states reached from `x`.

The later state is at most `e + 2`.

`M` bounds each weight at the end, and `N` the members of the last slot's committees.

`atNext` is the margin at `x` for the core of `e + 1`.

`atUpdate` is the margin at the input of each run's update at `e`, with slack `2R + 3F + 3NM`.

Its carry term reads `x`'s carry. -/
theorem quorum_of_margins (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    -- The ring of attesting sets holds three epochs.
    (three : preset.ATTESTING_SET_EPOCHS = 3) {x : BeaconState preset .pq}
    -- The attesting sets of `x` are within their sizes.
    (sized : AttestingSetsSized config x)
    -- They hold each validator once.
    (nodup : AttestingSetsNodup x)
    -- These are the honest validators.
    (honest : Finset ValidatorIndex) {R F M N C : Nat}
    -- Between two states of a run from `x`, the core rises by at most `R`.
    --
    -- It asks only of a later state where no honest validator is slashed.
    (rises : ∀ (s t : BeaconState preset .pq), Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, s⟩) →
      Nonempty (Run config .bls ⟨.pq, s⟩ ⟨.pq, t⟩) →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest t →
      ∀ attestingSet : AttestingSet preset,
        getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet →
        stake (fun v => balanceAt t v.toNat) attestingSet.core.data.toList.toFinset ≤
          stake (fun v => balanceAt s v.toNat) attestingSet.core.data.toList.toFinset + R)
    -- Between the same states, the honest members of the core fall by at most `F`.
    (falls : ∀ (s t : BeaconState preset .pq), Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, s⟩) →
      Nonempty (Run config .bls ⟨.pq, s⟩ ⟨.pq, t⟩) →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest t →
      ∀ attestingSet : AttestingSet preset,
        getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet →
        stake (fun v => balanceAt s v.toNat) (honest.filter (· ∈ attestingSet.core.data)) ≤
          stake (fun v => balanceAt t v.toNat) (honest.filter (· ∈ attestingSet.core.data)) + F)
    -- Each weight is at most `M`.
    (bounded : ∀ (t : BeaconState preset .pq), Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩) →
      ∀ v : ValidatorIndex, balanceAt t v.toNat ≤ M)
    -- The committees of a slot hold at most `N` validators.
    (count : ∀ (t : BeaconState preset .pq), Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩) →
      ∀ committees : List (Array ValidatorIndex),
      (List.range (getCommitteeCountPerSlot t (getCurrentEpoch t)).toNat).mapM
        (fun position => getBeaconCommittee t t.slot position.toUInt64) = .ok committees →
      (committees.flatMap Array.toList).toFinset.card ≤ N)
    -- This is the margin at `x`, for the core of the next epoch.
    (atNext : 2 * stake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) +
        2 * R + 3 * F + 3 * (N * M) ≤
      3 * stake (fun v => balanceAt x v.toNat)
        (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))))
    -- This is the margin at the update of a run whose end has no honest validator slashed.
    (atUpdate : ∀ (t : BeaconState preset .pq) (run : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      HonestUnslashed honest t →
      ∀ mid update : BeaconState preset .pq, Models.Network.Run.UpdateAt run mid update →
      getCurrentEpoch update = getCurrentEpoch x →
      Models.Network.updateRead (by decide) update =
        Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1) →
      (∀ v ∈ honest.filter (· ∈ Models.Network.updateRead (by decide) update), ∃ validator,
        update.validators.data[v.toNat]? = some validator ∧
          isActiveValidator validator (getCurrentEpoch update + 2) = true) ∧
      (∀ churn, getCoreEntryChurnLimit config update = .ok churn → churn.toNat ≤ C) ∧
        2 * stake (effectiveBalanceNat update) (Models.Network.updateRead (by decide) update) +
            2 * ((x.coreEntryBalance (by decide)).toNat + C) +
            (2 * R + 3 * F + 3 * (N * M)) ≤
          3 * stake (effectiveBalanceNat update)
            (honest.filter (· ∈ Models.Network.updateRead (by decide) update))) :
    -- Then the honest members outside those committees hold two thirds of the core at `t`.
    ∀ (t : BeaconState preset .pq) (_ : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      (getCurrentEpoch x).toNat < (getCurrentEpoch t).toNat →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest t →
      ∀ (attestingSet : AttestingSet preset),
        getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet →
      ∀ committees : List (Array ValidatorIndex), (List.range
          (getCommitteeCountPerSlot t (getCurrentEpoch t)).toNat).mapM
        (fun position => getBeaconCommittee t t.slot position.toUInt64) = .ok committees →
      2 * stake (fun index => balanceAt t index.toNat) attestingSet.core.data.toList.toFinset ≤
        3 * stake (fun index => balanceAt t index.toNat)
          (honest.filter (· ∈ attestingSet.core.data) \
            (committees.flatMap Array.toList).toFinset) := by
  intro t run after within clean attestingSet read committees committeesOk
  by_cases next : (getCurrentEpoch t).toNat = (getCurrentEpoch x).toNat + 1
  · have epochT : getCurrentEpoch x + 1 = getCurrentEpoch t := UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_add, UInt64.toNat_one,
        Nat.mod_eq_of_lt (next ▸ (getCurrentEpoch t).toNat_lt)]
      omega)
    rw [epochT] at atNext
    exact quorum_next_epoch lookahead three run next read honest
      (rises x t ⟨.nil⟩ ⟨run⟩ within clean attestingSet read)
      (falls x t ⟨.nil⟩ ⟨run⟩ within clean attestingSet read)
      (bounded t ⟨run⟩) (count t ⟨run⟩ committees committeesOk) atNext
  · have two : (getCurrentEpoch t).toNat = (getCurrentEpoch x).toNat + 2 := by omega
    exact quorum_two_epochs lookahead three (Nat.le_refl _) run sized nodup two read honest
      (atUpdate t run clean)
      (fun s first reached => rises s t first reached within clean attestingSet read)
      (fun s first reached => falls s t first reached within clean attestingSet read)
      (bounded t ⟨run⟩) (count t ⟨run⟩ committees committeesOk)

/-- **The update margin from a margin at `x`.**

Take a run's update at `x`'s epoch that reads `x`'s core of `e + 1`.

The state after its slot is at `e + 1`, has the update input's balances, and holds that core.

So the core's rise `R` and the honest fall `F` from `x` to it move the margin from `x` to the input.

The slack grows by `2R + 3F`. -/
theorem updateMargin_of_x (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    -- The ring of attesting sets holds three epochs.
    (three : preset.ATTESTING_SET_EPOCHS = 3) {x : BeaconState preset .pq}
    -- A run starts at `x`.
    {last : ForkedBeaconState preset} {run : Run config .bls ⟨.pq, x⟩ last}
    -- The run updates the attesting sets at `update`.
    {mid update : BeaconState preset .pq} (input : Models.Network.Run.UpdateAt run mid update)
    -- That is in the epoch of `x`.
    (updateEpoch : getCurrentEpoch update = getCurrentEpoch x)
    -- The update reads the core that `x` holds for the next epoch.
    (readEq : Models.Network.updateRead (by decide) update =
      Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))
    -- These are the honest validators.
    (honest : Finset ValidatorIndex)
    -- No honest validator is slashed in the last state.
    (clean : HonestUnslashed honest last.state) {R F S : Nat}
    -- Between two states of a run from `x`, the core rises by at most `R`.
    --
    -- It asks only of a later state where no honest validator is slashed.
    (rises : ∀ (s t : BeaconState preset .pq), Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, s⟩) →
      Nonempty (Run config .bls ⟨.pq, s⟩ ⟨.pq, t⟩) →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest t →
      ∀ attestingSet : AttestingSet preset,
        getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet →
        stake (fun v => balanceAt t v.toNat) attestingSet.core.data.toList.toFinset ≤
          stake (fun v => balanceAt s v.toNat) attestingSet.core.data.toList.toFinset + R)
    -- Between the same states, the honest members of the core fall by at most `F`.
    (falls : ∀ (s t : BeaconState preset .pq), Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, s⟩) →
      Nonempty (Run config .bls ⟨.pq, s⟩ ⟨.pq, t⟩) →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest t →
      ∀ attestingSet : AttestingSet preset,
        getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet →
        stake (fun v => balanceAt s v.toNat) (honest.filter (· ∈ attestingSet.core.data)) ≤
          stake (fun v => balanceAt t v.toNat) (honest.filter (· ∈ attestingSet.core.data)) + F)
    -- This is the margin at `x`.
    (margin : 2 * stake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) + (2 * R + 3 * F) + S ≤
      3 * stake (fun v => balanceAt x v.toNat)
        (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)))) :
    -- The margin then holds at the update, less what the balances move.
    2 * stake (effectiveBalanceNat update) (Models.Network.updateRead (by decide) update) + S ≤
      3 * stake (effectiveBalanceNat update)
        (honest.filter (· ∈ Models.Network.updateRead (by decide) update)) := by
  classical
  obtain ⟨after, computed, pre, post, -, same, moved, -⟩ :=
    input.heldCore_after (pq := Nat.le_refl _)
  have toAfter : Run config .bls ⟨.pq, x⟩ ⟨.pq, after⟩ := pre.snoc (Step.slot computed)
  rw [updateEpoch] at moved
  -- `after` is at `e + 1`, and reads `x`'s core of `e + 1` as its own.
  have epochAfter : getCurrentEpoch x + 1 = getCurrentEpoch after := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, UInt64.toNat_one,
      Nat.mod_eq_of_lt (moved ▸ (getCurrentEpoch after).toNat_lt)]
    omega)
  have sameSet := Models.Network.Run.getAttestingSet_next (e := getCurrentEpoch after) lookahead
    three toAfter (Nat.le_refl _) (Nat.le_refl _) moved (Nat.le_succ_of_le (Nat.le_of_eq moved))
  cases readX : getAttestingSet x (by decide) (getCurrentEpoch after) with
  | error _ =>
    -- The core read is empty, so the margin holds at the input with nothing to weigh.
    have empty : Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1) = ∅ := by
      unfold Models.Network.heldCore
      rw [epochAfter, readX]
    rw [readEq, empty] at ⊢
    rw [empty] at margin
    simp only [Finset.notMem_empty, Finset.filter_false, stake_empty] at margin ⊢
    omega
  | ok attestingSet =>
    have readAfter : getAttestingSet after (by decide) (getCurrentEpoch after) = .ok attestingSet :=
      sameSet.trans readX
    have core : Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1) =
        attestingSet.core.data.toList.toFinset := by
      rw [epochAfter]
      exact Models.Network.heldCore_of_ok readX
    have filterEq : honest.filter (· ∈ attestingSet.core.data.toList.toFinset) =
        honest.filter (· ∈ attestingSet.core.data) := by
      ext v
      simp
    rw [readEq, core, filterEq]
    rw [core, filterEq] at margin
    have early : (getCurrentEpoch after).toNat ≤ (getCurrentEpoch x).toNat + 2 := by omega
    have rise := rises x after ⟨.nil⟩ ⟨toAfter⟩ early (clean.of_run post) attestingSet readAfter
    have fall := falls x after ⟨.nil⟩ ⟨toAfter⟩ early (clean.of_run post) attestingSet readAfter
    rw [← stake_balanceAt_of_validators (other := after) (congrArg (·.data) same),
      ← stake_balanceAt_of_validators (other := after) (congrArg (·.data) same)]
    omega

/-- **Activity at `e + 2` at `x` carries to a run's update at `x`'s epoch.**

`e + 2` is within `MAX_SEED_LOOKAHEAD` of `x`, so no step moves it.

The update input has the validators of a later state of the run. -/
theorem _root_.EthLib.Consensus.Models.Network.Run.UpdateAt.active_of_x
    {x : BeaconState preset .pq} {last : ForkedBeaconState preset}
    {run : Run config .bls ⟨.pq, x⟩ last} {mid update : BeaconState preset .pq}
    (input : Models.Network.Run.UpdateAt run mid update)
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (updateEpoch : getCurrentEpoch update = getCurrentEpoch x) {S : Finset ValidatorIndex}
    (active : ∀ v ∈ S, isActiveAt x (getCurrentEpoch x + 2) v.toNat = true) :
    ∀ v ∈ S, ∃ validator, update.validators.data[v.toNat]? = some validator ∧
      isActiveValidator validator (getCurrentEpoch update + 2) = true := by
  intro v member
  obtain ⟨after, computed, pre, -, -, same, -, -⟩ := input.heldCore_after (pq := Nat.le_refl _)
  have toAfter : Run config .bls ⟨.pq, x⟩ ⟨.pq, after⟩ := pre.snoc (Step.slot computed)
  have fixed : getCurrentEpoch x + 2 ≤ activityFixedEpoch x := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, UInt64.toNat_add,
      show (2 : UInt64).toNat = 2 from rfl]
    have := Nat.mod_le ((getCurrentEpoch x).toNat + 2) (2 ^ 64)
    have := Nat.mod_lt ((getCurrentEpoch x).toNat + 2) (show 0 < 2 ^ 64 by decide)
    omega
  have kept := activeKept_of_chainSteps_of_pq toAfter.chainSteps (show Fork.izar ≤ Fork.pq by
    decide)
    (getCurrentEpoch x + 2) fixed v.toNat
  rw [active v member] at kept
  obtain ⟨validator, found, isActive⟩ := isActiveAt_eq_true_iff.mp kept
  refine ⟨validator, ?_, ?_⟩
  · rw [← same]
    exact found
  · rw [updateEpoch]
    exact isActive

/-- **The honest core quorum of `plausible_liveness_pq`, from one margin at `x`.**

This is `quorum_of_margins` with both its margins read at `x`.

The margin covers twice `x`'s core of `e + 1` and twice the carry and churn bound `C`.

It adds `2R + 3F` to reach the update, and `2R + 3F + 3NM` to reach the last slots.

The honest members counted must be active at `e + 2` at `x`.

From PQ no step moves that activity, since `e + 2` is within `MAX_SEED_LOOKAHEAD` of `x`.

The honest members must be unslashed at the state that reads the core.

The bounds `R` and `F` then ask nothing of a run that slashes them.

A slashed core member stays in the core and in the premise's count. -/
theorem quorum_of_x (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    -- The ring of attesting sets holds three epochs.
    (three : preset.ATTESTING_SET_EPOCHS = 3) {x : BeaconState preset .pq}
    -- The attesting sets of `x` are within their sizes.
    (sized : AttestingSetsSized config x)
    -- They hold each validator once.
    (nodup : AttestingSetsNodup x)
    -- These are the honest validators.
    (honest : Finset ValidatorIndex) {R F M N C : Nat}
    -- Between two states of a run from `x`, the core rises by at most `R`.
    --
    -- It asks only of a later state where no honest validator is slashed.
    (rises : ∀ (s t : BeaconState preset .pq), Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, s⟩) →
      Nonempty (Run config .bls ⟨.pq, s⟩ ⟨.pq, t⟩) →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest t →
      ∀ attestingSet : AttestingSet preset,
        getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet →
        stake (fun v => balanceAt t v.toNat) attestingSet.core.data.toList.toFinset ≤
          stake (fun v => balanceAt s v.toNat) attestingSet.core.data.toList.toFinset + R)
    -- Between the same states, the honest members of the core fall by at most `F`.
    (falls : ∀ (s t : BeaconState preset .pq), Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, s⟩) →
      Nonempty (Run config .bls ⟨.pq, s⟩ ⟨.pq, t⟩) →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest t →
      ∀ attestingSet : AttestingSet preset,
        getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet →
        stake (fun v => balanceAt s v.toNat) (honest.filter (· ∈ attestingSet.core.data)) ≤
          stake (fun v => balanceAt t v.toNat) (honest.filter (· ∈ attestingSet.core.data)) + F)
    -- Each weight is at most `M`.
    (bounded : ∀ (t : BeaconState preset .pq), Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩) →
      ∀ v : ValidatorIndex, balanceAt t v.toNat ≤ M)
    -- The committees of a slot hold at most `N` validators.
    (count : ∀ (t : BeaconState preset .pq), Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩) →
      ∀ committees : List (Array ValidatorIndex),
      (List.range (getCommitteeCountPerSlot t (getCurrentEpoch t)).toNat).mapM
        (fun position => getBeaconCommittee t t.slot position.toUInt64) = .ok committees →
      (committees.flatMap Array.toList).toFinset.card ≤ N)
    -- An update of the run in the epoch of `x` admits at most `C` by churn.
    (churns : ∀ (t : BeaconState preset .pq) (run : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      ∀ mid update : BeaconState preset .pq, Models.Network.Run.UpdateAt run mid update →
      getCurrentEpoch update = getCurrentEpoch x →
      ∀ churn, getCoreEntryChurnLimit config update = .ok churn → churn.toNat ≤ C)
    -- An exit takes effect at least two epochs later.
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The honest members of that core are active two epochs after `x`.
    (active : ∀ v ∈ honest.filter
      (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)),
      isActiveAt x (getCurrentEpoch x + 2) v.toNat = true)
    -- This is the margin at `x`.
    (margin : 2 * stake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) +
        2 * ((x.coreEntryBalance (by decide)).toNat + C) + (2 * R + 3 * F) +
        (2 * R + 3 * F + 3 * (N * M)) ≤
      3 * stake (fun v => balanceAt x v.toNat)
        (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)))) :
    -- Then the honest members outside those committees hold two thirds of the core at `t`.
    ∀ (t : BeaconState preset .pq) (_ : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      (getCurrentEpoch x).toNat < (getCurrentEpoch t).toNat →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest t →
      ∀ (attestingSet : AttestingSet preset),
        getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet →
      ∀ committees : List (Array ValidatorIndex), (List.range
          (getCommitteeCountPerSlot t (getCurrentEpoch t)).toNat).mapM
        (fun position => getBeaconCommittee t t.slot position.toUInt64) = .ok committees →
      2 * stake (fun index => balanceAt t index.toNat) attestingSet.core.data.toList.toFinset ≤
        3 * stake (fun index => balanceAt t index.toNat)
          (honest.filter (· ∈ attestingSet.core.data) \
            (committees.flatMap Array.toList).toFinset) := by
  refine quorum_of_margins (C := C) lookahead three sized nodup honest rises falls bounded count
    (by omega) ?_
  intro t run clean mid update input updateEpoch readEq
  refine ⟨?_, churns t run mid update input updateEpoch, ?_⟩
  · rw [readEq]
    exact input.active_of_x seedLookahead updateEpoch active
  · have moved := updateMargin_of_x lookahead three input updateEpoch readEq honest clean
      (S := 2 * ((x.coreEntryBalance (by decide)).toNat + C) + (2 * R + 3 * F + 3 * (N * M)))
      rises falls (by omega)
    omega

/-- The slot committees at a state with sets within the sizes have at most a slot's share.

That share is `⌈(CORE_SIZE + ORBIT_SIZE) / SLOTS_PER_EPOCH⌉` members. -/
theorem committees_card_le_of_sized {state : BeaconState preset fork} (pq : .pq ≤ fork)
    (sized : AttestingSetsSized config state) {committees : List (Array ValidatorIndex)}
    (read : (List.range (getCommitteeCountPerSlot state (getCurrentEpoch state)).toNat).mapM
      (fun position => getBeaconCommittee state state.slot position.toUInt64) = .ok committees) :
    (committees.flatMap Array.toList).toFinset.card ≤
      (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
        (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat := by
  obtain empty | ⟨members, found, card⟩ := committees_card_le_slotCommitteeMembers read
  · rw [empty, Finset.card_empty]
    exact Nat.zero_le _
  refine card.trans ?_
  cases setOk : getAttestingSet state pq (computeEpochAtSlot preset state.slot) with
  | ok attestingSet =>
    obtain ⟨core, orbit⟩ := sized pq _ attestingSet setOk
    exact (size_slotCommitteeMembers_le_of_attestingSet pq setOk found).trans
      (Nat.div_le_div_right (by omega))
  | error _ =>
    -- No set is read, so there are no active indices to cut.
    have bound := size_slotCommitteeMembers_le_ceil found
    simp only [getActiveValidatorIndices, pq, ↓reduceDIte, setOk, List.length_nil,
      Nat.zero_add] at bound
    exact bound.trans (Nat.div_le_div_right (by omega))

/-- Every state that a run from `x` reaches keeps `x`'s sizes.

So its slot committees are bounded as in `committees_card_le_of_sized`.

This discharges the premise `count` of `quorum_of_x`. -/
theorem count_of_run {x : BeaconState preset .pq} (sized : AttestingSetsSized config x) :
    ∀ (t : BeaconState preset .pq), Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩) →
    ∀ committees : List (Array ValidatorIndex),
      (List.range (getCommitteeCountPerSlot t (getCurrentEpoch t)).toNat).mapM
        (fun position => getBeaconCommittee t t.slot position.toUInt64) = .ok committees →
      (committees.flatMap Array.toList).toFinset.card ≤
        (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
          (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat :=
  fun _ ⟨run⟩ _ read => committees_card_le_of_sized (Nat.le_refl _)
    (run.attestingSetsSized sized) read

/-- An update of a run from `x` at `x`'s epoch is an update input of the window from `x`. -/
theorem _root_.EthLib.Consensus.Models.Network.Run.UpdateAt.within {checks : SignatureChecks}
    {x : BeaconState preset fork} {last : ForkedBeaconState preset}
    {run : Run config checks ⟨fork, x⟩ last} {mid update : BeaconState preset fork}
    (pq : .pq ≤ fork) (input : Models.Network.Run.UpdateAt run mid update)
    (updateEpoch : getCurrentEpoch update = getCurrentEpoch x) :
    Models.Network.UpdateInputWithin config checks x update := by
  obtain ⟨slotRun, next, computed, contains, -, epochOk, head, updated⟩ := input
  obtain ⟨pre, -, -⟩ := Run.contains_split run (Step.slot computed) contains
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨_, cachedEq⟩ := processSlot_ok slotRun.cachedOk
  have cachedSlot : slotRun.cached.slot = mid.slot := by rw [cachedEq]
  have updateSlot : update.slot = mid.slot :=
    (stepKeeps_epochTrace altair head).2.1.trans cachedSlot
  have midEpoch : getCurrentEpoch mid = getCurrentEpoch x := by
    rw [← updateEpoch]
    simp only [getCurrentEpoch, updateSlot]
  refine ⟨mid, slotRun, next, ⟨pre⟩, by rw [midEpoch]; omega, epochOk, head, updated⟩

/-- **The honest core quorum of `plausible_liveness_pq`, from one margin at a state from genesis.**

This is `quorum_of_x` at a PQ state `x` that a run from genesis reaches.

Each weight is at most `MAX_EFFECTIVE_BALANCE_IZAR` there.

This is the simple form: it charges the last slot's committees at that maximum.

On mainnet, take a core whose members all hold 2,048 ETH, with no rise, fall or entry carry.

The margin then holds with about 19% of the core's stake outside the honest set.

For a real core use `quorum_of_genesis_top`, which charges the stake that the core holds.

A slot's committees hold at most `⌈(CORE_SIZE + ORBIT_SIZE) / SLOTS_PER_EPOCH⌉` members.

The core entry churn is at most `coreEntryChurnCap`.

The core's rise `R` and the honest fall `F` stay open premises.

They are read between states reached from `x`, up to `e + 2`. -/
theorem quorum_of_genesis (caps : CapOrder preset)
    -- Balances at `x` are within Izar's maximum only if that is at least Electra's.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (three : preset.ATTESTING_SET_EPOCHS = 3) (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config .bls g)
    {x : BeaconState preset .pq} (shared : Run config .bls g ⟨.pq, x⟩)
    (honest : Finset ValidatorIndex) {R F : Nat}
    (rises : ∀ (s t : BeaconState preset .pq), Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, s⟩) →
      Nonempty (Run config .bls ⟨.pq, s⟩ ⟨.pq, t⟩) →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest t →
      ∀ attestingSet : AttestingSet preset,
        getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet →
        stake (fun v => balanceAt t v.toNat) attestingSet.core.data.toList.toFinset ≤
          stake (fun v => balanceAt s v.toNat) attestingSet.core.data.toList.toFinset + R)
    (falls : ∀ (s t : BeaconState preset .pq), Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, s⟩) →
      Nonempty (Run config .bls ⟨.pq, s⟩ ⟨.pq, t⟩) →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest t →
      ∀ attestingSet : AttestingSet preset,
        getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet →
        stake (fun v => balanceAt s v.toNat) (honest.filter (· ∈ attestingSet.core.data)) ≤
          stake (fun v => balanceAt t v.toNat) (honest.filter (· ∈ attestingSet.core.data)) + F)
    (active : ∀ v ∈ honest.filter
      (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)),
      isActiveAt x (getCurrentEpoch x + 2) v.toNat = true)
    (margin : 2 * stake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) +
        2 * ((x.coreEntryBalance (by decide)).toNat +
          Models.Network.coreEntryChurnCap config preset) + (2 * R + 3 * F) +
        (2 * R + 3 * F + 3 * ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
          (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat *
            preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat)) ≤
      3 * stake (fun v => balanceAt x v.toNat)
        (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)))) :
    ∀ (t : BeaconState preset .pq) (_ : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      (getCurrentEpoch x).toNat < (getCurrentEpoch t).toNat →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest t →
      ∀ (attestingSet : AttestingSet preset),
        getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet →
      ∀ committees : List (Array ValidatorIndex), (List.range
          (getCommitteeCountPerSlot t (getCurrentEpoch t)).toNat).mapM
        (fun position => getBeaconCommittee t t.slot position.toUInt64) = .ok committees →
      2 * stake (fun index => balanceAt t index.toNat) attestingSet.core.data.toList.toFinset ≤
        3 * stake (fun index => balanceAt t index.toNat)
          (honest.filter (· ∈ attestingSet.core.data) \
            (committees.flatMap Array.toList).toFinset) := by
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  have sized : AttestingSetsSized config x := shared.attestingSetsSized_of_lt early
  exact quorum_of_x lookahead three sized (shared.attestingSetsNodup_of_lt early) honest rises
    falls
    (fun t ⟨run⟩ v => Models.Network.balanceAt_le_pq caps (Nat.le_refl _)
      ((shared.append run).effectiveBalance_le_capBoundAt genesis caps (fun _ => raised)) v.toNat)
    (count_of_run sized)
    (fun t run mid update input updateEpoch limit computed =>
      Models.Network.runCoreChurnWithin_of_run caps (Nat.le_refl _) genesis (fun _ => raised)
        shared update (input.within (Nat.le_refl _) updateEpoch) limit computed)
    seedLookahead active margin

end EthLib.Consensus
