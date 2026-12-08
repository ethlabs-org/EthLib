module

public import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.PqSeatWrites
-- The registry proof reads `updateRegistryEntryElectra_other` and
-- `seatWritten_processSeatUpdates`, private theorems of this module.
import all EthLib.Consensus.Proofs.Transition.EligibilityAssigned
import Batteries.Data.UInt

/-!
# Proofs: controls for the near-exit transport A2

From PQ, the registry stage writes an eligibility epoch for a funded validator with none.

The active test is the same at every fork, so that write does not change activity.

The controls below show this on arbitrary states, not on reached runs.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- The exits of unseated entrants keep the slot, and every validator with an exit epoch or an
activation epoch. -/
private theorem exitUnseatedEntrants_keeps {s t : BeaconState preset fork}
    (computed : exitUnseatedEntrants config s = .ok t) {position : Nat} {v : Validator}
    (read : s.validators.data[position]? = some v)
    (kept : v.activationEpoch ≠ FAR_FUTURE_EPOCH ∨ v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    t.slot = s.slot ∧ t.validators.data[position]? = some v := by
  unfold exitUnseatedEntrants at computed
  refine foldlM_ok_invariant
    (fun u => u.slot = s.slot ∧ u.validators.data[position]? = some v)
    (fun u p next held step => ?_) ⟨rfl, read⟩ computed
  obtain ⟨w, found, step⟩ := bind_ok_iff.mp step
  have at_ := getValidatorAt_eq_ok_iff.mp found
  split at step
  · rename_i chosen
    simp only [Bool.and_eq_true, beq_iff_eq, isEligibleForActivation, decide_eq_true_eq]
      at chosen
    obtain ⟨_, _, set⟩ := bind_ok_iff.mp step
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    by_cases same : p = position
    · subst same
      rw [held.2] at at_
      cases at_
      rcases kept with activated | exited
      · exact absurd chosen.2.2 activated
      · exact absurd chosen.1 exited
    · refine ⟨held.1, ?_⟩
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set, same, ↓reduceIte]
      exact held.2
  · simp only [pure, Except.pure, Except.ok.injEq] at step
    subst step
    exact held

/-- The position holds `v` with the next epoch as its eligibility epoch. -/
private def Queued (state : BeaconState preset fork) (position : Nat) (v : Validator)
    (t : BeaconState preset fork) : Prop :=
  t.slot = state.slot ∧ ∃ w, t.validators.data[position]? = some w ∧
    w.activationEpoch = v.activationEpoch ∧ w.exitEpoch = v.exitEpoch ∧
    w.activationEligibilityEpoch.toNat = (getCurrentEpoch state).toNat + 1

/-- From PQ, the registry stage queues a funded validator with no eligibility epoch.

Its eligibility epoch becomes the next epoch, whether or not it is active.

The refill skips it, since it is activated by the current epoch or has an exit epoch. -/
theorem processRegistryUpdates_queues (pq : .pq ≤ fork)
    {state after : BeaconState preset fork} {position : Nat} {v : Validator}
    (computed : processRegistryUpdates config state = .ok after)
    (read : state.validators.data[position]? = some v)
    (unqueued : v.activationEligibilityEpoch = FAR_FUTURE_EPOCH)
    (funded : preset.MIN_ACTIVATION_BALANCE ≤ v.effectiveBalance)
    (notCandidate : v.activationEpoch ≤ getCurrentEpoch state ∨ v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    after.slot = state.slot ∧ ∃ w, after.validators.data[position]? = some w ∧
      w.activationEpoch = v.activationEpoch ∧ w.exitEpoch = v.exitEpoch ∧
      w.activationEligibilityEpoch.toNat = (getCurrentEpoch state).toNat + 1 := by
  obtain ⟨pruned, updated, seated, prunedOk, pass, seatedOk, exited⟩ :=
    processRegistryUpdates_ok_of_pq pq computed
  -- The prune writes only the attester records.
  have pruneSame : pruned.validators = state.validators ∧ pruned.slot = state.slot := by
    unfold pruneAttesterRecords at prunedOk
    obtain ⟨_, _, done⟩ := bind_ok_iff.mp prunedOk
    simp only [pure, Except.pure, Except.ok.injEq] at done
    subst done
    exact ⟨rfl, rfl⟩
  have prunedEpoch : getCurrentEpoch pruned = getCurrentEpoch state := by
    simp only [getCurrentEpoch, pruneSame.2]
  replace read : pruned.validators.data[position]? = some v := by
    rw [pruneSame.1]
    exact read
  have inside : position < pruned.validators.data.size :=
    (Array.getElem?_eq_some_iff.mp read).1
  obtain ⟨pre, post, split⟩ := List.append_of_mem (List.mem_range.mpr inside)
  have distinct := List.nodup_range (n := pruned.validators.data.size)
  rw [split, List.nodup_append] at distinct
  have notPost : position ∉ post := (List.nodup_cons.mp distinct.2.1).1
  have notPre : position ∉ pre := fun member => distinct.2.2 position member position
    List.mem_cons_self rfl
  rw [split, List.foldlM_append, bind_ok_iff] at pass
  obtain ⟨before, preOk, rest⟩ := pass
  rw [List.foldlM_cons, bind_ok_iff] at rest
  obtain ⟨mid, written, postOk⟩ := rest
  -- Before the visit of the position, the validator there is unchanged.
  have unchanged : before.slot = pruned.slot ∧ before.validators.data[position]? = some v := by
    refine foldlM_ok_invariant_of_visits
      (fun t => t.slot = pruned.slot ∧ t.validators.data[position]? = some v) ?_ ⟨rfl, read⟩
      preOk
    intro t x t' visit held step
    obtain ⟨_, _, order, _⟩ := visit
    have member : x ∈ pre := by simp [order]
    have other := updateRegistryEntryElectra_other pq step
      fun (same : position = x) => notPre (same ▸ member)
    exact ⟨other.1.trans held.1, other.2.trans held.2⟩
  -- The visit writes the eligibility epoch.
  have queued : Queued pruned position v mid := by
    have epochEq : getCurrentEpoch before = getCurrentEpoch pruned := by
      simp only [getCurrentEpoch, unchanged.1]
    have found : getValidatorAt before position = .ok v :=
      getValidatorAt_eq_ok_iff.mpr unchanged.2
    have queue : isEligibleForActivationQueue preset fork v = true := by
      have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
      simp [isEligibleForActivationQueue, unqueued, electra, funded]
    simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok, found, Except.ok.injEq,
      exists_eq_left', queue, ↓reduceIte, liftArith, mapError_ok_iff] at written
    obtain ⟨next, added, set⟩ := written
    obtain ⟨within, rfl⟩ := setValidatorAt_ok set
    refine ⟨unchanged.1, { v with activationEligibilityEpoch := next }, by
      simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set], rfl, rfl, ?_⟩
    rw [← epochEq]
    exact (addChecked_ok_iff.mp added).2
  -- The later visits write other positions.
  obtain ⟨updatedSlot, w, atUpdated, activation, exit, eligibility⟩ :
      Queued pruned position v updated := by
    refine foldlM_ok_invariant_of_visits (Queued pruned position v) ?_ queued postOk
    intro t x t' visit held step
    obtain ⟨_, _, order, _⟩ := visit
    have member : x ∈ post := by simp [order]
    have other := updateRegistryEntryElectra_other pq step
      fun (same : position = x) => notPost (same ▸ member)
    exact ⟨other.1.trans held.1, by rw [other.2]; exact held.2⟩
  -- The validator is no seat candidate: it is activated, or it has an exit epoch.
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have settled : w.activationEpoch ≠ FAR_FUTURE_EPOCH ∨ w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
    rcases notCandidate with activated | exited
    · left
      intro far
      have := w.activationEligibilityEpoch.toNat_lt
      rw [← activation, far, UInt64.le_iff_toNat_le, farNat] at activated
      rw [← prunedEpoch] at activated
      omega
    · exact .inr (exit ▸ exited)
  obtain ⟨seatedSlot, each⟩ := seatWritten_processSeatUpdates seatedOk
  obtain ⟨x, atSeated, xw, change⟩ := each position w atUpdated
  have same : x.activationEpoch = w.activationEpoch := by
    rcases change with same | ⟨far, ⟨index, named, candidate⟩, _⟩
    · exact same
    · unfold isSeatCandidate at candidate
      rw [named, atUpdated] at candidate
      simp only [Bool.and_eq_true, beq_iff_eq] at candidate
      rcases settled with activated | exited
      · exact absurd far activated
      · exact absurd candidate.1.1 exited
  have xEq : x = w := by
    rw [← xw, ← same]
  subst xEq
  -- The exits of unseated entrants pass it by.
  obtain ⟨exitSlot, atAfter⟩ := exitUnseatedEntrants_keeps exited atSeated settled
  refine ⟨exitSlot.trans (seatedSlot.trans (updatedSlot.trans pruneSame.2)), x, atAfter,
    activation, exit, ?_⟩
  rw [eligibility, prunedEpoch]

/-- Control for A2 on an arbitrary PQ state: a queued active validator stays active.

The validator is activated but has no eligibility epoch, so the stage queues it.

The active test reads no eligibility epoch, so the validator is still active at the next epoch,
which is at most the fixed epoch. -/
theorem processRegistryUpdates_queued_stays_active (pq : .pq ≤ fork)
    {state after : BeaconState preset fork} {position : Nat} {v : Validator}
    (computed : processRegistryUpdates config state = .ok after)
    (read : state.validators.data[position]? = some v)
    (activated : v.activationEpoch ≤ getCurrentEpoch state)
    (unqueued : v.activationEligibilityEpoch = FAR_FUTURE_EPOCH)
    (funded : preset.MIN_ACTIVATION_BALANCE ≤ v.effectiveBalance)
    (live : (getCurrentEpoch state).toNat + 1 < v.exitEpoch.toNat)
    (lookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) :
    ∃ epoch : Epoch, epoch ≤ activityFixedEpoch state ∧
      getCurrentEpoch after ≤ activityFixedEpoch state ∧
      isActiveAtFork state epoch position = true ∧
      isActiveAtFork after epoch position = true := by
  obtain ⟨slot, w, atPosition, activation, exit, -⟩ :=
    processRegistryUpdates_queues pq computed read unqueued funded (.inl activated)
  have exitBound := v.exitEpoch.toNat_lt
  have actLe := UInt64.le_iff_toNat_le.mp activated
  have epochEq : getCurrentEpoch after = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  have next : (getCurrentEpoch state + 1).toNat = (getCurrentEpoch state).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  refine ⟨getCurrentEpoch state + 1, ?_, ?_, ?_, ?_⟩
  · rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, next]
    omega
  · rw [epochEq]
    exact getCurrentEpoch_le_activityFixedEpoch state
  · -- Before the stage the validator is active, from its activation to its exit.
    simp only [isActiveAtFork, read, Option.map_some, Option.getD_some, isActiveValidatorAtFork,
      isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, next]
    omega
  · -- After it, the activation and exit epochs are the same.
    simp only [isActiveAtFork, atPosition, Option.map_some, Option.getD_some,
      isActiveValidatorAtFork, isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
      UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, next, activation, exit]
    omega

/-- Control for the composition clause of A2: the stage writes an eligibility epoch up to fixed.

The validator has an exit epoch but no activation or eligibility epoch.

The written epoch is the next epoch, and the validator stays unactivated.
-/
theorem processRegistryUpdates_writes_eligibility_le_fixed (pq : .pq ≤ fork)
    {state after : BeaconState preset fork} {position : Nat} {v : Validator}
    (computed : processRegistryUpdates config state = .ok after)
    (read : state.validators.data[position]? = some v)
    (unassigned : v.activationEpoch = FAR_FUTURE_EPOCH)
    (unqueued : v.activationEligibilityEpoch = FAR_FUTURE_EPOCH)
    (exited : v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (funded : preset.MIN_ACTIVATION_BALANCE ≤ v.effectiveBalance)
    (current : (getCurrentEpoch state).toNat + 1 < FAR_FUTURE_EPOCH.toNat)
    (lookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) :
    ∃ w, after.validators.data[position]? = some w ∧
      w.activationEligibilityEpoch ≠ v.activationEligibilityEpoch ∧
      w.activationEligibilityEpoch ≤ activityFixedEpoch state ∧
      w.activationEpoch = FAR_FUTURE_EPOCH := by
  obtain ⟨-, w, atPosition, activation, -, eligibility⟩ :=
    processRegistryUpdates_queues pq computed read unqueued funded (.inr exited)
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have bound := w.activationEligibilityEpoch.toNat_lt
  refine ⟨w, atPosition, ?_, ?_, ?_⟩
  · intro same
    have := congrArg UInt64.toNat same
    rw [unqueued, farNat] at this
    rw [farNat] at current
    omega
  · rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, eligibility]
    omega
  · rw [activation, unassigned]

end EthLib.Consensus
