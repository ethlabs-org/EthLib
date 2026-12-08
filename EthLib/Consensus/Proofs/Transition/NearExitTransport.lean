module

public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.PqDeposits
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Transition.Block
import Batteries.Data.UInt

/-!
# Proofs: controls for the near-exit transport A2

From PQ, the active-index test drops a validator once its handover epoch arrives.

The registry stage writes an eligibility epoch that this test reads as a handover epoch.

The controls below show two effects of that write, on arbitrary states, not on reached runs.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- From PQ, a visit of the registry pass keeps the slot and every other position. -/
private theorem updateRegistryEntryElectra_other (pq : .pq ≤ fork)
    {state after : BeaconState preset fork} {visited position : Nat}
    (step : updateRegistryEntryElectra config 0 state visited = .ok after)
    (other : position ≠ visited) :
    after.slot = state.slot ∧
      after.validators.data[position]? = state.validators.data[position]? := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨_, _, step⟩ := step
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at step
    obtain ⟨_, _, set⟩ := step
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, Ne.symm other]
  split at step
  · obtain ⟨index, converted, exited⟩ := bind_ok_iff.mp step
    have indexNat : index.toNat = visited :=
      (ofNatChecked_ok_iff.mp (by simpa [liftAccessor_ok, liftArith, mapError_ok_iff]
        using converted)).2
    obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ :=
      initiateValidatorExit_ok (liftAccessor_ok.mp exited)
    · exact ⟨rfl, rfl⟩
    obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
    rw [setValidator_eq_setValidatorAt] at set
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, indexNat,
      Ne.symm other]
  split at step
  · rename_i eligible
    exact False.elim ((Nat.not_lt_of_ge pq)
      (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp eligible).1))
  · cases step
    exact ⟨rfl, rfl⟩

/-- A booking keeps the slot. -/
private theorem moveToActiveValidator_slot {perEpoch amount forkEpoch : Gwei}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {epoch : Epoch}
    (moved : PqDeposits.moveToActiveValidator perEpoch state electra index amount forkEpoch =
      .ok (after, epoch)) : after.slot = state.slot := by
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at moved
  obtain ⟨_, _, ⟨_, _⟩, _, _, _, _, set, rfl, rfl⟩ := moved
  obtain ⟨_, rfl⟩ := setValidator_ok set
  rfl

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
  obtain ⟨updated, churn, pass, -, refill⟩ := processRegistryUpdates_ok_of_pq pq computed
  have inside : position < state.validators.data.size := (Array.getElem?_eq_some_iff.mp read).1
  obtain ⟨pre, post, split⟩ := List.append_of_mem (List.mem_range.mpr inside)
  have distinct := List.nodup_range (n := state.validators.data.size)
  rw [split, List.nodup_append] at distinct
  have notPost : position ∉ post := (List.nodup_cons.mp distinct.2.1).1
  have notPre : position ∉ pre := fun member => distinct.2.2 position member position
    List.mem_cons_self rfl
  rw [split, List.foldlM_append, bind_ok_iff] at pass
  obtain ⟨before, preOk, rest⟩ := pass
  rw [List.foldlM_cons, bind_ok_iff] at rest
  obtain ⟨mid, written, postOk⟩ := rest
  -- Before the visit of the position, the validator there is unchanged.
  have unchanged : before.slot = state.slot ∧ before.validators.data[position]? = some v := by
    refine foldlM_ok_invariant_of_visits
      (fun t => t.slot = state.slot ∧ t.validators.data[position]? = some v) ?_ ⟨rfl, read⟩ preOk
    intro t x t' visit held step
    obtain ⟨_, _, order, _⟩ := visit
    have member : x ∈ pre := by simp [order]
    have other := updateRegistryEntryElectra_other pq step
      fun (same : position = x) => notPre (same ▸ member)
    exact ⟨other.1.trans held.1, other.2.trans held.2⟩
  -- The visit writes the eligibility epoch.
  have queued : Queued state position v mid := by
    have epochEq : getCurrentEpoch before = getCurrentEpoch state := by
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
  have afterPass : Queued state position v updated := by
    refine foldlM_ok_invariant_of_visits (Queued state position v) ?_ queued postOk
    intro t x t' visit held step
    obtain ⟨_, _, order, _⟩ := visit
    have member : x ∈ post := by simp [order]
    have other := updateRegistryEntryElectra_other pq step
      fun (same : position = x) => notPost (same ▸ member)
    exact ⟨other.1.trans held.1, by rw [other.2]; exact held.2⟩
  -- The refill moves only candidates, and the validator is not one.
  unfold PqDeposits.refill at refill
  split at refill
  · cases refill
    exact afterPass
  apply foldlM_ok_invariant_of_visits (Queued state position v) _ afterPass refill
  intro t entry t' visit held step
  obtain ⟨w, i⟩ := entry
  obtain ⟨atI, candidate⟩ := PqDeposits.refill_candidate_at_visit config visit
  simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨index, converted, ⟨_, _⟩, moved, rfl⟩ := step
  have indexNat : index.toNat = i := (ofNatChecked_ok_iff.mp converted).2
  obtain ⟨slot, w', atPosition, activation, exit, eligibility⟩ := held
  have other : position ≠ index.toNat := by
    intro same
    rw [← indexNat, ← same, atPosition] at atI
    cases atI
    have epochEq : getCurrentEpoch t = getCurrentEpoch state := by
      simp only [getCurrentEpoch, slot]
    unfold PqDeposits.refillCandidate at candidate
    split at candidate
    · -- A replaced candidate has its handover before the current epoch, not after it.
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, epochEq]
        at candidate
      omega
    · rename_i notReplaced
      simp only [PqDeposits.replaced, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at notReplaced
      rcases notCandidate with activated | exited
      · rw [UInt64.le_iff_toNat_le, ← activation] at activated
        omega
      · simp [isRefillCandidate, exit, exited] at candidate
  refine ⟨(moveToActiveValidator_slot moved).trans slot, w', ?_, activation, exit, eligibility⟩
  rw [(PqDeposits.moveToActiveValidator_other other moved).1]
  exact atPosition

/-- Control for A2 on an arbitrary PQ state: an active validator leaves without exit or handover.

The validator is activated but has no eligibility epoch, so the stage queues it.

It then leaves the active set at the next epoch, which is at most the fixed epoch.

Its old eligibility epoch is before no epoch, so the refill exception of A2 does not apply. -/
theorem processRegistryUpdates_leaves_without_handover (pq : .pq ≤ fork)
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
      isActiveAtFork after epoch position = false ∧
      ¬ (PqDeposits.replaced v = true ∧ v.activationEligibilityEpoch < getCurrentEpoch after) := by
  obtain ⟨slot, w, atPosition, activation, exit, eligibility⟩ :=
    processRegistryUpdates_queues pq computed read unqueued funded (.inl activated)
  have currentBound := (getCurrentEpoch state).toNat_lt
  have exitBound := v.exitEpoch.toNat_lt
  have actLe := UInt64.le_iff_toNat_le.mp activated
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have epochEq : getCurrentEpoch after = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  refine ⟨getCurrentEpoch state + 1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, UInt64.toNat_add, UInt64.toNat_one,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [epochEq]
    exact getCurrentEpoch_le_activityFixedEpoch state
  · -- Before the stage the validator is active, since it has no handover epoch.
    simp only [isActiveAtFork, read, Option.map_some, Option.getD_some, isActiveValidatorAtFork,
      pq, ↓reduceIte, isActiveValidator, unqueued, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨.inr ?_, ?_, ?_⟩ <;>
      simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, farNat, UInt64.toNat_add,
        UInt64.toNat_one, Nat.mod_eq_of_lt (show (getCurrentEpoch state).toNat + 1 < 2 ^ 64 by
          omega)] <;> omega
  · -- After it the eligibility epoch is the next epoch, after the activation epoch.
    simp only [isActiveAtFork, atPosition, Option.map_some, Option.getD_some,
      isActiveValidatorAtFork, pq, ↓reduceIte, Bool.and_eq_false_iff, Bool.not_eq_false',
      Bool.and_eq_true, decide_eq_true_eq]
    left
    simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, activation, eligibility,
      UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (show
        (getCurrentEpoch state).toNat + 1 < 2 ^ 64 by omega)]
    omega
  · rintro ⟨-, handover⟩
    rw [unqueued, UInt64.lt_iff_toNat_lt, farNat] at handover
    have := (getCurrentEpoch after).toNat_lt
    omega

/-- Control for the composition clause of A2: the stage writes an eligibility epoch up to fixed.

The validator has an exit epoch but no activation or eligibility epoch.

A PQ deposit that loses its replacement bid is such a validator.

The written epoch is the next epoch, and it is no handover, since the validator is not activated.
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
      w.activationEligibilityEpoch ≤ activityFixedEpoch state ∧ PqDeposits.replaced w = false := by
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
  · simp only [PqDeposits.replaced, activation, unassigned, decide_eq_false_iff_not,
      UInt64.lt_iff_toNat_lt, farNat]
    omega

end EthLib.Consensus
