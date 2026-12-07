module

public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Transition.EpochPending
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.PqDeposits

/-!
# Proofs: a PQ pending deposit keeps the active indices of the current epoch

From PQ, one pending deposit keeps the slot and, at every position, activity at the current epoch.

A position past the end of the registry counts as not active.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- The slot stays, and so does membership in the active indices at an epoch, at every position. -/
private def SameActive (epoch : Epoch) (s t : BeaconState preset fork) : Prop :=
  t.slot = s.slot ∧ ForkActiveAt epoch s t

private theorem SameActive.refl (epoch : Epoch) (s : BeaconState preset fork) :
    SameActive epoch s s :=
  ⟨rfl, fun _ => rfl⟩

private theorem SameActive.trans {epoch : Epoch} {s m t : BeaconState preset fork}
    (one : SameActive epoch s m) (two : SameActive epoch m t) : SameActive epoch s t :=
  ⟨two.1.trans one.1, fun p => (two.2 p).trans (one.2 p)⟩

/-- States with the same slot and registry are the same for activity. -/
private theorem SameActive.of_validators {epoch : Epoch} {s t : BeaconState preset fork}
    (slot : t.slot = s.slot) (same : t.validators.data = s.validators.data) :
    SameActive epoch s t :=
  ⟨slot, fun p => by simp only [isActiveAtFork, same]⟩

/-- A validator with no activation epoch is not active, at any epoch. -/
private theorem active_false_of_far {v : Validator} {epoch : Epoch}
    (far : v.activationEpoch = FAR_FUTURE_EPOCH) :
    isActiveValidatorAtFork fork v epoch = false := by
  have inactive : isActiveValidator v epoch = false := by
    have bound : v.exitEpoch.toNat < 2 ^ 64 := v.exitEpoch.toNat_lt
    simp only [isActiveValidator, far, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases le : FAR_FUTURE_EPOCH ≤ epoch
    · right
      intro lt
      have h1 := UInt64.le_iff_toNat_le.mp le
      have h2 := UInt64.lt_iff_toNat_lt.mp lt
      change 18446744073709551615 ≤ _ at h1
      omega
    · exact .inl le
  unfold isActiveValidatorAtFork
  split <;> simp [inactive]

/-- A validator activated after an epoch is not active at it. -/
private theorem active_false_of_lt {v : Validator} {epoch : Epoch}
    (later : epoch < v.activationEpoch) : isActiveValidatorAtFork fork v epoch = false := by
  have inactive : isActiveValidator v epoch = false := by
    simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact .inl (UInt64.not_le.mpr later)
  unfold isActiveValidatorAtFork
  split <;> simp [inactive]

/-- A refill candidate is not active at the current epoch, from PQ. -/
private theorem active_false_of_candidate (pq : .pq ≤ fork) {forkEpoch : Epoch}
    {s : BeaconState preset fork} {v : Validator}
    (candidate : PqDeposits.refillCandidate forkEpoch s v = true) :
    isActiveValidatorAtFork fork v (getCurrentEpoch s) = false := by
  unfold PqDeposits.refillCandidate at candidate
  split at candidate
  · rename_i old
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at candidate
    simp only [PqDeposits.replaced, decide_eq_true_eq] at old
    simp [isActiveValidatorAtFork, pq, old, UInt64.le_of_lt candidate.2]
  · simp only [isRefillCandidate, isEligibleForActivation, bne_iff_ne, ne_eq] at candidate
    split at candidate
    · cases candidate
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at candidate
      exact active_false_of_far candidate.1.2

/-- A replaceable validator is active at the epoch it is replaceable at, from PQ. -/
private theorem active_of_replaceable (pq : .pq ≤ fork) {v : Validator} {epoch : Epoch}
    (eligible : PqDeposits.replaceable epoch v = true) :
    isActiveValidatorAtFork fork v epoch = true := by
  simp only [PqDeposits.replaceable, PqDeposits.active, Bool.and_eq_true] at eligible
  simpa [isActiveValidatorAtFork, pq, PqDeposits.replaced] using eligible.1.1

/-- The activation epoch that a booking assigns is after the current epoch. -/
private theorem moveToActiveValidator_after {perEpoch amount forkEpoch : Gwei}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {epoch : Epoch}
    (moved : PqDeposits.moveToActiveValidator perEpoch s electra index amount forkEpoch =
      .ok (t, epoch)) :
    getCurrentEpoch s < epoch := by
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, liftArith, mapError_ok_iff, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at moved
  obtain ⟨first, firstOk, ⟨atEpoch, left⟩, queued, _, _, _, _, rfl, rfl⟩ := moved
  have firstValue := (computeActivationExitEpoch_ok_iff.mp firstOk).2
  have later := (churnQueue_spend queued).1
  change getCurrentEpoch s < atEpoch
  rw [UInt64.lt_iff_toNat_lt]
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_max] at later
  omega

/-- Scheduling an entrant changes only its position, where it is activated after the epoch. -/
private theorem schedule_only {perEpoch amount forkEpoch : Gwei} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {path : PqDeposits.Admission}
    {epoch : Epoch}
    (booked : PqDeposits.schedule perEpoch s electra index amount path forkEpoch = .ok (t, epoch)) :
    t.slot = s.slot ∧ getCurrentEpoch s < epoch ∧
      (∀ p, p ≠ index.toNat → t.validators.data[p]? = s.validators.data[p]?) ∧
      ∀ w, t.validators.data[index.toNat]? = some w → w.activationEpoch = epoch := by
  unfold PqDeposits.schedule at booked
  obtain ⟨⟨mid, a⟩, moved, rest⟩ := bind_ok_iff.mp booked
  have after := moveToActiveValidator_after moved
  obtain ⟨_, entered, _, enteredOk, assigned, _⟩ := PqDeposits.moveToActiveValidator_entry moved
  have midSlot : mid.slot = s.slot := by
    simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, liftArith, mapError_ok_iff, pure,
      Except.pure, Except.ok.injEq, Prod.mk.injEq] at moved
    obtain ⟨_, _, ⟨_, _⟩, _, _, _, _, set, rfl, _⟩ := moved
    obtain ⟨_, rfl⟩ := setValidator_ok set
    rfl
  have midOther (p : Nat) (other : p ≠ index.toNat) :
      mid.validators.data[p]? = s.validators.data[p]? :=
    (PqDeposits.moveToActiveValidator_other other moved).1
  cases path with
  | fromReserve =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨rfl, rfl⟩ := rest
    refine ⟨midSlot, after, midOther, fun w read => ?_⟩
    rw [getValidator_eq_ok_iff.mp enteredOk] at read
    cases read
    exact assigned
  | newValidator =>
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨v, found, _, _, final, set, rfl, rfl⟩ := rest
    have v_eq : v = entered := Except.ok.inj (found.symm.trans enteredOk)
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    refine ⟨midSlot, after, fun p other => ?_, fun w read => ?_⟩
    · simp [BeaconState.putValidator, Ne.symm other, midOther p other]
    · simp [BeaconState.putValidator] at read
      subst read
      simpa [v_eq] using assigned

/-- From PQ, a replacement keeps activity at the current epoch when the entrant is not active. -/
private theorem replaceSmallest_same (pq : .pq ≤ fork) {perEpoch amount forkEpoch : Gwei}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {path : PqDeposits.Admission} {won : Bool} {v : Validator}
    (found : getValidator s index = .ok v)
    (inactive : isActiveValidatorAtFork fork v (getCurrentEpoch s) = false)
    (replaced : PqDeposits.replaceSmallest perEpoch s electra index amount path forkEpoch =
      .ok (t, won)) :
    SameActive (getCurrentEpoch s) s t := by
  cases won
  · -- Without a win the state stays.
    unfold PqDeposits.replaceSmallest at replaced
    split at replaced
    · cases replaced; exact .refl _ _
    split at replaced
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at replaced
      obtain ⟨_, _, _, _, _, ⟨⟩⟩ := replaced
    · cases replaced; exact .refl _ _
  obtain ⟨old, i, mid, activation, _, chosen, _, scheduled, _, _, set⟩ :=
    PqDeposits.replaceSmallest_handover replaced
  obtain ⟨atOld, eligible, _⟩ := PqDeposits.replacementTarget_best chosen
  obtain ⟨slot, after, other, atIndex⟩ := schedule_only scheduled
  have read := getValidator_eq_ok_iff.mp found
  -- The outgoing validator is active, so it is not the entrant.
  have distinct : i ≠ index.toNat := by
    rintro rfl
    rw [read] at atOld
    cases atOld
    rw [active_of_replaceable pq eligible] at inactive
    cases inactive
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨slot, fun p => ?_⟩
  simp only [isActiveAtFork, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set]
  by_cases atI : i = p
  · -- The outgoing validator keeps its activity: its handover comes after the epoch.
    subst p
    have kept : isActiveValidatorAtFork fork { old with activationEligibilityEpoch := activation }
        (getCurrentEpoch s) = isActiveValidatorAtFork fork old (getCurrentEpoch s) := by
      have active := active_of_replaceable pq eligible
      simp only [isActiveValidatorAtFork, pq, ite_true] at active ⊢
      rw [active]
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at active ⊢
      exact ⟨.inr (UInt64.not_le.mpr after), active.2⟩
    simp [atOld, kept]
  · simp only [atI, ite_false]
    by_cases atEntrant : p = index.toNat
    · -- The entrant is activated after the epoch, and was not active before.
      subst p
      rw [read]
      cases h : mid.validators.data[index.toNat]? with
      | none => simp [inactive]
      | some w => simp [active_false_of_lt ((atIndex w h).symm ▸ after), inactive]
    · rw [other p atEntrant]

/-- From PQ, a pending deposit keeps the slot and activity at the current epoch, at every position.

A top-up, an entry and an immediate exit change only validators that are not active at that epoch.

A replacement also sets the eligibility epoch of the outgoing validator to the booked epoch.

That epoch is after the current epoch, so the outgoing validator stays active at it. -/
theorem applyPendingDepositPq_forkActiveAt {s t : BeaconState preset fork} {pq : .pq ≤ fork}
    {d : PendingDeposit} (run : applyPendingDepositPq config checks s pq d = .ok t) :
    t.slot = s.slot ∧ ForkActiveAt (getCurrentEpoch s) s t := by
  suffices SameActive (getCurrentEpoch s) s t from this
  unfold applyPendingDepositPq at run
  dsimp only at run
  split at run
  · -- A known key: a top-up, then possibly a return from the reserve.
    simp only [bind_ok_iff, liftAccessor_ok] at run
    obtain ⟨index, _, top⟩ := run
    unfold PqDeposits.applyTopUp at top
    obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp top
    have first : SameActive (getCurrentEpoch s) s credited :=
      .of_validators (by obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp credit; rfl)
        (congrArg (·.data) (increaseBalance_validators credit))
    have epochEq : getCurrentEpoch credited = getCurrentEpoch s := by
      simp only [getCurrentEpoch, first.1]
    obtain ⟨v, found, rest⟩ := bind_ok_iff.mp rest
    dsimp only at rest
    split at rest
    · rename_i candidate
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨_, _, _, _, ⟨_, _⟩, replaced, rfl⟩ := rest
      have inactive := active_false_of_candidate pq (by simpa using candidate)
      have second := replaceSmallest_same pq found inactive replaced
      rw [epochEq] at second
      exact first.trans second
    · cases rest
      exact first
  · -- A new key.
    obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp run
    cases creates
    · cases rest; exact .refl _ _
    simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
    obtain ⟨index, indexOk, added, add, v, found, branch⟩ := rest
    have size := (getIndexForNewValidator_ok_iff.mp indexOk).2
    have pushed := addValidatorToRegistry_validators_eq_push add
    have addedSlot := addValidatorToRegistry_slot add
    have epochEq : getCurrentEpoch added = getCurrentEpoch s := by
      simp only [getCurrentEpoch, addedSlot]
    have read := getValidator_eq_ok_iff.mp found
    rw [pushed, size, Array.getElem?_push_size] at read
    obtain rfl := Option.some.inj read
    have newInactive {epoch : Epoch} := active_false_of_far (fork := fork) (epoch := epoch)
      (v := getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials d.amount) rfl
    have fresh : (getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials
        d.amount).activationEpoch = FAR_FUTURE_EPOCH := rfl
    -- The new validator joins at the end, where no validator was, and it is not active.
    have first : SameActive (getCurrentEpoch s) s added := by
      refine ⟨addedSlot, fun p => ?_⟩
      unfold isActiveAtFork
      rw [pushed, Array.getElem?_push]
      by_cases atEnd : p = s.validators.data.size
      · subst atEnd
        simp [newInactive]
      · simp [atEnd]
    -- An immediate exit writes the exit of the new validator, which is still not active.
    have exitSame {u : BeaconState preset fork} (exit : (do
        let w ← liftAccessor (liftArith (addChecked (getCurrentEpoch s)
          config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
        liftAccessor (added.setValidator index
          { getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials d.amount with
            exitEpoch := getCurrentEpoch s, withdrawableEpoch := w })) = .ok u) :
        SameActive (getCurrentEpoch s) s u := by
      simp only [bind_ok_iff, liftAccessor_ok] at exit
      obtain ⟨_, _, set⟩ := exit
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      refine first.trans ⟨rfl, fun p => ?_⟩
      simp only [isActiveAtFork, BeaconState.putValidator,
        Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set]
      by_cases atIndex : index.toNat = p
      · subst atIndex
        rw [pushed, size, Array.getElem?_push_size]
        -- The exit keeps the activation epoch, which is still unset.
        simp [newInactive, active_false_of_far (fork := fork) (epoch := getCurrentEpoch s)
          (v := { getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials d.amount with
            exitEpoch := getCurrentEpoch s, withdrawableEpoch := ‹_› }) rfl]
      · simp [atIndex]
    split at branch
    · simp only [bind_ok_iff, liftAccessor_ok] at branch
      obtain ⟨_, _, ⟨scheduled, won⟩, replaced, finish⟩ := branch
      have inactive := newInactive (epoch := getCurrentEpoch added)
      have second := replaceSmallest_same pq found inactive replaced
      rw [epochEq] at second
      cases won
      · exact exitSame finish
      · cases finish
        -- Registering the PQ data writes only the registrations.
        exact (first.trans second).trans (.of_validators rfl rfl)
    · exact exitSame branch

end EthLib.Consensus
