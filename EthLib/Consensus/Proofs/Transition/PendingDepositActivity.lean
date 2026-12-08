module

public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Transition.EpochPending
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.PqSeatWrites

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
theorem active_false_of_far {v : Validator} {epoch : Epoch}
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
  exact inactive

/-- A seat booking keeps the slot and activity at the current epoch.

It sets an activation epoch only from `FAR_FUTURE_EPOCH`, to an epoch after the current one. -/
private theorem sameActive_moveToAttestingSet {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    {index : ValidatorIndex} {effectiveBalance : Gwei} {epoch : Epoch}
    (computed : moveToAttestingSet config s pq index effectiveBalance = .ok (t, epoch)) :
    SameActive (getCurrentEpoch s) s t := by
  obtain ⟨bound, slot, size, each⟩ := moveToAttestingSet_activation computed
  refine ⟨slot, fun p => ?_⟩
  unfold isActiveAtFork
  cases read : s.validators.data[p]? with
  | none =>
    have missing : t.validators.data[p]? = none := by
      rw [Array.getElem?_eq_none_iff] at read ⊢
      omega
    simp [missing]
  | some v =>
    obtain ⟨w, atW, restored, written⟩ := each p v read
    rw [atW]
    rcases written with same | ⟨far, booked⟩
    · have unchanged : w = v := by rw [← restored, ← same]
      rw [unchanged]
    · -- The booked epoch is after the current one, so the validator is not active yet.
      simp only [Option.map_some, Option.getD_some, active_false_of_far far]
      simp only [isActiveValidatorAtFork_eq, isActiveValidator, booked, Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      left
      intro le
      have := UInt64.le_iff_toNat_le.mp le
      omega

/-- A replacement books the entering validator and dates a record, so it keeps activity. -/
private theorem sameActive_replaceAttestingValidator {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} {replaced index : ValidatorIndex} {effectiveBalance : Gwei}
    (computed : replaceAttestingValidator config s pq replaced index effectiveBalance = .ok t) :
    SameActive (getCurrentEpoch s) s t := by
  unfold replaceAttestingValidator at computed
  obtain ⟨⟨moved, _⟩, movedOk, rest⟩ := bind_ok_iff.mp computed
  have first := sameActive_moveToAttestingSet movedOk
  -- The handover writes only the attester records.
  dsimp only at rest
  repeat' split at rest
  all_goals first
    | (cases rest; done)
    | (simp only [pure, Except.pure, Except.ok.injEq] at rest
       subst rest
       exact first.trans (.of_validators rfl rfl))

/-- The replacement of the smallest attesting validator keeps activity. -/
private theorem sameActive_replaceSmallestAttestingValidator {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} {index : ValidatorIndex} {effectiveBalance : Gwei}
    {won : Bool}
    (computed : replaceSmallestAttestingValidator config s pq index effectiveBalance =
      .ok (t, won)) :
    SameActive (getCurrentEpoch s) s t := by
  unfold replaceSmallestAttestingValidator at computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · cases computed; exact .refl _ _
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  -- Each way out but the replacement returns the state unchanged.
  repeat' split at computed
  all_goals first
    | (cases computed; exact .refl _ _)
    | (obtain ⟨_, replacedOk, written⟩ := bind_ok_iff.mp computed
       cases written
       exact sameActive_replaceAttestingValidator replacedOk)

/-- From PQ, a pending deposit keeps the slot and activity at the current epoch, at every position.

A top-up, an entry and an immediate exit change only validators that are not active at that epoch.

A seat booking sets an activation epoch only from `FAR_FUTURE_EPOCH`.

It sets it to an epoch after the current one.

A replacement also dates a record, which activity does not read. -/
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
    unfold applyTopUp at top
    obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp top
    have first : SameActive (getCurrentEpoch s) s credited :=
      .of_validators (by obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp credit; rfl)
        (congrArg (·.data) (increaseBalance_validators credit))
    have epochEq : getCurrentEpoch credited = getCurrentEpoch s := by
      simp only [getCurrentEpoch, first.1]
    simp only [pure, Except.pure] at rest
    split at rest
    · -- A refill candidate may replace the smallest attesting validator.
      obtain ⟨_, -, ⟨_, _⟩, replacedOk, rest⟩ := bind_ok_iff.mp rest |>.imp fun _ h =>
        h.imp_right bind_ok_iff.mp
      cases rest
      have second := sameActive_replaceSmallestAttestingValidator replacedOk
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
    have newInactive {epoch : Epoch} : isActiveValidator
        (getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials d.amount) epoch =
          false :=
      active_false_of_far (fork := fork) rfl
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
        have exited : isActiveValidator
            { getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials d.amount with
              exitEpoch := getCurrentEpoch s, withdrawableEpoch := ‹_› } (getCurrentEpoch s) =
              false :=
          active_false_of_far (fork := fork) rfl
        simp [newInactive, exited]
      · simp [atIndex]
    split at branch
    · -- Registering the PQ data writes only the registrations.
      cases branch
      exact first.trans (.of_validators rfl rfl)
    · exact exitSame branch

end EthLib.Consensus
