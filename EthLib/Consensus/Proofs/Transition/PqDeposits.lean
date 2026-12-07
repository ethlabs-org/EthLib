module

public import EthLib.Consensus.Transition.PqDeposits
public import EthLib.Consensus.Proofs.Transition.EpochUpdates
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Time

/-! # PQ admission and handover properties

These laws apply to individual transitions. -/

public section

namespace EthLib.Consensus.PqDeposits

open Base Uint64

variable {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
  {amount perEpoch : Gwei} {forkEpoch epoch marker : Epoch} {path : Admission} {v : Validator}

/-- Neither admission path leaves eligibility unassigned under the preset's epoch bound. -/
theorem marker_lt_far (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (live : forkEpoch < FAR_FUTURE_EPOCH)
    (set : path.marker forkEpoch (getCurrentEpoch s) = .ok marker) : marker < FAR_FUTURE_EPOCH := by
  cases path with
  | newValidator => exact nextEpoch_lt_farFuture twoSlots set
  | fromReserve => cases set; exact live

/-- A marker after the fork cannot have been written by a reserve admission. -/
theorem marker_after_fork (set : path.marker forkEpoch epoch = .ok marker)
    (later : forkEpoch < marker) :
    path = .newValidator := by
  cases path with
  | newValidator => rfl
  | fromReserve => cases set; exact False.elim ((UInt64.lt_irrefl _) later)

/-- Exit-withdrawable order gives reserve membership for an unscheduled validator. -/
theorem reserve_of_unscheduled (current : epoch < FAR_FUTURE_EPOCH)
    (eligible : v.activationEligibilityEpoch < FAR_FUTURE_EPOCH)
    (pending : v.activationEpoch = FAR_FUTURE_EPOCH)
    (unexiting : v.exitEpoch = FAR_FUTURE_EPOCH) (ordered : v.exitEpoch ≤ v.withdrawableEpoch) :
    reserve forkEpoch v epoch = true := by
  have far : v.withdrawableEpoch = FAR_FUTURE_EPOCH := by
    rw [unexiting, UInt64.le_iff_toNat_le] at ordered
    apply UInt64.toNat_inj.mp
    have := v.withdrawableEpoch.toNat_lt
    change 2 ^ 64 - 1 ≤ _ at ordered
    change _ = 2 ^ 64 - 1
    omega
  simp [reserve, replaced, pending, isScheduledValidator, isReserveValidator, unexiting, far,
    current, UInt64.not_le.mpr current, UInt64.not_lt.mpr (UInt64.le_of_lt eligible)]

/-- A validator with an assigned exit cannot return through refill. -/
theorem no_refill_of_exit (exited : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    refillCandidate forkEpoch s v = false := by
  simp [refillCandidate, isRefillCandidate, exited]

/-- No target means no churn is booked and the registry is unchanged. -/
theorem replaceSmallest_no_target
    (empty : replacementTarget s.validators.data (getCurrentEpoch s) amount = none) :
    replaceSmallest perEpoch s electra index amount path forkEpoch = .ok (s, false) := by
  simp [replaceSmallest, empty, pure, Except.pure]

/-- Even a replacement booked in the fork epoch takes effect after the fork. -/
theorem schedule_after_fork (started : forkEpoch ≤ getCurrentEpoch s)
    (booked : schedule perEpoch s electra index amount path forkEpoch = .ok (t, epoch)) :
    forkEpoch < epoch := by
  simp only [schedule, bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at booked
  obtain ⟨first, firstOk, ⟨atEpoch, left⟩, queued, _, _, _, _, _, _, _, rfl⟩ := booked
  have firstValue := (computeActivationExitEpoch_ok_iff.mp firstOk).2
  have later := (churnQueue_spend queued).1
  change forkEpoch < atEpoch
  rw [UInt64.lt_iff_toNat_lt]
  rw [UInt64.le_iff_toNat_le] at started later
  rw [UInt64.toNat_max] at later
  omega

/- Read back the validator written by the scheduler. -/
private theorem schedule_entry
    (booked : schedule perEpoch s electra index amount path forkEpoch = .ok (t, epoch)) :
    ∃ entered, getValidator t index = .ok entered ∧ entered.activationEpoch = epoch ∧
      path.marker forkEpoch (getCurrentEpoch s) = .ok entered.activationEligibilityEpoch := by
  simp only [schedule, bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at booked
  obtain ⟨_, _, ⟨_, _⟩, _, _, _, _, marked, _, set, rfl, rfl⟩ := booked
  exact ⟨_, getValidator_setValidator_self set, rfl, marked⟩

/-- Scheduled entrants have assigned eligibility, which is after the fork only for new entrants. -/
theorem scheduled_eligibility (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (live : forkEpoch < FAR_FUTURE_EPOCH)
    (booked : schedule perEpoch s electra index amount path forkEpoch = .ok (t, epoch)) :
    ∃ entered, getValidator t index = .ok entered ∧ entered.activationEpoch = epoch ∧
      entered.activationEligibilityEpoch < FAR_FUTURE_EPOCH ∧
      (forkEpoch < entered.activationEligibilityEpoch → path = .newValidator) := by
  obtain ⟨v, found, assigned, marked⟩ := schedule_entry booked
  exact ⟨v, found, assigned, marker_lt_far twoSlots live marked, marker_after_fork marked⟩

/-- Neither scheduling path writes registrations. -/
theorem schedule_registrations
    (booked : schedule perEpoch s electra index amount path forkEpoch = .ok (t, epoch)) :
    t.validatorPqRegistrations = s.validatorPqRegistrations := by
  simp only [schedule, bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at booked
  obtain ⟨_, _, ⟨_, _⟩, _, _, _, _, _, _, set, rfl, _⟩ := booked
  obtain ⟨_, rfl⟩ := setValidator_ok set
  rfl

/-- Replacement preserves registration key uniqueness because the entire list is unchanged. -/
theorem replaceSmallest_registrations {won : Bool}
    (step : replaceSmallest perEpoch s electra index amount path forkEpoch = .ok (t, won)) :
    t.validatorPqRegistrations = s.validatorPqRegistrations := by
  unfold replaceSmallest at step
  split at step
  · cases step; rfl
  split at step
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at step
    obtain ⟨⟨mid, atEpoch⟩, booked, _, set, rfl, _⟩ := step
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    exact schedule_registrations (t := mid) booked
  · cases step; rfl

/-- Replaced validators bypass the reserve exit even during their reserve interval. -/
theorem initiateReserveExit_replaced (found : getValidator s index = .ok v)
    (old : replaced v = true) :
    initiateReserveExit forkEpoch s index = .ok (s, false) := by
  simp [initiateReserveExit, found, old, bind, Except.bind, pure, Except.pure]

/-- Any finite future activation rejects the fast exit, regardless of how far ahead it is. -/
theorem initiateReserveExit_scheduled (found : getValidator s index = .ok v)
    (future : getCurrentEpoch s < v.activationEpoch)
    (assigned : v.activationEpoch < FAR_FUTURE_EPOCH) :
    initiateReserveExit forkEpoch s index = .ok (s, false) := by
  simp [initiateReserveExit, found, isScheduledValidator, future, assigned, bind, Except.bind,
    pure, Except.pure]

private theorem booked_gt_target {validators : Array Validator} {i : Nat}
    (chosen : replacementTarget validators epoch amount = some (v, i)) :
    v.effectiveBalance < amount := by
  unfold replacementTarget at chosen
  generalize List.foldl _ _ _ = target at chosen
  cases target with
  | none => cases chosen
  | some target =>
    change (if target.1.effectiveBalance < amount then some target else none) = some (v, i)
      at chosen
    split at chosen
    · cases chosen; assumption
    · cases chosen

/-- A successful replacement books strictly more than the outgoing validator's effective balance. -/
theorem replaceSmallest_target
    (won : replaceSmallest perEpoch s electra index amount path forkEpoch = .ok (t, true)) :
    ∃ old i, replacementTarget s.validators.data (getCurrentEpoch s) amount = some (old, i) ∧
      old.effectiveBalance < amount := by
  unfold replaceSmallest at won
  split at won
  · cases won
  split at won
  · exact ⟨_, _, ‹_ = some _›, booked_gt_target ‹_ = some _›⟩
  · cases won

/-- On success, the old signer's eligibility is set to the epoch booked for the entrant. -/
theorem replaceSmallest_handover
    (won : replaceSmallest perEpoch s electra index amount path forkEpoch = .ok (t, true)) :
    ∃ old i mid activation entrant,
      replacementTarget s.validators.data (getCurrentEpoch s) amount = some (old, i) ∧
      old.effectiveBalance < amount ∧
      schedule perEpoch s electra index amount path forkEpoch = .ok (mid, activation) ∧
      getValidator mid index = .ok entrant ∧ entrant.activationEpoch = activation ∧
      mid.setValidatorAt i { old with activationEligibilityEpoch := activation } = .ok t := by
  unfold replaceSmallest at won
  split at won
  · cases won
  split at won
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at won
    obtain ⟨⟨mid, a⟩, scheduled, _, set, rfl, _⟩ := won
    obtain ⟨v, atIndex, assigned, _⟩ := schedule_entry scheduled
    exact ⟨_, _, mid, a, v, ‹_ = some _›, booked_gt_target ‹_ = some _›, scheduled,
      atIndex, assigned, set⟩
  · cases won

/-- The fast exit writes the same next epoch in both fields and changes nothing else. -/
theorem initiateReserveExit_success
    (step : initiateReserveExit forkEpoch s index = .ok (t, true)) :
    ∃ v next, getValidator s index = .ok v ∧ addChecked (getCurrentEpoch s) 1 = .ok next ∧
      s.setValidator index { v with exitEpoch := next, withdrawableEpoch := next } = .ok t := by
  unfold initiateReserveExit at step
  obtain ⟨v, found, step⟩ := bind_ok_iff.mp step
  dsimp only at step
  split at step
  · simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at step
    obtain ⟨next, nextOk, _, set, rfl, _⟩ := step
    exact ⟨v, next, found, nextOk, set⟩
  · cases step

/-- An unexiting replaced signer's effective balance cannot increase at an update. -/
theorem replaced_update_le {balance result : Gwei} (old : replaced v = true)
    (unexiting : v.exitEpoch = FAR_FUTURE_EPOCH)
    (updated : updatedEffectiveBalance preset (effectiveBalanceCap preset v) balance
      v.effectiveBalance = .ok result) :
    result ≤ v.effectiveBalance := by
  simp [effectiveBalanceCap, old, unexiting] at updated
  exact updatedEffectiveBalance_le_largest (UInt64.le_refl _) updated

/-- A validator's balance from booking, counting charged deposits, rewards and other inflows. -/
inductive CreditPath (initial : Nat) : Nat → Nat → Nat → Nat → Prop where
  | booking : CreditPath initial initial 0 0 0
  | step {before deposits rewards other} (prior : CreditPath initial before deposits rewards other)
      (deposit reward inflow debit : Nat) :
      CreditPath initial (before + deposit + reward + inflow - debit)
        (deposits + deposit) (rewards + reward) (other + inflow)

private theorem CreditPath.bound {initial balance deposits rewards other : Nat}
    (path : CreditPath initial balance deposits rewards other) :
    balance ≤ initial + deposits + rewards + other := by
  induction path with
  | booking => omega
  | step _ _ _ _ _ ih => omega

/-- The updated balance is bounded by the bid, its rounding residue, credits and hysteresis. -/
theorem entrant_update_budget {preset : Preset} {initial cap current old limit result : Gwei}
    {deposits rewards other : Nat} (oldCap : old ≤ cap) (capBound : limit ≤ cap)
    (credits : CreditPath initial.toNat current.toNat deposits rewards other)
    (update : updatedEffectiveBalance preset limit current old = .ok result) :
    result.toNat ≤ (min (roundToIncrement preset initial) cap).toNat +
      initial.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat + deposits + rewards + other +
      preset.downwardBand := by
  have credited := credits.bound
  have byBalance := updatedEffectiveBalance_le_add update
  have byCap : result ≤ cap := by
    rcases updatedEffectiveBalance_eq_or_le update with rfl | ⟨_, h⟩
    · exact oldCap
    · exact UInt64.le_trans h capBound
  rw [UInt64.min_def]
  split
  · rw [toNat_roundToIncrement]
    have := Nat.mod_le initial.toNat preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    omega
  · have := UInt64.le_iff_toNat_le.mp byCap
    omega

end EthLib.Consensus.PqDeposits
