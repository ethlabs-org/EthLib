module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.PqReserveExit
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.PqRegistrations
import EthLib.Consensus.Proofs.Transition.Requests

/-!
# Proofs: a block leaves a never activated validator alone, up to a reserve exit

A block keeps the epochs and the slash of each validator that was never activated.

From PQ a reserve exit may instead write it, at the epoch of the block.

The guards of the block operations give this frame.

A slashing, an exit and a consolidation each admit only a validator with an activation epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- A step keeps the activation, exit and withdrawable epochs and the slash of a validator. -/
structure RecordKept (old new : Validator) : Prop where
  activation : new.activationEpoch = old.activationEpoch
  exit : new.exitEpoch = old.exitEpoch
  withdrawable : new.withdrawableEpoch = old.withdrawableEpoch
  slashed : new.slashed = old.slashed

theorem RecordKept.refl (v : Validator) : RecordKept v v := ⟨rfl, rfl, rfl, rfl⟩

theorem RecordKept.trans {a b c : Validator} (one : RecordKept a b) (two : RecordKept b c) :
    RecordKept a c :=
  ⟨two.activation.trans one.activation, two.exit.trans one.exit,
    two.withdrawable.trans one.withdrawable, two.slashed.trans one.slashed⟩

/-- From a state at `epoch`, a step keeps each validator that was never activated.

From PQ a reserve exit at `epoch` may instead write it. -/
structure UnactivatedKept (epoch : Epoch) (s t : BeaconState preset fork) : Prop where
  size_le : s.validators.data.size ≤ t.validators.data.size
  records : ∀ (i : Nat) (old : Validator), s.validators.data[i]? = some old →
    old.activationEpoch = FAR_FUTURE_EPOCH → ∃ new, t.validators.data[i]? = some new ∧
      (RecordKept old new ∨ (.pq ≤ fork ∧ ReserveExitWrote epoch old new))

namespace UnactivatedKept

theorem refl (epoch : Epoch) (s : BeaconState preset fork) : UnactivatedKept epoch s s :=
  ⟨Nat.le_refl _, fun _ old found _ => ⟨old, found, .inl (.refl old)⟩⟩

/-- Two steps at one epoch make one.

A reserve exit then a kept record, or a kept record then a reserve exit, is the reserve exit.

Of two reserve exits, the later write is the result. -/
theorem trans {epoch : Epoch} {s m t : BeaconState preset fork}
    (one : UnactivatedKept epoch s m) (two : UnactivatedKept epoch m t) :
    UnactivatedKept epoch s t where
  size_le := Nat.le_trans one.size_le two.size_le
  records i old found far := by
    obtain ⟨mid, midFound, first⟩ := one.records i old found far
    have midFar : mid.activationEpoch = FAR_FUTURE_EPOCH := by
      rcases first with kept | ⟨-, wrote⟩
      · exact kept.activation.trans far
      · exact wrote.2.1
    obtain ⟨new, newFound, second⟩ := two.records i mid midFound midFar
    refine ⟨new, newFound, ?_⟩
    rcases first with kept | ⟨pq, wrote⟩ <;> rcases second with kept' | ⟨pq', wrote'⟩
    · exact .inl (kept.trans kept')
    · exact .inr ⟨pq', wrote'.after kept.activation⟩
    · exact .inr ⟨pq, wrote.then kept'.activation kept'.exit kept'.withdrawable⟩
    · exact .inr ⟨pq, wrote'.after (midFar.trans far.symm)⟩

/-- A step that keeps the validators keeps each of them. -/
theorem of_data {epoch : Epoch} {s t : BeaconState preset fork}
    (same : t.validators.data = s.validators.data) : UnactivatedKept epoch s t :=
  ⟨by simp [same], fun _ old found _ => ⟨old, by rw [same]; exact found, .inl (.refl old)⟩⟩

end UnactivatedKept

/-! ## The steps of a block -/

/-- A step inside a block: it keeps the slot, the marks and each never activated validator. -/
private def Kept (s t : BeaconState preset fork) : Prop :=
  UnactivatedKept (getCurrentEpoch s) s t ∧ t.slot = s.slot ∧ MarksKept s t

namespace Kept

private theorem refl (s : BeaconState preset fork) : Kept s s :=
  ⟨.refl _ s, rfl, .refl s⟩

private theorem trans {s m t : BeaconState preset fork} (one : Kept s m) (two : Kept m t) :
    Kept s t := by
  have epoch : getCurrentEpoch m = getCurrentEpoch s := by
    simp only [getCurrentEpoch, one.2.1]
  exact ⟨one.1.trans (epoch ▸ two.1), two.2.1.trans one.2.1, one.2.2.trans two.2.2⟩

private theorem of_data {t : BeaconState preset fork}
    (same : t.validators.data = state.validators.data := by rfl)
    (slot : t.slot = state.slot := by rfl) : Kept state t :=
  ⟨.of_data same, slot, fun _ v found => ⟨v, by rw [same]; exact found, rfl, rfl⟩⟩

private theorem foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s a t, step s a = .ok t → Kept s t) {xs : List α}
    (ok : xs.foldlM step state = .ok after) : Kept state after :=
  foldlM_ok_rel Kept refl trans keeps ok

/-- A write of one validator that keeps its marks.

A never activated validator keeps its record, or from PQ a reserve exit writes it. -/
private theorem setValidatorAt {i : Nat} {old v : Validator}
    (found : getValidatorAt state i = .ok old) (set : state.setValidatorAt i v = .ok after)
    (activation : v.activationEpoch = old.activationEpoch)
    (eligibility : v.activationEligibilityEpoch = old.activationEligibilityEpoch)
    (keeps : old.activationEpoch = FAR_FUTURE_EPOCH →
      RecordKept old v ∨ (.pq ≤ fork ∧ ReserveExitWrote (getCurrentEpoch state) old v)) :
    Kept state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : state.validators.data[i] = old := by simpa [getValidatorAt, inside] using found
  -- The record at another position stays, and the one at `i` is the new value.
  have read (j : Nat) (u : Validator) (at_j : state.validators.data[j]? = some u) :
      (j = i ∧ u = old ∧
        (state.putValidator i inside v).validators.data[j]? = some v) ∨
      (state.putValidator i inside v).validators.data[j]? = some u := by
    by_cases here : j = i
    · subst here
      refine .inl ⟨rfl, ?_, by simp [BeaconState.putValidator, RootedForkList.data_set, inside]⟩
      simpa [Array.getElem?_eq_getElem inside, oldEq] using at_j.symm
    · exact .inr (by simpa [BeaconState.putValidator, RootedForkList.data_set,
        Array.getElem?_set, here, Ne.symm here] using at_j)
  refine ⟨⟨by simp [BeaconState.putValidator, RootedForkList.data_set], fun j u at_j far => ?_⟩,
    rfl, fun j u at_j => ?_⟩
  · rcases read j u at_j with ⟨-, rfl, written⟩ | same
    · exact ⟨v, written, keeps far⟩
    · exact ⟨u, same, .inl (.refl u)⟩
  · rcases read j u at_j with ⟨-, rfl, written⟩ | same
    · exact ⟨v, written, activation, eligibility⟩
    · exact ⟨u, same, rfl, rfl⟩

private theorem setValidator {i : ValidatorIndex} {old v : Validator}
    (found : getValidator state i = .ok old) (set : state.setValidator i v = .ok after)
    (activation : v.activationEpoch = old.activationEpoch)
    (eligibility : v.activationEligibilityEpoch = old.activationEligibilityEpoch)
    (keeps : old.activationEpoch = FAR_FUTURE_EPOCH →
      RecordKept old v ∨ (.pq ≤ fork ∧ ReserveExitWrote (getCurrentEpoch state) old v)) :
    Kept state after :=
  setValidatorAt (by rwa [← getValidator_eq_getValidatorAt])
    (by rwa [← setValidator_eq_setValidatorAt]) activation eligibility keeps

/-- A step that appends one validator and keeps the others and the slot. -/
private theorem push {t : BeaconState preset fork} {w : Validator}
    (pushed : t.validators.data = state.validators.data.push w) (slot : t.slot = state.slot) :
    Kept state t := by
  have read (j : Nat) (u : Validator) (at_j : state.validators.data[j]? = some u) :
      t.validators.data[j]? = some u := by
    have inside := (Array.getElem?_eq_some_iff.mp at_j).1
    rw [pushed, Array.getElem?_push_lt inside]
    rwa [Array.getElem?_eq_getElem inside] at at_j
  exact ⟨⟨by rw [pushed, Array.size_push]; omega,
    fun j u at_j _ => ⟨u, read j u at_j, .inl (.refl u)⟩⟩, slot,
    fun j u at_j => ⟨u, read j u at_j, rfl, rfl⟩⟩

end Kept

/-! ## Guards -/

/-- An epoch before a later epoch is not the far future epoch. -/
private theorem ne_far_of_lt {e b : Epoch} (lt : e < b) : e ≠ FAR_FUTURE_EPOCH := by
  intro far
  have bound := b.toNat_lt
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  rw [UInt64.lt_iff_toNat_lt, far, farNat] at lt
  omega

/-- A validator activated by an epoch before another has an activation epoch. -/
private theorem activation_ne_far {v : Validator} {e b : Epoch} (le : v.activationEpoch ≤ e)
    (lt : e < b) : v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
  intro far
  rw [far] at le
  have bound := b.toNat_lt
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  rw [UInt64.le_iff_toNat_le, farNat] at le
  rw [UInt64.lt_iff_toNat_lt] at lt
  omega

/-- An active validator has an activation epoch. -/
private theorem activation_ne_far_of_active {v : Validator} {e : Epoch}
    (active : isActiveValidator v e = true) : v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
  exact activation_ne_far active.1 active.2

/-- A slashable validator has an activation epoch. -/
private theorem activation_ne_far_of_slashable {v : Validator} {e : Epoch}
    (slashable : isSlashableValidator v e = true) : v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
  simp only [isSlashableValidator, Bool.and_eq_true, decide_eq_true_eq] at slashable
  exact activation_ne_far slashable.1.2 slashable.2

/-- A validator that may request an exit has an activation epoch.

It is active, or from PQ it was replaced, so its activation is before its eligibility. -/
private theorem activation_ne_far_of_canRequest {v : Validator}
    (allowed : canRequest config state v = .ok true) : v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
  unfold canRequest at allowed
  dsimp only at allowed
  split at allowed
  · cases allowed
  · rename_i guard
    have canExit : (isActiveValidatorAtFork fork v (getCurrentEpoch state) ||
        (decide (Fork.pq ≤ fork) && PqDeposits.replaced v)) = true := by
      revert guard
      cases (isActiveValidatorAtFork fork v (getCurrentEpoch state) ||
        (decide (Fork.pq ≤ fork) && PqDeposits.replaced v)) <;> simp
    rcases Bool.or_eq_true_iff.mp canExit with active | replaced
    · exact activation_ne_far_of_active (isActiveValidator_of_atFork active)
    · have earlier := (Bool.and_eq_true_iff.mp replaced).2
      simp only [PqDeposits.replaced, decide_eq_true_eq] at earlier
      exact ne_far_of_lt earlier

/-- The guard of a reserve exit puts the exit after the epoch, at the withdrawable epoch. -/
private theorem reserve_pending {forkEpoch e : Epoch} {v : Validator}
    (guard : (PqDeposits.reserve forkEpoch v e && !PqDeposits.hasSeatValidator v e &&
      !PqDeposits.replaced v) = true) :
    e < v.exitEpoch ∧ v.exitEpoch = v.withdrawableEpoch := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at guard
  obtain ⟨⟨reserve, -⟩, notReplaced⟩ := guard
  simp only [PqDeposits.reserve, isReserveValidator] at reserve
  simp only [PqDeposits.replaced, decide_eq_false_iff_not] at notReplaced
  simp only [notReplaced, ↓reduceIte] at reserve
  split at reserve
  · cases reserve
  split at reserve
  · cases reserve
  simpa using reserve

/-! ## The operations of a block -/

namespace Kept

/-- An exit of a validator that has an activation epoch. -/
private theorem initiateValidatorExit {i : ValidatorIndex} {v : Validator}
    (found : getValidator state i = .ok v) (assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (ok : Consensus.initiateValidatorExit config state i = .ok after) : Kept state after := by
  obtain ⟨old, read, ⟨-, rfl⟩ | ⟨-, queued, _, _, queue, -, set⟩⟩ := initiateValidatorExit_ok ok
  · exact refl _
  have equal : old = v := Except.ok.inj (read.symm.trans found)
  subst equal
  have same := (exitQueue_validators_removed queue).1
  have removed : Kept state (removeValidatorPqRegistration state i) := of_data
  exact removed.trans <| (of_data (congrArg (·.data) same) (frame_exitQueue queue).slot).trans <|
    setValidator ((getValidator_of_validators_eq same i).trans read) set rfl rfl
      fun far => absurd far assigned

private theorem increaseBalance {i : ValidatorIndex} {amount : Gwei}
    (ok : Consensus.increaseBalance state i amount = .ok after) : Kept state after :=
  of_data (congrArg (·.data) (increaseBalance_validators ok)) (frame_increaseBalance ok).slot

private theorem decreaseBalance {i : ValidatorIndex} {amount : Gwei}
    (ok : Consensus.decreaseBalance state i amount = .ok after) : Kept state after :=
  of_data (congrArg (·.data) (decreaseBalance_validators ok)) (frame_decreaseBalance ok).slot

/-- A slashing of a validator that has an activation epoch. -/
private theorem slashValidator {i : ValidatorIndex} {v : Validator}
    {whistleblower : Option ValidatorIndex} (found : getValidator state i = .ok v)
    (assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (ok : Consensus.slashValidator config state i whistleblower = .ok after) :
    Kept state after := by
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  have exited := initiateValidatorExit found assigned run.exitedOk
  -- The exit keeps the activation epoch of the validator.
  obtain ⟨w, read, activation, -⟩ := exited.2.2 i.toNat v (getValidator_eq_ok_iff.mp found)
  have equal : w = run.validator :=
    Option.some.inj (read.symm.trans (getValidator_eq_ok_iff.mp run.validatorOk))
  subst equal
  have first := exited.trans (setValidator run.validatorOk run.markedOk rfl rfl
    fun far => absurd (far ▸ activation.symm) (Ne.symm (Ne.symm assigned)))
  have second := (of_data (state := run.marked)
    (t := { run.marked with slashings := run.slashings })).trans
    ((decreaseBalance run.loweredOk).trans
      ((increaseBalance run.raisedOk).trans (increaseBalance run.lastOk)))
  apply (first.trans second).trans
  rw [run.result_writes]
  exact of_data

private theorem processProposerSlashing {slashing : ProposerSlashing fork}
    (ok : Consensus.processProposerSlashing config checks state slashing = .ok after) :
    Kept state after := by
  obtain ⟨run, -⟩ := processProposerSlashing_steps ok
  exact slashValidator run.proposerOk (activation_ne_far_of_slashable run.slashable)
    (slashValidator_of_processProposerSlashing ok)

private theorem slashIfSlashable {step next : BeaconState preset fork × Bool}
    {index : ValidatorIndex} (ok : Consensus.slashIfSlashable config step index = .ok next) :
    Kept step.1 next.1 := by
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps ok
  exact run.result_of slashedAny (refl _) fun _ slashable slashed =>
    slashValidator run.validatorOk (activation_ne_far_of_slashable slashable) slashed

private theorem processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (ok : Consensus.processAttesterSlashing config checks state slashing = .ok after) :
    Kept state after := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  exact foldlM_ok_invariant (fun step => Kept state step.1)
    (fun _ _ _ before ok => before.trans (slashIfSlashable ok))
    (show Kept state (state, false).1 from refl state) folded

private theorem processVoluntaryExit {signed : SignedVoluntaryExit}
    (ok : Consensus.processVoluntaryExit config checks state signed = .ok after) :
    Kept state after := by
  unfold Consensus.processVoluntaryExit at ok
  simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok, liftSsz_ok] at ok
  obtain ⟨v, found, _, active, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, exited⟩ := ok
  exact initiateValidatorExit found (activation_ne_far_of_active active) exited

private theorem addValidator {pubkey : BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (ok : addValidatorToRegistry state pubkey credentials amount = .ok after) :
    Kept state after :=
  push (addValidatorToRegistry_validators_eq_push ok) (addValidatorToRegistry_slot ok)

private theorem applyPendingDeposit {deposit : PendingDeposit}
    (ok : Consensus.applyPendingDeposit config checks state deposit = .ok after) :
    Kept state after := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, ok⟩ | ⟨_, ok⟩
  · exact refl _
  · exact increaseBalance ok
  · exact addValidator ok

private theorem applyDeposit {pubkey : BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {signature : BLSSignature}
    (ok : Consensus.applyDeposit config checks state pubkey credentials amount signature =
      .ok after) : Kept state after := by
  rcases applyDeposit_cases ok with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, ok⟩
  · exact refl _
  · exact of_data
  · exact (addValidator added).trans of_data
  · exact applyPendingDeposit ok

private theorem processDeposit {before : fork < .hegota} {deposit : Deposit}
    (ok : Consensus.processDeposit config checks before state deposit = .ok after) :
    Kept state after := by
  obtain ⟨_, _, next, _, credited⟩ := processDeposit_ok ok
  exact (of_data (state := state)
    (t := { state with eth1DepositIndex := fun _ => next })).trans (applyDeposit credited)

private theorem processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (ok : Consensus.processBlsToExecutionChange config checks state signed = .ok after) :
    Kept state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  exact setValidator run.validatorOk run.nextOk rfl rfl fun _ => .inl ⟨rfl, rfl, rfl, rfl⟩

private theorem queueExcessActiveBalance {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (ok : Consensus.queueExcessActiveBalance state electra index = .ok after) :
    Kept state after := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes ok
  exact of_data

private theorem switchToCompoundingValidator {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (ok : Consensus.switchToCompoundingValidator state electra index = .ok after) :
    Kept state after := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps ok
  exact (setValidator run.validatorOk run.switchedOk rfl rfl
    fun _ => .inl ⟨rfl, rfl, rfl, rfl⟩).trans (queueExcessActiveBalance run.queuedOk)

/-- From PQ, a reserve exit writes the next epoch into both fields of a reserve validator.

Its guard admits only a validator with no activation epoch, whose exit is after the epoch and
equals its withdrawable epoch.

When the next epoch is the far future epoch, those were it already, so the record is kept. -/
private theorem initiateReserveExit {forkEpoch : Epoch} {index : ValidatorIndex} {exited : Bool}
    (pq : .pq ≤ fork)
    (ok : PqDeposits.initiateReserveExit forkEpoch state index = .ok (after, exited)) :
    Kept state after := by
  unfold PqDeposits.initiateReserveExit at ok
  obtain ⟨v, found, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  · rename_i guard
    simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨next, nextOk, _, set, rfl, -⟩ := ok
    have far := PqDeposits.activationEpoch_of_reserveExit guard
    have pending := reserve_pending guard
    have sum := (Uint64.addChecked_ok_iff.mp nextOk).2
    rw [UInt64.toNat_one] at sum
    have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    refine setValidator found set rfl rfl fun _ => ?_
    by_cases top : next = FAR_FUTURE_EPOCH
    -- The next epoch is the last one, so the exit and the withdrawable epoch were it already.
    · have exitFar : v.exitEpoch = FAR_FUTURE_EPOCH := by
        have lt := UInt64.lt_iff_toNat_lt.mp pending.1
        have bound := v.exitEpoch.toNat_lt
        rw [top] at sum
        apply UInt64.toNat_inj.mp
        omega
      exact .inl ⟨rfl, by rw [top, exitFar], by rw [top, ← pending.2, exitFar], rfl⟩
    · exact .inr ⟨pq, far, far, sum, sum⟩
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, -⟩ := ok
    exact refl _

private theorem processWithdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : Consensus.processWithdrawalRequest config state electra request = .ok after) :
    Kept state after := by
  rcases withdrawalRequest_cases ok with rfl | ⟨pq, _, -, reserve⟩ |
    ⟨_, _, accepted, exited⟩ | ⟨_, _, _, requested, withdrawn⟩
  · exact refl _
  · exact initiateReserveExit pq reserve
  · exact initiateValidatorExit (getValidator_eq_ok_iff.mpr accepted.found)
      (activation_ne_far_of_canRequest accepted.allowed) exited
  · have inside := requested.lt_size
    exact of_data (congrArg (·.data) (requestPartialWithdrawal_kept withdrawn).1)
      (frame_requestPartialWithdrawal inside withdrawn).slot

/-- From PQ, an exit request keyed by a registered PQ key. -/
private theorem processVoluntaryExitRequest {pq : .pq ≤ fork} {request : VoluntaryExitRequest}
    (ok : Consensus.processVoluntaryExitRequest config state pq request = .ok after) :
    Kept state after := by
  unfold Consensus.processVoluntaryExitRequest at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' split at ok
  all_goals try first
    | (cases ok; done)
    | (cases ok; exact refl _)
  -- A reserve exit.
  · rename_i _ _ _ _ _ _ _ _ ran exited
    cases ok
    exact initiateReserveExit pq (liftAccessor_ok.mp ran)
  -- An ordinary exit of a validator that may request it.
  · rename_i _ _ _ _ v read _ _ _ _ _ _ canOk allowed _ _ _ _
    subst allowed
    exact initiateValidatorExit (liftAccessor_ok.mp read) (activation_ne_far_of_canRequest canOk)
      (liftAccessor_ok.mp ok)

/-- A consolidation exits a source that has an activation epoch. -/
private theorem queueConsolidation {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (found : state.validators.data[sourceIndex.toNat]? = some source)
    (assigned : source.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (ok : Consensus.queueConsolidation config state electra sourceIndex source targetIndex =
      .ok after) : Kept state after := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  exact (of_data (state := state) (t := run.churn.result.1) rfl).trans <|
    (setValidator (old := source) (getValidator_eq_ok_iff.mpr (by simpa using found))
      run.writtenOk rfl rfl fun far => absurd far assigned).trans of_data

private theorem processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (ok : Consensus.processConsolidationRequest config state electra request = .ok after) :
    Kept state after := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact refl _
  · exact switchToCompoundingValidator switched
  · exact queueConsolidation accepted.sourceAt
      (activation_ne_far_of_active accepted.sourceActive) queued

private theorem processDepositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (ok : Consensus.processDepositRequest state electra request = .ok after) :
    Kept state after :=
  of_data (congrArg (·.data) (processDepositRequest_registry_balances ok).1)
    (frame_processDepositRequest ok).slot

private theorem processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (ok : Consensus.processExecutionRequests config state body electra = .ok after) :
    Kept state after := by
  simp only [Consensus.processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at ok
  obtain ⟨_, deposits, _, withdrawals, consolidations⟩ := ok
  exact (foldlM (fun _ _ _ ok => processDepositRequest ok) deposits).trans <|
    (foldlM (fun _ _ _ ok => processWithdrawalRequest ok) withdrawals).trans
      (foldlM (fun _ _ _ ok => processConsolidationRequest ok) consolidations)

/-- From Gloas, the payload of the parent block. -/
private theorem processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (ok : Consensus.processParentExecutionPayload config checks state gloas body = .ok after) :
    Kept state after :=
  processParentExecutionPayload_step_of Kept refl (fun one two => one.trans two)
    (fun frame same => of_data (congrArg (·.data) same) frame.slot)
    processWithdrawalRequest processConsolidationRequest processVoluntaryExitRequest ok

/-- A block keeps the slot, the marks and each never activated validator, up to a reserve exit.
-/
private theorem processBlock {block : BeaconBlock preset fork}
    (ok : Consensus.processBlock config checks engine state block = .ok after) :
    Kept state after := by
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput ok
  have head : Kept state input :=
    OperationsInput.step_of Kept refl (fun one two => one.trans two)
      (fun _ paid => processParentExecutionPayload paid)
      (fun headed => by
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
        exact of_data)
      (fun _ executed => of_data (congrArg (·.data) (processBlockExecution_validators executed))
        (frame_processBlockExecution executed).slot)
      (fun revealed => by
        obtain ⟨_, rfl⟩ := processRandao_eq revealed
        exact of_data)
      (fun _ voted => by
        obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
        exact of_data (by rw [← rest]) (by rw [← rest]))
      started
  obtain ⟨_, _, _, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds_of Kept refl (fun one two => one.trans two) processDeposit
      processVoluntaryExit processBlsToExecutionChange processExecutionRequests operated
  have tail : Kept last after := by
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact of_data
    · cases synced
      exact refl _
  exact head.trans <| (foldlM (fun _ _ _ ok => processProposerSlashing ok) proposersOk).trans <|
    (foldlM (fun _ _ _ ok => processAttesterSlashing ok) slashingsOk).trans <|
    (foldlM (fun _ _ _ ok => of_data (congrArg (·.data) (processAttestation_registry ok).1)
      (frame_processAttestation ok).slot) attestedOk).trans <| rest.trans tail

end Kept

/-- A block keeps each validator that was never activated, at every fork.

It keeps the activation, exit and withdrawable epochs and the slash of such a validator.

From PQ a reserve exit at the epoch of the block may instead write it.

The guards of the operations give this: a slashing, an exit and a consolidation each admit only a
validator with an activation epoch. -/
theorem unactivatedKept_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    UnactivatedKept (getCurrentEpoch state) state after :=
  (Kept.processBlock computed).1

/-- A block keeps the lifecycle of each validator at every fork, up to a reserve exit.

A validator with an activation epoch keeps its assigned epochs.

One that was never activated keeps its record, or from PQ a reserve exit at the epoch of the block
writes it. -/
theorem lifecycleOrReserve_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    state.validators.data.size ≤ after.validators.data.size ∧
      ∀ (i : Nat) (old : Validator), state.validators.data[i]? = some old →
        ∃ new, after.validators.data[i]? = some new ∧ (ValidatorLifecycle old new ∨
          (.pq ≤ fork ∧ ReserveExitWrote (getCurrentEpoch state) old new)) := by
  have activated := activatedLifecycle_processBlock computed
  have unactivated := unactivatedKept_processBlock computed
  refine ⟨activated.size_le, fun i old found => ?_⟩
  by_cases far : old.activationEpoch = FAR_FUTURE_EPOCH
  · obtain ⟨new, read, kept | wrote⟩ := unactivated.records i old found far
    · exact ⟨new, read, .inl ⟨fun _ => kept.activation, fun _ => kept.exit⟩⟩
    · exact ⟨new, read, .inr wrote⟩
  · obtain ⟨new, read, kept⟩ := activated.validators i old found
    exact ⟨new, read, .inl (kept far)⟩

/-- From Gloas, the payload of the parent block keeps each never activated validator.

From PQ a reserve exit at the epoch of the state may instead write it. -/
theorem unactivatedKept_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    UnactivatedKept (getCurrentEpoch state) state after :=
  (Kept.processParentExecutionPayload computed).1

/-- From Gloas, the payload of the parent block keeps the lifecycle of each validator at every
fork, up to a reserve exit.

A validator with an activation epoch keeps its assigned epochs.

One that was never activated keeps its record, or from PQ a reserve exit at the epoch of the state
writes it.

Before PQ, `registryLifecycle_processParentExecutionPayload` gives the lifecycle alone. -/
theorem lifecycleOrReserve_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    state.validators.data.size ≤ after.validators.data.size ∧
      ∀ (i : Nat) (old : Validator), state.validators.data[i]? = some old →
        ∃ new, after.validators.data[i]? = some new ∧ (ValidatorLifecycle old new ∨
          (.pq ≤ fork ∧ ReserveExitWrote (getCurrentEpoch state) old new)) := by
  have activated := activatedLifecycle_processParentExecutionPayload computed
  have unactivated := unactivatedKept_processParentExecutionPayload computed
  refine ⟨activated.size_le, fun i old found => ?_⟩
  by_cases far : old.activationEpoch = FAR_FUTURE_EPOCH
  · obtain ⟨new, read, kept | wrote⟩ := unactivated.records i old found far
    · exact ⟨new, read, .inl ⟨fun _ => kept.activation, fun _ => kept.exit⟩⟩
    · exact ⟨new, read, .inr wrote⟩
  · obtain ⟨new, read, kept⟩ := activated.validators i old found
    exact ⟨new, read, .inl (kept far)⟩

end EthLib.Consensus
