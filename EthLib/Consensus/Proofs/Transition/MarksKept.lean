module

public import EthLib.Consensus.Proofs.Transition.Block
public import EthLib.Consensus.Proofs.Transition.BuilderRequests
public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Proofs.Transition.ParentPayload
public import EthLib.Consensus.Proofs.Transition.PqRegistrations
public import EthLib.Consensus.Proofs.Transition.Requests
public import EthLib.Consensus.Proofs.Transition.StateTransition
public import EthLib.Consensus.Proofs.Transition.SyncAggregate
public import EthLib.Consensus.Proofs.Transition.Withdrawals

/-!
# Proofs: the steps of a block keep the activation and eligibility epochs

Each step of a block keeps the activation and eligibility epochs of every validator it had.

The whole block is in `Invariants`, which reads these steps.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- A step that keeps the activation and eligibility epochs of each validator it had.

Validators it adds may have any epochs. -/
def MarksKept (state after : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
    ∃ w, after.validators.data[i]? = some w ∧ w.activationEpoch = v.activationEpoch ∧
      w.activationEligibilityEpoch = v.activationEligibilityEpoch

theorem MarksKept.refl (state : BeaconState preset fork) : MarksKept state state :=
  fun _ v found => ⟨v, found, rfl, rfl⟩

theorem MarksKept.trans {first second third : BeaconState preset fork}
    (one : MarksKept first second) (two : MarksKept second third) : MarksKept first third := by
  intro i v found
  obtain ⟨m, middle, a, e⟩ := one i v found
  obtain ⟨w, last, a', e'⟩ := two i m middle
  exact ⟨w, last, a'.trans a, e'.trans e⟩

/-- Equal validator arrays keep the marks. -/
theorem MarksKept.of_data
    (same : after.validators.data = state.validators.data := by rfl) : MarksKept state after :=
  fun _ v found => ⟨v, by rw [same]; exact found, rfl, rfl⟩

/-- A fold of steps that each keep the marks keeps them. -/
theorem MarksKept.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s x s', step s x = .ok s' → MarksKept s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : MarksKept state after :=
  foldlM_ok_invariant (MarksKept state) (fun _ _ _ before ok => before.trans (keeps _ _ _ ok))
    (MarksKept.refl state) computed

/-- The marks kept, with one exception from PQ.

A late registration sets an active validator's eligibility epoch to `epoch + 1`.

The write is spec b002504af, pq/beacon-chain.md:2713.

Activation epochs are kept. -/
def MarksKeptExcept (epoch : Epoch) (state after : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
    ∃ w, after.validators.data[i]? = some w ∧ w.activationEpoch = v.activationEpoch ∧
      (w.activationEligibilityEpoch = v.activationEligibilityEpoch ∨
        .pq ≤ fork ∧ v.activationEpoch ≤ epoch ∧
          w.activationEligibilityEpoch.toNat = epoch.toNat + 1)

theorem MarksKept.toExcept {epoch : Epoch} (kept : MarksKept state after) :
    MarksKeptExcept epoch state after := fun i v found =>
  let ⟨w, read, a, e⟩ := kept i v found
  ⟨w, read, a, .inl e⟩

theorem MarksKeptExcept.refl (epoch : Epoch) (state : BeaconState preset fork) :
    MarksKeptExcept epoch state state :=
  (MarksKept.refl state).toExcept

theorem MarksKeptExcept.trans {epoch : Epoch} {first second third : BeaconState preset fork}
    (one : MarksKeptExcept epoch first second) (two : MarksKeptExcept epoch second third) :
    MarksKeptExcept epoch first third := by
  intro i v found
  obtain ⟨m, middle, a, e⟩ := one i v found
  obtain ⟨w, last, a', e'⟩ := two i m middle
  refine ⟨w, last, a'.trans a, ?_⟩
  rcases e' with same | ⟨pq, le, late⟩
  · rcases e with same' | ⟨pq, le, late⟩
    · exact .inl (same.trans same')
    · exact .inr ⟨pq, le, same ▸ late⟩
  · exact .inr ⟨pq, a ▸ le, late⟩

/-- From PQ, a late registration keeps the slot and the marks.

The exception is the validator it registers, which is active.

It gets the eligibility epoch after the current one. -/
theorem marksKeptExcept_processValidatorPqRegistrationRequestPq {pq : .pq ≤ fork}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequestPq state pq request = .ok after) :
    MarksKeptExcept (getCurrentEpoch state) state after ∧ after.slot = state.slot := by
  rcases processValidatorPqRegistrationRequestPq_eq computed with rfl |
    ⟨position, inside, index, eligibility, -, accepted, next, rfl⟩
  · exact ⟨.refl _ _, rfl⟩
  refine ⟨fun j v read => ?_, rfl⟩
  simp only [writeLateRegistration, BeaconState.putValidator,
    Serialization.Ssz.RootedForkList.data_set] at read ⊢
  by_cases same : j = position
  · subst same
    obtain rfl : v = state.validators.data[j] := by
      simpa [Array.getElem?_eq_getElem inside] using read.symm
    -- The registered validator passed the activity check at the current epoch.
    simp only [lateRegistrationAccepted, Bool.and_eq_true] at accepted
    have active := accepted.1.1.1.1.1.1.1.1.1
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
    exact ⟨{ state.validators.data[j] with activationEligibilityEpoch := eligibility },
      by simp [inside], rfl, .inr ⟨pq, active.1, next⟩⟩
  · refine ⟨v, ?_, rfl, .inl rfl⟩
    simp only [Array.getElem?_set, Ne.symm same, ↓reduceIte]
    exact read

/-- From PQ, the late registrations of a payload keep the slot and the marks.

The exception is each validator they register, which is active.

It gets the eligibility epoch after the current one. -/
theorem marksKeptExcept_lateRegistrations {pq : .pq ≤ fork}
    {requests : List ValidatorPQRegistrationRequest}
    (computed : requests.foldlM (processValidatorPqRegistrationRequestPq · pq ·) state =
      .ok after) :
    MarksKeptExcept (getCurrentEpoch state) state after ∧ after.slot = state.slot := by
  refine foldlM_ok_invariant
    (fun t => MarksKeptExcept (getCurrentEpoch state) state t ∧ t.slot = state.slot)
    (fun mid _ next ⟨kept, slot⟩ step => ?_) ⟨.refl _ _, rfl⟩ computed
  obtain ⟨stepKept, stepSlot⟩ := marksKeptExcept_processValidatorPqRegistrationRequestPq step
  have epoch : getCurrentEpoch mid = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  exact ⟨kept.trans (epoch ▸ stepKept), stepSlot.trans slot⟩

private theorem MarksKept.setValidatorAt {index : Nat} {validator old : Validator}
    (found : getValidatorAt state index = .ok old)
    (set : state.setValidatorAt index validator = .ok after)
    (activation : validator.activationEpoch = old.activationEpoch)
    (eligibility : validator.activationEligibilityEpoch = old.activationEligibilityEpoch) :
    MarksKept state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : state.validators.data[index] = old := by simpa [getValidatorAt, inside] using found
  intro j v read
  by_cases same : j = index
  · subst same
    obtain rfl : v = old := by simpa [Array.getElem?_eq_getElem inside, oldEq] using read.symm
    exact ⟨validator, by
      simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside],
      activation, eligibility⟩
  · refine ⟨v, ?_, rfl, rfl⟩
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, Ne.symm same, ↓reduceIte]
    exact read

private theorem MarksKept.setValidator {index : ValidatorIndex} {validator old : Validator}
    (found : getValidator state index = .ok old)
    (set : state.setValidator index validator = .ok after)
    (activation : validator.activationEpoch = old.activationEpoch)
    (eligibility : validator.activationEligibilityEpoch = old.activationEligibilityEpoch) :
    MarksKept state after :=
  MarksKept.setValidatorAt (by rwa [← getValidator_eq_getValidatorAt])
    (by rwa [← setValidator_eq_setValidatorAt]) activation eligibility

private theorem MarksKept.push {validator : Validator}
    (added : after.validators.data = state.validators.data.push validator) :
    MarksKept state after := by
  intro j v before
  have inside := (Array.getElem?_eq_some_iff.mp before).1
  refine ⟨v, ?_, rfl, rfl⟩
  rw [added, Array.getElem?_push_lt inside, ← Array.getElem?_eq_getElem inside]
  exact before

private theorem marksKept_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : MarksKept state after :=
  MarksKept.of_data (congrArg (·.data) (increaseBalance_validators computed))

theorem marksKept_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : MarksKept state after :=
  MarksKept.of_data (congrArg (·.data) (decreaseBalance_validators computed))

theorem marksKept_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) : MarksKept state after := by
  obtain ⟨old, read, unchanged | ⟨-, queued, exitEpoch, withdrawable, queue, -, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · rw [unchanged.2]
    exact MarksKept.refl _
  · have same := (exitQueue_validators_removed queue).1
    have found : getValidator queued index = .ok old :=
      (getValidator_of_validators_eq same index).trans read
    exact (MarksKept.of_data (congrArg (·.data) same) : MarksKept state queued).trans
      (MarksKept.setValidator found set rfl rfl)

private theorem marksKept_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    MarksKept state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  refine (marksKept_initiateValidatorExit run.exitedOk).trans <|
    (MarksKept.setValidator
      (validator := { run.validator with slashed := true, withdrawableEpoch := _ })
      run.validatorOk run.markedOk rfl rfl).trans <|
    (MarksKept.of_data :
      MarksKept run.marked { run.marked with slashings := run.slashings }).trans <|
    (marksKept_decreaseBalance run.loweredOk).trans <|
    (marksKept_increaseBalance run.raisedOk).trans <|
    (marksKept_increaseBalance run.lastOk).trans ?_
  rw [done, run.result_writes]
  exact MarksKept.refl _

theorem marksKept_processProposerSlashing {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    MarksKept state after :=
  marksKept_slashValidator (slashValidator_of_processProposerSlashing computed)

theorem marksKept_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    MarksKept state after :=
  foldlM_slashIfSlashable_rel MarksKept MarksKept.refl .trans
    (fun _ _ slashed => marksKept_slashValidator slashed)
    (foldlM_slashIfSlashable_of_processAttesterSlashing computed)

theorem marksKept_requestPartialWithdrawal {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    MarksKept state after := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at computed
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := computed
    obtain ⟨-, validators, -⟩ := computeExitEpochAndUpdateChurn_earliest churned
    exact MarksKept.of_data (by rw [validators])
  · cases computed
    exact MarksKept.refl _

private theorem marksKept_liftInitiateValidatorExit {index : ValidatorIndex}
    (computed : liftAccessor (initiateValidatorExit config state index) = .ok after) :
    MarksKept state after :=
  marksKept_initiateValidatorExit (liftAccessor_ok.mp computed)

/-- A withdrawal request keeps the marks. -/
theorem marksKept_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    MarksKept state after := by
  unfold processWithdrawalRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact MarksKept.refl _)
    | exact marksKept_requestPartialWithdrawal computed
    | exact marksKept_liftInitiateValidatorExit computed

private theorem marksKept_processDepositRequest {electra : .pectra ≤ fork}
    {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    MarksKept state after := by
  obtain ⟨_, _, _, rfl⟩ := processDepositRequest_fields computed
  exact MarksKept.of_data

theorem marksKept_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    MarksKept state after := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, source, _, _, accepted, queued⟩
  · exact MarksKept.refl _
  · rcases switchToCompoundingValidator_run_or_credentials switched with
        ⟨run, rfl⟩ | ⟨rv, rc, rRead, rWrite⟩
    case inr => exact MarksKept.setValidator rRead rWrite rfl rfl
    obtain ⟨_, queued⟩ := queueExcessActiveBalance_writes run.queuedOk
    have queuedStep : MarksKept run.switched run.queued := by
      rw [queued]
      exact MarksKept.of_data
    exact (MarksKept.setValidator run.validatorOk run.switchedOk rfl rfl).trans queuedStep
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    exact (MarksKept.of_data : MarksKept state run.churn.result.1).trans <|
      (MarksKept.setValidator (state := run.churn.result.1) (old := source)
        (getValidator_eq_ok_iff.mpr (by exact accepted.sourceAt)) run.writtenOk
        rfl rfl).trans MarksKept.of_data

private theorem marksKept_processBuilderDepositRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    MarksKept state after := by
  unfold processBuilderDepositRequest addBuilderToRegistry at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact MarksKept.of_data)

private theorem marksKept_processBuilderExitRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    MarksKept state after := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, _, _, _, _, exited⟩
  · exact MarksKept.refl _
  · simp only [initiateBuilderExit, bind_ok_iff] at exited
    obtain ⟨_, _, _, _, set⟩ := exited
    obtain ⟨_, rfl⟩ := setBuilder_ok set
    exact MarksKept.of_data

private theorem marksKept_processValidatorPreregistrationRequest {pq : .pq ≤ fork}
    {request : ValidatorPreregistrationRequest}
    (computed : processValidatorPreregistrationRequest state pq request = .ok after) :
    MarksKept state after := by
  unfold processValidatorPreregistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact MarksKept.of_data)

/-- A PQ voluntary exit request keeps the marks. -/
theorem marksKept_processVoluntaryExitRequest {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    MarksKept state after := by
  unfold processVoluntaryExitRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact MarksKept.refl _)
    | exact marksKept_liftInitiateValidatorExit computed

private theorem marksKept_processValidatorPqRegistrationRequest {heze : .hegota ≤ fork}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after) :
    MarksKept state after := by
  unfold processValidatorPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact MarksKept.of_data)

private theorem marksKept_processBuilderPqRegistrationRequest {heze : .hegota ≤ fork}
    {request : BuilderPQRegistrationRequest}
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after) :
    MarksKept state after := by
  unfold processBuilderPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact MarksKept.of_data)

/-- Before PQ, the parent requests keep the marks. -/
private theorem marksKept_processParentRequests_of_lt_pq (before : fork < .pq)
    {gloas : .glamsterdam ≤ fork} {requests : ExecutionRequests preset fork}
    (computed : processParentRequests config checks state gloas requests = .ok after) :
    MarksKept state after := by
  unfold processParentRequests at computed
  simp only [bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, depositsOk, _, withdrawalsOk, _, consolidationsOk, _, buildersOk, _, exitsOk,
    computed⟩ := computed
  refine (MarksKept.foldlM (fun _ _ _ ok => marksKept_processDepositRequest ok) depositsOk).trans <|
    (MarksKept.foldlM (fun _ _ _ ok => marksKept_processWithdrawalRequest ok)
      withdrawalsOk).trans <|
    (MarksKept.foldlM (fun _ _ _ ok => marksKept_processConsolidationRequest ok)
      consolidationsOk).trans <|
    (MarksKept.foldlM (fun _ _ _ ok => marksKept_processBuilderDepositRequest ok)
      buildersOk).trans <|
    (MarksKept.foldlM (fun _ _ _ ok => marksKept_processBuilderExitRequest ok) exitsOk).trans ?_
  split at computed
  · rename_i pq
    exact absurd pq (Nat.not_le_of_lt before)
  · unfold processParentPqRegistrations at computed
    split at computed
    · simp only [bind_ok_iff, ← Array.foldlM_toList] at computed
      obtain ⟨_, validatorsOk, buildersOk⟩ := computed
      exact (MarksKept.foldlM (fun _ _ _ ok => marksKept_processValidatorPqRegistrationRequest ok)
        validatorsOk).trans
        (MarksKept.foldlM (fun _ _ _ ok => marksKept_processBuilderPqRegistrationRequest ok)
          buildersOk)
    · cases computed
      exact MarksKept.refl _

/-- Before PQ, the parent execution payload keeps the marks.

From PQ a late registration writes an eligibility epoch.

`marksKeptExcept_lateRegistrations` names that exception. -/
theorem marksKept_processParentExecutionPayload_of_lt_pq (before : fork < .pq)
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    MarksKept state after := by
  rcases processParentExecutionPayload_cases computed with rfl | applied
  · exact MarksKept.refl _
  obtain ⟨settled, _, _, paid, ran, -, rfl⟩ := applyParentExecutionPayload_writes applied
  have settledStep : MarksKept state settled := by
    rw [settleParentPayment_eq paid]
    exact MarksKept.of_data
  exact settledStep.trans
    ((marksKept_processParentRequests_of_lt_pq before ran).trans MarksKept.of_data)

/-- From PQ, the preregistrations keep the marks. -/
theorem marksKept_preregistrations {pq : .pq ≤ fork}
    {requests : List ValidatorPreregistrationRequest} {registered preregistered :
      BeaconState preset fork}
    (computed : requests.foldlM (processValidatorPreregistrationRequest · pq ·) registered =
      .ok preregistered) : MarksKept registered preregistered :=
  MarksKept.foldlM (fun _ _ _ ok => marksKept_processValidatorPreregistrationRequest ok) computed

/-- The block header keeps the marks. -/
theorem marksKept_processBlockHeader {block : BeaconBlock preset fork}
    (computed : processBlockHeader state block = .ok after) : MarksKept state after := by
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq computed
  exact MarksKept.of_data

/-- The RANDAO mix keeps the marks. -/
theorem marksKept_processRandao {body : BeaconBlockBody preset fork}
    (computed : processRandao config checks state body = .ok after) : MarksKept state after := by
  obtain ⟨_, rfl⟩ := processRandao_eq computed
  exact MarksKept.of_data

/-- The Eth1 data vote keeps the marks. -/
theorem marksKept_processEth1Data {before : fork < .hegota}
    {body : BeaconBlockBody preset fork}
    (computed : processEth1Data before state body = .ok after) : MarksKept state after := by
  obtain ⟨_, _, rest⟩ := processEth1Data_eq computed
  rw [← rest]
  exact MarksKept.of_data

theorem marksKept_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    MarksKept state after :=
  MarksKept.of_data (by
    -- The flags and the proposer reward leave the registry alone, and so does a payment.
    by_cases altair : Fork.altair ≤ fork
    · rw [processAttestation_of_altair altair] at computed
      obtain ⟨_, _, _, raised, raisedOk, written⟩ := processAttestationAltair_writes computed
      obtain ⟨_, set⟩ := increaseBalance_ok raisedOk
      obtain ⟨_, rfl⟩ := setBalance_ok set
      rw [written]
      unfold setEpochParticipation
      split <;> rfl
    · obtain ⟨_, -, -, -, -, recorded, -⟩ :=
        processAttestation_records (Nat.lt_of_not_le altair) computed
      have kept := recordPendingAttestation_ok recorded
      split at kept <;>
      · obtain ⟨_, rest⟩ := kept
        rw [← rest])

/-- A voluntary exit keeps the marks. -/
theorem marksKept_processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    MarksKept state after :=
  marksKept_initiateValidatorExit (processVoluntaryExit_initiates computed)

/-- A BLS credential change keeps the marks. -/
theorem marksKept_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    MarksKept state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok computed
  exact MarksKept.setValidator run.validatorOk run.nextOk rfl rfl

private theorem marksKept_addValidatorToRegistry {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount = .ok after) :
    MarksKept state after :=
  MarksKept.push (addValidatorToRegistry_validators_eq_push computed)

/-- A deposit keeps the marks of the validators it had. -/
theorem marksKept_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    MarksKept state after := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  refine (MarksKept.of_data (state := state)
    (after := { state with eth1DepositIndex := fun _ => next })).trans ?_
  unfold applyDeposit at applied
  split at applied
  · unfold applyDepositElectra at applied
    split at applied
    · simp only [bind_ok_iff] at applied
      obtain ⟨_, _, applied⟩ := applied
      split at applied
      · simp only [bind_ok_iff, liftAccessor_ok] at applied
        obtain ⟨_, added, pushed⟩ := applied
        obtain ⟨_, rfl⟩ := addPendingDeposit_eq pushed
        exact (marksKept_addValidatorToRegistry added).trans MarksKept.of_data
      · cases applied
        exact MarksKept.refl _
    · obtain ⟨_, rfl⟩ := addPendingDeposit_eq (liftAccessor_ok.mp applied)
      exact MarksKept.of_data
  · rcases applyPendingDeposit_cases applied with rfl | ⟨_, raised⟩ |
      ⟨-, _, added, rfl | ⟨_, _, -, rfl⟩⟩
    · exact MarksKept.refl _
    · exact marksKept_increaseBalance raised
    · exact marksKept_addValidatorToRegistry added
    -- From PQ the new validator may then register its PQ data, which no mark reads.
    · exact (marksKept_addValidatorToRegistry added).trans MarksKept.of_data

/-- The execution requests of a block keep the marks. -/
theorem marksKept_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    MarksKept state after := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, depositsOk, _, withdrawalsOk, consolidationsOk⟩ := computed
  exact (MarksKept.foldlM (fun _ _ _ ok => marksKept_processDepositRequest ok) depositsOk).trans <|
    (MarksKept.foldlM (fun _ _ _ ok => marksKept_processWithdrawalRequest ok)
      withdrawalsOk).trans <|
    MarksKept.foldlM (fun _ _ _ ok => marksKept_processConsolidationRequest ok) consolidationsOk

theorem marksKept_processOperations {body : BeaconBlockBody preset fork}
    {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    MarksKept state after := by
  unfold processOperations at computed
  split at computed
  · obtain ⟨run, rfl⟩ := processOperationsGloas_steps computed
    rw [run.result_eq_changed]
    exact (MarksKept.foldlM (fun _ _ _ ok => marksKept_processProposerSlashing ok)
      run.proposerSlashedOk).trans <|
      (MarksKept.foldlM (fun _ _ _ ok => marksKept_processAttesterSlashing ok)
        run.attesterSlashedOk).trans <|
      (MarksKept.foldlM (fun _ _ _ ok => marksKept_processAttestation ok)
        run.attestedOk).trans <|
      (MarksKept.foldlM (fun _ _ _ ok => marksKept_processVoluntaryExit ok)
        run.exitedOk).trans <|
      MarksKept.foldlM (fun _ _ _ ok => marksKept_processBlsToExecutionChange ok) run.changedOk
  simp only [bind_ok_iff, ensure_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, _, _, _, _, proposersOk, _, attestersOk, _, attestedOk, _, depositedOk, exited,
    exitsOk, changed, changesOk, requestsOk⟩ := computed
  have changes : MarksKept exited changed := by
    unfold processBlsToExecutionChanges at changesOk
    split at changesOk
    · rw [← Array.foldlM_toList] at changesOk
      exact MarksKept.foldlM (fun _ _ _ ok => marksKept_processBlsToExecutionChange ok) changesOk
    · simp only [pure, Except.pure, Except.ok.injEq] at changesOk
      exact changesOk ▸ MarksKept.refl _
  have requests : MarksKept changed after := by
    split at requestsOk
    · exact marksKept_processExecutionRequests requestsOk
    · simp only [pure, Except.pure, Except.ok.injEq] at requestsOk
      exact requestsOk ▸ MarksKept.refl _
  exact (MarksKept.foldlM (fun _ _ _ ok => marksKept_processProposerSlashing ok)
    proposersOk).trans <|
    (MarksKept.foldlM (fun _ _ _ ok => marksKept_processAttesterSlashing ok) attestersOk).trans <|
    (MarksKept.foldlM (fun _ _ _ ok => marksKept_processAttestation ok) attestedOk).trans <|
    (MarksKept.foldlM (fun _ _ _ ok => marksKept_processDeposit ok) depositedOk).trans <|
    (MarksKept.foldlM (fun _ _ _ ok => marksKept_processVoluntaryExit ok) exitsOk).trans <|
    changes.trans requests

end EthLib.Consensus
