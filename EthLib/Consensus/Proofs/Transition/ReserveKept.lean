module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Consensus.Proofs.Transition.Totality.Reserve

/-!
# Proofs: a block keeps the reserve of its epoch

A block keeps, at each old index, membership in the reserve of its epoch and the effective balance.

So a run inside one epoch keeps the reserve total and the base reward total.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-! ## The exit shape of one validator -/

/-- What a step of a block does to one validator, read at the epoch `E` of the block. -/
private structure ExitShape (E : Epoch) (v w : Validator) : Prop where
  -- The activation epoch stays.
  activation : w.activationEpoch = v.activationEpoch
  -- An activated validator keeps whether its exit is after `E`.
  activated : v.activationEpoch ≤ E → (E < w.exitEpoch ↔ E < v.exitEpoch)

private theorem ExitShape.refl (E : Epoch) (v : Validator) : ExitShape E v v :=
  ⟨rfl, fun _ => Iff.rfl⟩

private theorem ExitShape.trans {E : Epoch} {a b c : Validator} (one : ExitShape E a b)
    (two : ExitShape E b c) : ExitShape E a c where
  activation := two.activation.trans one.activation
  activated le := (two.activated (one.activation ▸ le)).trans (one.activated le)

/-- The exit shape keeps whether the validator is active at the epoch. -/
private theorem ExitShape.active {E : Epoch} {v w : Validator} (shape : ExitShape E v w) :
    isActiveValidator w E = isActiveValidator v E := by
  unfold isActiveValidator
  rw [shape.activation]
  by_cases started : v.activationEpoch ≤ E
  · simp only [started, decide_true, Bool.true_and, shape.activated started]
  · simp only [started, decide_false, Bool.false_and]

/-! ## Steps of a block -/

/-- A step of a block keeps the slot, grows the registry and keeps the exit shape at its epoch. -/
private structure ReserveStep (state after : BeaconState preset fork) : Prop where
  slot : after.slot = state.slot
  size : state.validators.data.size ≤ after.validators.data.size
  /-- From PQ no step appends a validator: only deposits do, which end at Hegota. -/
  kept : .pq ≤ fork → after.validators.data.size = state.validators.data.size
  shape : ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
    ∃ w, after.validators.data[i]? = some w ∧ ExitShape (getCurrentEpoch state) v w

private theorem ReserveStep.refl (state : BeaconState preset fork) : ReserveStep state state :=
  ⟨rfl, Nat.le_refl _, fun _ => rfl, fun _ v found => ⟨v, found, ExitShape.refl _ v⟩⟩

private theorem ReserveStep.trans {first second third : BeaconState preset fork}
    (one : ReserveStep first second) (two : ReserveStep second third) :
    ReserveStep first third where
  slot := two.slot.trans one.slot
  size := Nat.le_trans one.size two.size
  kept pq := (two.kept pq).trans (one.kept pq)
  shape i v found := by
    obtain ⟨m, middle, shape⟩ := one.shape i v found
    obtain ⟨w, read, shape'⟩ := two.shape i m middle
    have epoch : getCurrentEpoch second = getCurrentEpoch first := by
      simp only [getCurrentEpoch, one.slot]
    rw [epoch] at shape'
    exact ⟨w, read, shape.trans shape'⟩

private theorem ReserveStep.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s x s', step s x = .ok s' → ReserveStep s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : ReserveStep state after :=
  foldlM_ok_invariant (ReserveStep state) (fun _ _ _ before ok => before.trans (keeps _ _ _ ok))
    (ReserveStep.refl state) computed

private theorem ReserveStep.of_data (same : after.validators.data = state.validators.data)
    (slot : after.slot = state.slot) : ReserveStep state after :=
  ⟨slot, by rw [same], fun _ => by rw [same],
    fun _ v found => ⟨v, by rw [same]; exact found, ExitShape.refl _ v⟩⟩

/-- A step that appends one validator before PQ keeps every old one. -/
private theorem ReserveStep.push {validator : Validator} (early : ¬ .pq ≤ fork)
    (added : after.validators.data = state.validators.data.push validator)
    (slot : after.slot = state.slot) : ReserveStep state after := by
  refine ⟨slot, by rw [added, Array.size_push]; omega, fun pq => absurd pq early,
    fun i v found => ⟨v, ?_, ExitShape.refl _ v⟩⟩
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  rw [added, Array.getElem?_push_lt inside, ← Array.getElem?_eq_getElem inside]
  exact found

/-- A write of one validator with its exit shape. -/
private theorem ReserveStep.setValidator {index : ValidatorIndex} {old validator : Validator}
    (found : getValidator state index = .ok old)
    (set : state.setValidator index validator = .ok after)
    (shape : ExitShape (getCurrentEpoch state) old validator) : ReserveStep state after := by
  have read : state.validators.data[index.toNat]? = some old := getValidator_eq_ok_iff.mp found
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  refine ⟨rfl, by simp [BeaconState.putValidator], fun _ => by simp [BeaconState.putValidator],
    fun i v found' => ?_⟩
  by_cases same : i = index.toNat
  · subst same
    rw [read, Option.some.injEq] at found'
    subst found'
    exact ⟨validator, by simp [BeaconState.putValidator], shape⟩
  · exact ⟨v, by simpa [BeaconState.putValidator, Ne.symm same] using found',
      ExitShape.refl _ v⟩

/-- An exit or a later withdrawable epoch of an activated validator, after the epoch. -/
private theorem ExitShape.activatedWrite {E : Epoch} {old validator : Validator}
    (activation : validator.activationEpoch = old.activationEpoch)
    (later : E < validator.exitEpoch ↔ E < old.exitEpoch) : ExitShape E old validator :=
  ⟨activation, fun _ => later⟩

/-- An epoch below another one is below the far future, the largest epoch. -/
private theorem lt_far_of_lt {a b : Epoch} (lt : a < b) : a < FAR_FUTURE_EPOCH := by
  have bound := b.toNat_lt
  have farNat : (FAR_FUTURE_EPOCH : Epoch).toNat = 2 ^ 64 - 1 := rfl
  have less := UInt64.lt_iff_toNat_lt.mp lt
  exact UInt64.lt_iff_toNat_lt.mpr (by rw [farNat]; change b.toNat < 2 ^ 64 at bound; omega)

/-- The exit of a validator sets an exit epoch after the current one, from the far future. -/
private theorem reserveStep_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) :
    ReserveStep state after := by
  obtain ⟨old, read, ⟨_, rfl⟩ | ⟨far, queued, exitEpoch, withdrawable, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact ReserveStep.refl _
  have same := (exitQueue_validators_removed queue).1
  have slot := (frame_exitQueue queue).slot
  have epoch : getCurrentEpoch queued = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  have late := exitQueue_lt_removed queue
  have lt : getCurrentEpoch state < exitEpoch := UInt64.lt_iff_toNat_lt.mpr (by omega)
  refine (ReserveStep.of_data (state := state)
    (after := removeValidatorPqRegistration state index) rfl rfl).trans <|
    (ReserveStep.of_data (after := queued) (by rw [same]) slot).trans (ReserveStep.setValidator
      ((getValidator_of_validators_eq same index).trans read) set ?_)
  rw [epoch]
  refine ExitShape.activatedWrite rfl ⟨fun _ => ?_, fun _ => lt⟩
  rw [far]
  exact lt_far_of_lt lt

/-- Slashing a validator starts its exit and moves its withdrawable epoch. -/
private theorem reserveStep_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    ReserveStep state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  have exited := reserveStep_initiateValidatorExit run.exitedOk
  refine exited.trans <| (ReserveStep.setValidator run.validatorOk run.markedOk
    (ExitShape.activatedWrite rfl Iff.rfl)).trans <|
    (ReserveStep.of_data (state := run.marked)
      (after := { run.marked with slashings := run.slashings }) rfl rfl).trans ?_
  have lowered := run.loweredOk
  have raised := run.raisedOk
  have last := run.lastOk
  refine (ReserveStep.of_data (congrArg (·.data) (decreaseBalance_validators lowered))
    (frame_decreaseBalance lowered).slot).trans <|
    (ReserveStep.of_data (congrArg (·.data) (increaseBalance_validators raised))
      (frame_increaseBalance raised).slot).trans <|
    (ReserveStep.of_data (congrArg (·.data) (increaseBalance_validators last))
      (frame_increaseBalance last).slot).trans ?_
  rw [done, run.result_writes]
  exact ReserveStep.of_data rfl rfl

/-- A partial withdrawal writes the churn and the queue, and keeps the registry. -/
private theorem reserveStep_requestPartialWithdrawal {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    ReserveStep state after := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at computed
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := computed
    obtain ⟨-, validators, -⟩ := computeExitEpochAndUpdateChurn_earliest churned
    exact ReserveStep.of_data (by simp only [validators])
      (frame_computeExitEpochAndUpdateChurn churned).slot
  · cases computed
    exact ReserveStep.refl _

private theorem reserveStep_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    ReserveStep state after := by
  rcases withdrawalRequest_cases computed with rfl | ⟨_, _, -, exited⟩ |
    ⟨_, _, _, _, withdrawn⟩
  · exact ReserveStep.refl _
  · exact reserveStep_initiateValidatorExit exited
  · exact reserveStep_requestPartialWithdrawal withdrawn

private theorem reserveStep_switchToCompoundingValidator {electra : .pectra ≤ fork}
    {index : ValidatorIndex}
    (computed : switchToCompoundingValidator state electra index = .ok after) :
    ReserveStep state after := by
  rcases switchToCompoundingValidator_run_or_credentials computed with
      ⟨run, rfl⟩ | ⟨rv, rc, rRead, rWrite⟩
  case inr => exact ReserveStep.setValidator rRead rWrite ⟨rfl, fun _ => Iff.rfl⟩
  refine (ReserveStep.setValidator run.validatorOk run.switchedOk
    ⟨rfl, fun _ => Iff.rfl⟩).trans ?_
  obtain ⟨_, queued⟩ := queueExcessActiveBalance_writes run.queuedOk
  show ReserveStep run.switched run.queued
  rw [queued]
  exact ReserveStep.of_data rfl rfl

private theorem reserveStep_queueConsolidation {electra : .pectra ≤ fork}
    {sourceIndex : ValidatorIndex} {source : Validator} {targetIndex : ValidatorIndex}
    (found : state.validators.data[sourceIndex.toNat]? = some source)
    (far : source.exitEpoch = FAR_FUTURE_EPOCH)
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    ReserveStep state after := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  have first := (computeConsolidationEpochAndUpdateChurn_first run.churned).1
  have lt : getCurrentEpoch state < run.churn.epoch := UInt64.lt_iff_toNat_lt.mpr (by omega)
  refine (ReserveStep.of_data (state := state) (after := run.churn.result.1) rfl rfl).trans <|
    (ReserveStep.setValidator (state := run.churn.result.1) (old := source)
      (by exact getValidator_eq_ok_iff.mpr found) run.writtenOk ?_).trans
      (ReserveStep.of_data rfl rfl)
  exact ExitShape.activatedWrite rfl
    ⟨fun _ => by rw [far]; exact lt_far_of_lt lt, fun _ => lt⟩

private theorem reserveStep_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    ReserveStep state after := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, accepted, queued⟩
  · exact ReserveStep.refl _
  · exact reserveStep_switchToCompoundingValidator switched
  · exact reserveStep_queueConsolidation accepted.sourceAt accepted.sourceStays queued

private theorem reserveStep_addValidatorToRegistry (early : ¬ .pq ≤ fork)
    {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount = .ok after) :
    ReserveStep state after :=
  ReserveStep.push early (addValidatorToRegistry_validators_eq_push computed)
    (addValidatorToRegistry_slot computed)

private theorem reserveStep_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : ReserveStep state after :=
  ReserveStep.of_data (congrArg (·.data) (increaseBalance_validators computed))
    (frame_increaseBalance computed).slot

private theorem reserveStep_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : ReserveStep state after :=
  ReserveStep.of_data (congrArg (·.data) (decreaseBalance_validators computed))
    (frame_decreaseBalance computed).slot

private theorem reserveStep_applyPendingDeposit (early : ¬ .pq ≤ fork) {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    ReserveStep state after := by
  rcases applyPendingDeposit_cases_of_lt_pq (Nat.lt_of_not_le early) computed with
    rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact ReserveStep.refl _
  · exact reserveStep_increaseBalance raised
  · exact reserveStep_addValidatorToRegistry early added

private theorem reserveStep_applyDepositElectra (early : ¬ .pq ≤ fork) {electra : .pectra ≤ fork}
    {pubkey : Cryptography.Bls.BLSPubkey} {withdrawalCredentials : Bytes32} {amount : Gwei}
    {signature : Cryptography.Bls.BLSSignature}
    (computed : applyDepositElectra config checks state electra pubkey withdrawalCredentials
      amount signature = .ok after) :
    ReserveStep state after := by
  unfold applyDepositElectra at computed
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨_, added, pushed⟩ := computed
      obtain ⟨_, rfl⟩ := addPendingDeposit_eq pushed
      exact (reserveStep_addValidatorToRegistry early added).trans (ReserveStep.of_data rfl rfl)
    · cases computed
      exact ReserveStep.refl _
  · obtain ⟨_, rfl⟩ := addPendingDeposit_eq (liftAccessor_ok.mp computed)
    exact ReserveStep.of_data rfl rfl

private theorem reserveStep_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    ReserveStep state after := by
  -- Deposits from the deposit contract end at Hegota, before PQ.
  have early : ¬ .pq ≤ fork := fun pq => absurd (Nat.lt_of_le_of_lt pq before) (by decide)
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  refine (ReserveStep.of_data (state := state)
    (after := { state with eth1DepositIndex := fun _ => next }) rfl rfl).trans ?_
  unfold applyDeposit at applied
  split at applied
  · exact reserveStep_applyDepositElectra early applied
  · exact reserveStep_applyPendingDeposit early applied

private theorem reserveStep_processDepositRequest {electra : .pectra ≤ fork}
    {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    ReserveStep state after :=
  ReserveStep.of_data (congrArg (·.data) (processDepositRequest_registry_balances computed).1)
    (frame_processDepositRequest computed).slot

/-- From PQ, an exit request keyed by a registered PQ key. -/
private theorem reserveStep_processVoluntaryExitRequest {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    ReserveStep state after := by
  unfold processVoluntaryExitRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals try first
    | (cases computed; done)
    | (cases computed; exact ReserveStep.refl _)
  -- An exit of a validator that may request it.
  exact reserveStep_initiateValidatorExit (liftAccessor_ok.mp computed)

private theorem reserveStep_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    ReserveStep state after := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, deposits, _, withdrawals, consolidations⟩ := computed
  exact (ReserveStep.foldlM (fun _ _ _ ok => reserveStep_processDepositRequest ok)
    deposits).trans <|
    (ReserveStep.foldlM (fun _ _ _ ok => reserveStep_processWithdrawalRequest ok)
      withdrawals).trans
      (ReserveStep.foldlM (fun _ _ _ ok => reserveStep_processConsolidationRequest ok)
        consolidations)

private theorem reserveStep_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    ReserveStep state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok computed
  exact ReserveStep.setValidator run.validatorOk run.nextOk
    ⟨rfl, fun _ => Iff.rfl⟩

private theorem reserveStep_processProposerSlashing {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    ReserveStep state after := by
  exact reserveStep_slashValidator (slashValidator_of_processProposerSlashing computed)

private theorem reserveStep_slashIfSlashable {step next : BeaconState preset fork × Bool}
    {index : ValidatorIndex} (computed : slashIfSlashable config step index = .ok next) :
    ReserveStep step.1 next.1 := by
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps computed
  exact run.result_of slashedAny (ReserveStep.refl _) fun _ slashable slashed =>
    reserveStep_slashValidator slashed

private theorem reserveStep_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    ReserveStep state after := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  exact foldlM_ok_invariant (fun step => ReserveStep state step.1)
    (fun _ _ _ before ok => before.trans (reserveStep_slashIfSlashable ok))
    (show ReserveStep state (state, false).1 from ReserveStep.refl state) folded

private theorem reserveStep_processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    ReserveStep state after := by
  unfold processVoluntaryExit at computed
  simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok, liftSsz_ok] at computed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, exited⟩ := computed
  exact reserveStep_initiateValidatorExit exited

/-- From PQ, a late registration writes one eligibility epoch in place and appends a registration.

It keeps the slot, the registry size and every exit shape. -/
private theorem reserveStep_lateRegistration {pq : .pq ≤ fork}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequestPq state pq request = .ok after) :
    ReserveStep state after := by
  rcases processValidatorPqRegistrationRequestPq_eq computed with rfl |
    ⟨position, inside, index, eligibility, -, -, -, rfl⟩
  · exact .refl _
  refine ⟨rfl, by simp [writeLateRegistration, BeaconState.putValidator],
    fun _ => by simp [writeLateRegistration, BeaconState.putValidator], fun i v found => ?_⟩
  by_cases same : i = position
  · subst same
    rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at found
    subst found
    exact ⟨{ state.validators.data[i] with activationEligibilityEpoch := eligibility },
      by simp [writeLateRegistration, BeaconState.putValidator], rfl, fun _ => Iff.rfl⟩
  · exact ⟨v, by simpa [writeLateRegistration, BeaconState.putValidator, Ne.symm same] using found,
      ExitShape.refl _ v⟩

/-- The steps of a block before its operations keep the slot and the exit shape of each validator.
-/
private theorem reserveStep_operationsInput {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {input : BeaconState preset fork}
    (started : OperationsInput config checks engine state block input) :
    ReserveStep state input := by
  have keep {a b : BeaconState preset fork} (frame : BlockFrame a b)
      (same : b.validators = a.validators) : ReserveStep a b :=
    ReserveStep.of_data (congrArg (·.data) same) frame.slot
  exact OperationsInput.step_of ReserveStep ReserveStep.refl (fun one two => one.trans two)
      (fun _ paid => processParentExecutionPayload_step_of ReserveStep ReserveStep.refl
        (fun one two => one.trans two) keep reserveStep_processWithdrawalRequest
        reserveStep_processConsolidationRequest reserveStep_processVoluntaryExitRequest
        reserveStep_lateRegistration paid)
      (fun headed => by
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
        exact ReserveStep.of_data rfl rfl)
      (fun _ executed => ReserveStep.of_data
        (congrArg (·.data) (processBlockExecution_validators executed))
        (frame_processBlockExecution executed).slot)
      (fun revealed => by
        obtain ⟨_, rfl⟩ := processRandao_eq revealed
        exact ReserveStep.of_data rfl rfl)
      (fun _ voted => by
        obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
        exact ReserveStep.of_data (by rw [← rest]) (by rw [← rest]))
      started

/-- A block keeps the slot and gives each old validator its exit shape at the epoch of the block.
-/
private theorem reserveStep_processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ReserveStep state after := by
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput computed
  have head := reserveStep_operationsInput started
  obtain ⟨_, _, _, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds_of ReserveStep ReserveStep.refl (fun one two => one.trans two)
      reserveStep_processDeposit reserveStep_processVoluntaryExit
      reserveStep_processBlsToExecutionChange reserveStep_processExecutionRequests operated
  have tail : ReserveStep last after := by
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact ReserveStep.of_data rfl rfl
    · cases synced
      exact ReserveStep.refl _
  exact head.trans <|
    (ReserveStep.foldlM (fun _ _ _ ok => reserveStep_processProposerSlashing ok)
      proposersOk).trans <|
    (ReserveStep.foldlM (fun _ _ _ ok => reserveStep_processAttesterSlashing ok)
      slashingsOk).trans <|
    (ReserveStep.foldlM (fun _ _ _ ok => ReserveStep.of_data
      (congrArg (·.data) (processAttestation_registry ok).1) (frame_processAttestation ok).slot)
      attestedOk).trans <| rest.trans tail

/-! ## A block keeps the reserve of its epoch -/

/-- A block keeps each old index active or not at its epoch, at every fork.

It also keeps the effective balance of the index.

From PQ the reserve reads only these and the attester records, which a block keeps. -/
theorem reserveKept_processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
      ∃ w, after.validators.data[i]? = some w ∧
        isActiveValidator w (getCurrentEpoch state) =
          isActiveValidator v (getCurrentEpoch state) ∧
        w.effectiveBalance = v.effectiveBalance := by
  intro i v found
  obtain ⟨w, read, shape⟩ := (reserveStep_processBlock computed).shape i v found
  refine ⟨w, read, shape.active, ?_⟩
  have kept := effectiveKept_processBlock computed i (Array.getElem?_eq_some_iff.mp found).1
  simp only [effectiveAt, read, found, Option.map_some, Option.getD_some] at kept
  exact UInt64.toNat_inj.mp kept

/-! ## A run inside one epoch keeps the reserve total -/

/-- Two states of a fork with the same totals read the same base reward total, errors included.

They share the active total, and from PQ the reserve total. -/
theorem getBaseRewardTotal_eq_of_totals {other : BeaconState preset fork}
    (active : getTotalActiveBalance other = getTotalActiveBalance state)
    (reserve : .pq ≤ fork → getTotalReserveBalance other = getTotalReserveBalance state) :
    getBaseRewardTotal config other = getBaseRewardTotal config state := by
  unfold getBaseRewardTotal
  rw [active]
  split
  · rename_i pq
    rw [reserve pq]
  · rfl

/-- What the reserve reads of one validator: whether it is active, and its effective balance. -/
private def reserveRead (E : Epoch) (v : Validator) : Bool × Gwei :=
  (isActiveValidator v E, v.effectiveBalance)

/-- The attester records of a state, empty before PQ. -/
private def recordsOf (x : ForkedBeaconState preset) : List AttesterRecord :=
  if pq : .pq ≤ x.fork then (x.state.attesterRecords pq).data.toList else []

/-- From PQ, two registries with the same reads and attester records give one reserve total.

They read the same at each index. -/
private theorem totalReserveBalance_congr {s t : BeaconState preset fork} (pq : .pq ≤ fork)
    (epoch : getCurrentEpoch t = getCurrentEpoch s)
    (records : (t.attesterRecords pq).data = (s.attesterRecords pq).data)
    (agree : ∀ k : Nat, (t.validators.data[k]?).map (reserveRead (getCurrentEpoch s)) =
      (s.validators.data[k]?).map (reserveRead (getCurrentEpoch s))) :
    getTotalReserveBalance t = getTotalReserveBalance s := by
  -- The registries have one size.
  have size : t.validators.data.size = s.validators.data.size := by
    have none : ∀ k, t.validators.data[k]? = none ↔ s.validators.data[k]? = none := fun k => by
      have := agree k
      cases tk : t.validators.data[k]? <;> cases sk : s.validators.data[k]? <;> simp_all
    apply Nat.le_antisymm <;> apply Nat.le_of_not_lt <;> intro lt
    · have := (none s.validators.data.size).mpr (Array.getElem?_eq_none (Nat.le_refl _))
      rw [Array.getElem?_eq_none_iff] at this
      omega
    · have := (none t.validators.data.size).mp (Array.getElem?_eq_none (Nat.le_refl _))
      rw [Array.getElem?_eq_none_iff] at this
      omega
  -- Each index attests in both or in neither.
  have attesting : ∀ index : ValidatorIndex,
      isAttestingValidator t pq index (getCurrentEpoch s) =
        isAttestingValidator s pq index (getCurrentEpoch s) := by
    intro index
    have read := agree index.toNat
    unfold isAttestingValidator getAttesterRecord?
    rw [records]
    cases tk : t.validators.data[index.toNat]? <;> cases sk : s.validators.data[index.toNat]? <;>
      simp_all [reserveRead]
    cases (s.attesterRecords pq).data.find? (·.validatorIndex == index) <;> simp [read.1]
  -- So the active set is the same.
  have active : getActiveValidatorIndices t (getCurrentEpoch s) =
      getActiveValidatorIndices s (getCurrentEpoch s) := by
    simp only [getActiveValidatorIndices, pq, ↓reduceDIte, getAttesterIndices, records]
    rw [List.filter_congr fun index _ => attesting index]
  -- Each validator is active in both or in neither.
  have flags : t.validators.data.toList.map (isActiveValidator · (getCurrentEpoch s)) =
      s.validators.data.toList.map (isActiveValidator · (getCurrentEpoch s)) := by
    apply List.ext_getElem?
    intro k
    have := congrArg (Option.map Prod.fst) (agree k)
    simpa [Option.map_map, Function.comp_def, reserveRead] using this
  have indices : getReserveValidatorIndices t (getCurrentEpoch t) =
      getReserveValidatorIndices s (getCurrentEpoch s) := by
    have filtered {u : BeaconState preset fork} (marks : Array Bool) :
        u.validators.data.toList.zipIdx.filterMap (fun (validator, index) =>
          if isActiveValidator validator (getCurrentEpoch s) && !marks.getD index false then
            some index
          else none) =
        (u.validators.data.toList.map (isActiveValidator · (getCurrentEpoch s))).zipIdx.filterMap
          (fun (b, index) => if b && !marks.getD index false then some index else none) := by
      rw [List.zipIdx_map, List.filterMap_map]
      rfl
    rw [getReserveValidatorIndices_eq, getReserveValidatorIndices_eq]
    dsimp only
    rw [epoch, active, size, filtered, filtered (u := s), flags]
  unfold getTotalReserveBalance
  rw [indices]
  congr 1
  funext list
  congr 1
  funext sum index
  have := congrArg (Option.map Prod.snd) (agree index.toNat)
  simp only [Option.map_map, Function.comp_def, reserveRead] at this
  cases tk : t.validators.data[index.toNat]? <;> cases sk : s.validators.data[index.toNat]? <;>
    simp_all

/-- Two states read the same reserve at `E`: the same attester records, and at each index. -/
private def ReserveSame (E : Epoch) (x y : ForkedBeaconState preset) : Prop :=
  recordsOf y = recordsOf x ∧
    ∀ k : Nat, (y.state.validators.data[k]?).map (reserveRead E) =
      (x.state.validators.data[k]?).map (reserveRead E)

/-- From PQ a step that keeps the effective balances and the records reads the same reserve.

It keeps each index and appends none. -/
private theorem reserveSame_of_step (pq : .pq ≤ fork)
    (step : ReserveStep state after) (kept : EffectiveKept state after)
    (records : after.attesterRecords = state.attesterRecords) :
    ReserveSame (getCurrentEpoch state) ⟨fork, state⟩ ⟨fork, after⟩ := by
  refine ⟨by simp only [recordsOf, pq, ↓reduceDIte, records], fun k => ?_⟩
  cases found : state.validators.data[k]? with
  | some v =>
    obtain ⟨w, read, shape⟩ := step.shape k v found
    have effective := kept k (Array.getElem?_eq_some_iff.mp found).1
    simp only [effectiveAt, read, found, Option.map_some, Option.getD_some] at effective
    simp only [read, Option.map_some, reserveRead, shape.active, UInt64.toNat_inj.mp effective]
  | none =>
    have size := step.kept pq
    have outside : state.validators.data.size ≤ k := by
      simpa [Array.getElem?_eq_none_iff] using found
    simp only [Array.getElem?_eq_none (show after.validators.data.size ≤ k by omega),
      Option.map_none]

/-- From PQ a block reads the same reserve at its epoch. -/
private theorem reserveSame_processBlock (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ReserveSame (getCurrentEpoch state) ⟨fork, state⟩ ⟨fork, after⟩ :=
  reserveSame_of_step pq (reserveStep_processBlock computed) (effectiveKept_processBlock computed)
    (attesterRecords_processBlock computed)

/-- From PQ a block keeps the reserve total, errors included. -/
theorem getTotalReserveBalance_processBlock (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    getTotalReserveBalance after = getTotalReserveBalance state :=
  totalReserveBalance_congr pq
    (by simp only [getCurrentEpoch, (reserveStep_processBlock computed).slot])
    (congrArg (·.data) (congrFun (attesterRecords_processBlock computed) pq))
    (reserveSame_processBlock pq computed).2

/-- From PQ the steps of a block before its attestations keep the reserve total, errors included.

Those steps must keep the effective balances. -/
theorem getTotalReserveBalance_attestationsStart (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {input proposersDone first : BeaconState preset fork}
    (started : OperationsInput config checks engine state block input)
    (proposers : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    (slashings : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first)
    (kept : EffectiveKept state first) :
    getTotalReserveBalance first = getTotalReserveBalance state := by
  have step := (reserveStep_operationsInput started).trans <|
    (ReserveStep.foldlM (fun _ _ _ ok => reserveStep_processProposerSlashing ok) proposers).trans
      (ReserveStep.foldlM (fun _ _ _ ok => reserveStep_processAttesterSlashing ok) slashings)
  -- The operations input and both slashing folds keep the attester records.
  have records : first.attesterRecords = state.attesterRecords :=
    (foldlM_ok_invariant (fun u : BeaconState preset fork =>
        u.attesterRecords = proposersDone.attesterRecords)
      (fun _ _ _ before ok => (attesterRecords_processAttesterSlashing ok).trans before) rfl
      slashings).trans <|
    (foldlM_ok_invariant (fun u : BeaconState preset fork =>
        u.attesterRecords = input.attesterRecords)
      (fun _ _ _ before ok => (attesterRecords_processProposerSlashing ok).trans before) rfl
      proposers).trans (attesterRecords_operationsInput started)
  exact totalReserveBalance_congr pq (by simp only [getCurrentEpoch, step.slot])
    (congrArg (·.data) (congrFun records pq)) (reserveSame_of_step pq step kept records).2

/-- From PQ a step that keeps the effective balances and the records keeps the reserve total. -/
private theorem totalReserveBalance_of_step (pq : .pq ≤ fork) (step : ReserveStep state after)
    (kept : EffectiveKept state after) (records : after.attesterRecords = state.attesterRecords) :
    getTotalReserveBalance after = getTotalReserveBalance state :=
  totalReserveBalance_congr pq (by simp only [getCurrentEpoch, step.slot])
    (congrArg (·.data) (congrFun records pq)) (reserveSame_of_step pq step kept records).2

/-- From PQ a step that keeps the registry, the slot and the records keeps the reserve total. -/
theorem getTotalReserveBalance_of_data (pq : .pq ≤ fork)
    (validators : after.validators.data = state.validators.data) (slot : after.slot = state.slot)
    (records : after.attesterRecords = state.attesterRecords) :
    getTotalReserveBalance after = getTotalReserveBalance state :=
  totalReserveBalance_of_step pq (ReserveStep.of_data validators slot)
    (effectiveKept_data validators) records

/-- From PQ a state with the same registry and records in the same epoch has the same reserve
total. -/
theorem getTotalReserveBalance_of_epoch (pq : .pq ≤ fork)
    (validators : after.validators.data = state.validators.data)
    (epoch : getCurrentEpoch after = getCurrentEpoch state)
    (records : after.attesterRecords = state.attesterRecords) :
    getTotalReserveBalance after = getTotalReserveBalance state :=
  totalReserveBalance_congr pq epoch (congrArg (·.data) (congrFun records pq))
    (fun k => by rw [validators])

/-- From PQ the steps of a block before its operations keep the reserve total, errors included.

Those steps must keep the effective balances. -/
theorem getTotalReserveBalance_operationsInput (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {input : BeaconState preset fork}
    (started : OperationsInput config checks engine state block input)
    (kept : EffectiveKept state input) :
    getTotalReserveBalance input = getTotalReserveBalance state :=
  totalReserveBalance_of_step pq (reserveStep_operationsInput started) kept
    (attesterRecords_operationsInput started)

/-- From PQ a proposer slashing keeps the reserve total, when it keeps the effective balances. -/
theorem getTotalReserveBalance_processProposerSlashing (pq : .pq ≤ fork)
    {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after)
    (kept : EffectiveKept state after) :
    getTotalReserveBalance after = getTotalReserveBalance state :=
  totalReserveBalance_of_step pq (reserveStep_processProposerSlashing computed) kept
    (attesterRecords_processProposerSlashing computed)

/-- From PQ an attester slashing keeps the reserve total, when it keeps the effective balances. -/
theorem getTotalReserveBalance_processAttesterSlashing (pq : .pq ≤ fork)
    {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after)
    (kept : EffectiveKept state after) :
    getTotalReserveBalance after = getTotalReserveBalance state :=
  totalReserveBalance_of_step pq (reserveStep_processAttesterSlashing computed) kept
    (attesterRecords_processAttesterSlashing computed)

/-- From PQ a voluntary exit keeps the reserve total, when it keeps the effective balances. -/
theorem getTotalReserveBalance_processVoluntaryExit (pq : .pq ≤ fork)
    {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after)
    (kept : EffectiveKept state after) :
    getTotalReserveBalance after = getTotalReserveBalance state :=
  totalReserveBalance_of_step pq (reserveStep_processVoluntaryExit computed) kept
    (attesterRecords_processVoluntaryExit computed)

/-- From PQ a change of credentials keeps the reserve total, when it keeps the effective balances.
-/
theorem getTotalReserveBalance_processBlsToExecutionChange (pq : .pq ≤ fork)
    {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after)
    (kept : EffectiveKept state after) :
    getTotalReserveBalance after = getTotalReserveBalance state :=
  totalReserveBalance_of_step pq (reserveStep_processBlsToExecutionChange computed) kept
    (attesterRecords_processBlsToExecutionChange computed)

/-- Within one epoch, a run keeps its fork, and from PQ reads the same reserve. -/
private theorem Run.reserveSame_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    y.fork = x.fork ∧ (.pq ≤ x.fork → ReserveSame (getCurrentEpoch x.state) x y) := by
  refine Run.induction_of_same_epoch (fun z _ => getCurrentEpoch z.state = getCurrentEpoch x.state →
      z.fork = x.fork ∧ (.pq ≤ x.fork → ReserveSame (getCurrentEpoch x.state) x z))
    (fun _ => ⟨rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩) ?_ ?_ tail same same
  · intro f s t _ _ _ ok _ prior epoch
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have slot := (frame_processBlock run.processedOk).slot
    have before : getCurrentEpoch s = getCurrentEpoch x.state := by
      rw [← epoch]; simp only [getCurrentEpoch, slot]
    obtain ⟨fork, agree⟩ := prior before
    refine ⟨fork, fun pq => ?_⟩
    have late : Fork.pq ≤ f := by rw [← fork] at pq; exact pq
    have block := reserveSame_processBlock late run.processedOk
    rw [before] at block
    exact ⟨block.1.trans (agree pq).1, fun k => (block.2 k).trans ((agree pq).2 k)⟩
  · intro _ _ _ _ _ _ lastEq cachedOk kept prior epoch
    subst lastEq
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact prior (kept.symm.trans epoch)

/-- From PQ, within one epoch, every state reads the same reserve total, errors included.

Only blocks change the registry within an epoch.

From PQ a block appends no validator, and keeps the reserve reads of each index and the records. -/
theorem Run.totalReserveBalance_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) (pq : .pq ≤ x.fork) :
    getTotalReserveBalance y.state = getTotalReserveBalance x.state := by
  obtain ⟨fork, held⟩ := tail.reserveSame_of_same_epoch same
  obtain ⟨f, s⟩ := x
  obtain ⟨h, t⟩ := y
  dsimp only at fork held pq same ⊢
  subst fork
  obtain ⟨records, agree⟩ := held pq
  refine totalReserveBalance_congr pq same ?_ agree
  simpa [recordsOf, pq] using records

/-- Within one epoch, every state reads the same base reward total, errors included.

This holds at every fork.

Before PQ it is the total active balance; from PQ it adds the reserve total. -/
theorem Run.baseRewardTotal_of_same_epoch {x y : ForkedBeaconState preset}
    (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    getBaseRewardTotal config y.state = getBaseRewardTotal config x.state := by
  have active := tail.totalActive_of_same_epoch same
  have reserve := tail.totalReserveBalance_of_same_epoch same
  have fork := (tail.reserveSame_of_same_epoch same).1
  obtain ⟨f, s⟩ := x
  obtain ⟨h, t⟩ := y
  dsimp only at fork active reserve ⊢
  subst fork
  exact getBaseRewardTotal_eq_of_totals active reserve

end EthLib.Consensus
