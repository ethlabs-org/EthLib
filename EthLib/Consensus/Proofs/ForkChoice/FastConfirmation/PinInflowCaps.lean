module

public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.BlockStep
public import EthLib.Consensus.Proofs.Transition.InactivityLeakTrace

/-!
# A block keeps the cap of each validator that has an exit

Through a block, a validator with an exit keeps its exit epoch, effective balance and own cap.

Switching to compounding credentials and queueing a consolidation need a validator with no exit.

A change to an execution address writes `0x01` credentials over `0x00` ones.

Neither is compounding, so the cap stays.

From Izar the cap is the stored maximum, and only a sweep threshold request changes it.

Such a request is refused once the validator has an exit.

`pinConsolidationInflow` charges a queued source at its cap (pq-orbit-swarm task 349).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- A later record of a validator stays slashed once slashed.

Once the validator has an exit, the record also keeps its exit, effective balance and cap. -/
def ExitedCapSame (preset : Preset) (fork : Fork) (old new : Validator) : Prop :=
  (old.slashed = true → new.slashed = true) ∧
    (old.exitEpoch ≠ FAR_FUTURE_EPOCH → new.exitEpoch = old.exitEpoch ∧
      new.effectiveBalance = old.effectiveBalance ∧
      withdrawalMaxEffectiveBalance preset fork new = withdrawalMaxEffectiveBalance preset fork old)

theorem ExitedCapSame.refl (v : Validator) : ExitedCapSame preset fork v v :=
  ⟨id, fun _ => ⟨rfl, rfl, rfl⟩⟩

theorem ExitedCapSame.trans {a b c : Validator} (one : ExitedCapSame preset fork a b)
    (two : ExitedCapSame preset fork b c) : ExitedCapSame preset fork a c := by
  refine ⟨two.1 ∘ one.1, fun exited => ?_⟩
  obtain ⟨e1, f1, c1⟩ := one.2 exited
  obtain ⟨e2, f2, c2⟩ := two.2 (by rw [e1]; exact exited)
  exact ⟨e2.trans e1, f2.trans f1, c2.trans c1⟩

/-- A record with no exit relates to any later record that keeps its slashed flag. -/
theorem ExitedCapSame.of_far {old new : Validator} (far : old.exitEpoch = FAR_FUTURE_EPOCH)
    (flag : old.slashed = true → new.slashed = true) : ExitedCapSame preset fork old new :=
  ⟨flag, fun exited => absurd far exited⟩

/-- A write that keeps the exit, the effective balance, the credentials and the stored maximum. -/
theorem ExitedCapSame.of_fields {old new : Validator}
    (flag : old.slashed = true → new.slashed = true) (exit : new.exitEpoch = old.exitEpoch)
    (effective : new.effectiveBalance = old.effectiveBalance)
    (credentials : new.withdrawalCredentials = old.withdrawalCredentials)
    (stored : new.maxEffectiveBalance = old.maxEffectiveBalance) :
    ExitedCapSame preset fork old new :=
  ⟨flag, fun _ => ⟨exit, effective,
    withdrawalMaxEffectiveBalance_of_credentials credentials fun _ => stored⟩⟩

/-- Each validator of a state stays at its index, and its later record relates to it.

That record stays slashed once slashed, and keeps the exit, effective balance and cap of an exit. -/
def ExitedCapKept (s t : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧ ExitedCapSame preset fork v w

namespace ExitedCapKept

private theorem refl (s : BeaconState preset fork) : ExitedCapKept s s :=
  fun _ v found => ⟨v, found, .refl v⟩

private theorem trans {s m t : BeaconState preset fork} (one : ExitedCapKept s m)
    (two : ExitedCapKept m t) : ExitedCapKept s t := by
  intro i v found
  obtain ⟨w, wFound, step⟩ := one i v found
  obtain ⟨u, uFound, step'⟩ := two i w wFound
  exact ⟨u, uFound, step.trans step'⟩

private theorem of_data (same : after.validators.data = state.validators.data) :
    ExitedCapKept state after :=
  fun _ v found => ⟨v, by rw [same]; exact found, .refl v⟩

private theorem append {validator : Validator}
    (added : after.validators.data = state.validators.data.push validator) :
    ExitedCapKept state after := by
  intro i old found
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  refine ⟨old, ?_, .refl _⟩
  simpa [added, Array.getElem?_push, Nat.ne_of_lt inside] using found

private theorem putValidator {index : Nat} {validator : Validator}
    (inside : index < state.validators.data.size)
    (step : ExitedCapSame preset fork state.validators.data[index] validator) :
    ExitedCapKept state (state.putValidator index inside validator) := by
  intro other old found
  simp only [BeaconState.putValidator, RootedForkList.data_set, Array.getElem?_set]
  split
  · rename_i same
    subst same
    have equal : state.validators.data[index] = old := by
      rw [Array.getElem?_eq_getElem inside] at found
      exact Option.some.inj found
    exact ⟨validator, by simp, equal ▸ step⟩
  · exact ⟨old, found, .refl _⟩

private theorem setValidator {index : ValidatorIndex} {old validator : Validator}
    (found : getValidator state index = .ok old)
    (set : state.setValidator index validator = .ok after)
    (step : ExitedCapSame preset fork old validator) : ExitedCapKept state after := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  refine putValidator inside ?_
  have read := getValidator_eq_ok_iff.mp found
  rw [Array.getElem?_eq_getElem inside] at read
  exact Option.some.inj read ▸ step

private theorem setValidatorAt {position : Nat} {old validator : Validator}
    (found : getValidatorAt state position = .ok old)
    (set : state.setValidatorAt position validator = .ok after)
    (step : ExitedCapSame preset fork old validator) : ExitedCapKept state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : state.validators.data[position] = old := by
    simpa [getValidatorAt, inside] using found
  exact putValidator inside (oldEq ▸ step)

private theorem increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : Consensus.increaseBalance state index delta = .ok after) :
    ExitedCapKept state after :=
  of_data (by rw [increaseBalance_validators computed])

private theorem decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : Consensus.decreaseBalance state index delta = .ok after) :
    ExitedCapKept state after :=
  of_data (by rw [decreaseBalance_validators computed])

end ExitedCapKept

/-! ## Mutators -/

private theorem exitedCapKept_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) :
    ExitedCapKept state after := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨far, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact .refl _
  · have same := (exitQueue_validators queue).1
    exact (ExitedCapKept.of_data (by rw [same])).trans <|
      .setValidator ((getValidator_of_validators_eq same index).trans found) set (.of_far far id)

private theorem exitedCapKept_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    ExitedCapKept state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  have cancelled : after.validators = run.last.validators := by
    rw [done, run.validators_result]
  exact (exitedCapKept_initiateValidatorExit run.exitedOk).trans <|
    ((ExitedCapKept.setValidator run.validatorOk run.markedOk
      (.of_fields (fun _ => rfl) rfl rfl rfl rfl)).trans (by exact .of_data rfl)).trans <|
    (ExitedCapKept.decreaseBalance run.loweredOk).trans <|
    (ExitedCapKept.increaseBalance run.raisedOk).trans <|
    (ExitedCapKept.increaseBalance run.lastOk).trans (.of_data (by rw [cancelled]))

/-! ## The steps of a block -/

private theorem exitedCapKept_processProposerSlashing {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    ExitedCapKept state after :=
  exitedCapKept_slashValidator (slashValidator_of_processProposerSlashing computed)

private theorem exitedCapKept_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    ExitedCapKept state after :=
  foldlM_slashIfSlashable_rel ExitedCapKept .refl (fun one two => one.trans two)
    (fun _ _ ok => exitedCapKept_slashValidator ok)
    (foldlM_slashIfSlashable_of_processAttesterSlashing computed)

private theorem exitedCapKept_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    ExitedCapKept state after := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    obtain ⟨_, _, _, raised, raisedOk, written⟩ := processAttestationAltair_writes computed
    have last : ExitedCapKept raised after := by
      rw [written]
      exact .of_data rfl
    have flagged : ∀ (current : Bool) (participation : EpochParticipation preset fork),
        ExitedCapKept state (setEpochParticipation state current participation) := by
      intro current participation
      unfold setEpochParticipation
      split <;> exact .of_data rfl
    exact (flagged _ _).trans ((ExitedCapKept.increaseBalance raisedOk).trans last)
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) computed
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    exact .of_data (by rw [← rest])

private theorem exitedCapKept_applyPendingDeposit {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    ExitedCapKept state after :=
  applyPendingDeposit_of ExitedCapKept .refl (fun one two => one.trans two)
    (fun h => .increaseBalance h) (fun h => .append (addValidatorToRegistry_validators_eq_push h))
    -- An exit at once writes a new validator, which had no exit.
    (fun _ addedOk position read _ written => by
      have found := getValidator_eq_ok_iff.mp read
      rw [addValidatorToRegistry_validators_eq_push addedOk, position,
        Array.getElem?_push_size, Option.some.injEq] at found
      exact .setValidator read written (.of_far (by rw [← found]; rfl) id)) computed

private theorem exitedCapKept_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    ExitedCapKept state after := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  refine (ExitedCapKept.of_data (state := state)
    (after := { state with eth1DepositIndex := fun _ => next }) rfl).trans ?_
  rcases applyDeposit_cases applied with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, computed⟩
  · exact .refl _
  · exact .of_data rfl
  · exact (ExitedCapKept.append (addValidatorToRegistry_validators_eq_push added)).trans
      (.of_data rfl)
  · exact exitedCapKept_applyPendingDeposit computed

/-- A change to an execution address keeps the cap: neither credential is compounding. -/
theorem exitedCapSame_executionCredentials {old : Validator} {address : ExecutionAddress}
    (bls : old.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]) :
    ExitedCapSame preset fork old
      { old with withdrawalCredentials := executionCredentials address } := by
  refine ⟨id, fun _ => ⟨rfl, rfl, ?_⟩⟩
  have oldNot : hasCompoundingWithdrawalCredential old = false := by
    simp only [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential, bls]
    decide
  have newNot : hasCompoundingWithdrawalCredential
      { old with withdrawalCredentials := executionCredentials address } = false := by
    simp only [hasCompoundingWithdrawalCredential, isCompoundingWithdrawalCredential,
      executionCredentials_prefix]
    decide
  unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance
  simp [oldNot, newNot]

/-! ## Requests of the execution layer -/

private theorem exitedCapKept_queueExcessActiveBalance {electra : .pectra ≤ fork}
    {index : ValidatorIndex}
    (computed : queueExcessActiveBalance state electra index = .ok after) :
    ExitedCapKept state after := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes computed
  exact .of_data rfl

private theorem exitedCapKept_computeConsolidationEpochAndUpdateChurn {electra : .pectra ≤ fork}
    {balance : Gwei} {epoch : Epoch}
    (computed :
      computeConsolidationEpochAndUpdateChurn config state electra balance = .ok (after, epoch)) :
    ExitedCapKept state after := by
  obtain ⟨_, ⟨⟩⟩ := computeConsolidationEpochAndUpdateChurn_steps computed
  exact .of_data rfl

private theorem exitedCapKept_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    ExitedCapKept state after := by
  have life := registryLifecycle_processWithdrawalRequest_atFork computed
  rcases withdrawalRequest_cases computed with
    rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact .refl _
  · exact exitedCapKept_initiateValidatorExit exited
  · simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure]
      at withdrawn
    obtain ⟨_, _, _, _, withdrawn⟩ := withdrawn
    split at withdrawn
    · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at withdrawn
      obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := withdrawn
      obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
      exact .of_data rfl
    · cases withdrawn
      exact .refl _

private theorem exitedCapKept_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    ExitedCapKept state after := by
  rcases consolidationRequest_cases computed with rfl | ⟨index, validator, accepted, switched⟩ |
    ⟨_, source, _, _, accepted, queued⟩
  · exact .refl _
  · -- The switch needs a validator with no exit.
    have far : validator.exitEpoch = FAR_FUTURE_EPOCH := by
      have valid := accepted.valid
      simp only [isValidSwitchToCompoundingRequest, Bool.and_eq_true, beq_iff_eq] at valid
      exact valid.2
    obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    have read := getValidator_eq_ok_iff.mp run.validatorOk
    rw [accepted.found, Option.some.injEq] at read
    exact (ExitedCapKept.setValidator run.validatorOk run.switchedOk
      (.of_far (by rw [← read]; exact far) id)).trans
      (exitedCapKept_queueExcessActiveBalance run.queuedOk)
  · -- The queueing needs a source with no exit.
    obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    exact (exitedCapKept_computeConsolidationEpochAndUpdateChurn run.churned).trans <|
      (ExitedCapKept.setValidator (old := source)
      (by exact getValidator_eq_ok_iff.mpr accepted.sourceAt) run.writtenOk
      (.of_far accepted.sourceStays id)).trans (.of_data rfl)

/-- A sweep threshold request sets the maximum of a validator with no exit only. -/
private theorem exitedCapKept_processSetSweepThresholdRequest {izar : .izar ≤ fork}
    {request : SetSweepThresholdRequest}
    (computed : processSetSweepThresholdRequest state izar request = .ok after) :
    ExitedCapKept state after := by
  unfold processSetSweepThresholdRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' first | split at computed | contradiction | (cases computed; exact .refl _)
  rename_i position _ _ index converted _ unexited _ _ _ _ _ _ _ _ _
  simp only [liftAccessor, liftArith, mapError_ok_iff, ofNatChecked_ok_iff] at converted
  rw [liftAccessor, mapError_ok_iff] at computed
  refine .setValidator (old := state.validators.data[position])
    (getValidator_eq_ok_iff.mpr ?_) computed (.of_far (by simpa using unexited) id)
  rw [converted.2]
  exact Array.getElem?_eq_getElem position.isLt

private theorem exitedCapKept_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    ExitedCapKept state after :=
  processParentExecutionPayload_step_of ExitedCapKept .refl (fun one two => one.trans two)
    (fun _ same => .of_data (by rw [same]))
    (fun ok => exitedCapKept_processWithdrawalRequest ok)
    (fun ok => exitedCapKept_processConsolidationRequest ok)
    (fun ok => by
      rcases processVoluntaryExitRequest_cases ok with rfl | ⟨_, exited⟩
      · exact .refl _
      · exact exitedCapKept_initiateValidatorExit exited)
    (fun ok => exitedCapKept_processSetSweepThresholdRequest ok) computed

private theorem exitedCapKept_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    ExitedCapKept state after :=
  processExecutionRequests_step_of ExitedCapKept .refl (fun one two => one.trans two)
    (fun ok => by
      obtain ⟨_, _, _, rfl⟩ := processDepositRequest_fields ok
      exact .of_data rfl)
    (fun ok => exitedCapKept_processWithdrawalRequest ok)
    (fun ok => exitedCapKept_processConsolidationRequest ok) computed

/-! ## Blocks -/

theorem exitedCapKeptBlockLaws :
    BlockOperationLaws config checks (@ExitedCapKept preset fork) where
  refl := .refl
  trans := fun one two => one.trans two
  proposerSlashing := exitedCapKept_processProposerSlashing
  attesterSlashing := exitedCapKept_processAttesterSlashing
  attestation := exitedCapKept_processAttestation
  deposit := exitedCapKept_processDeposit
  initiateValidatorExit := exitedCapKept_initiateValidatorExit
  setValidatorAt := by
    intro _ _ _ _ _ _ found set bls written
    subst written
    exact .setValidatorAt found set (exitedCapSame_executionCredentials bls)
  executionRequests := exitedCapKept_processExecutionRequests

/-- **A block keeps the cap of a validator with an exit.**

It also keeps its exit and its effective balance, at every fork. -/
theorem exitedCapKept_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ExitedCapKept state after :=
  exitedCapKeptBlockLaws.processBlock
    (fun started => BlockInputLaws.walk
      { refl := .refl
        trans := fun one two => one.trans two
        parentPayload := exitedCapKept_processParentExecutionPayload
        header := fun ok => by
          obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
          exact .of_data rfl
        execution := fun ok => .of_data (congrArg (·.data) (processBlockExecution_validators ok))
        randao := fun ok => by
          obtain ⟨_, rfl⟩ := processRandao_eq ok
          exact .of_data rfl
        eth1 := fun ok => by
          obtain ⟨_, _, rest⟩ := processEth1Data_eq ok
          exact .of_data (by rw [← rest]) } started)
    (fun ok => by
      obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok
      exact .of_data rfl) computed

end EthLib.Consensus
