module

public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.AttestingSetUpdate
import EthLib.Consensus.Proofs.Transition.BlockStep
import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.ValidatorKeys

/-!
# Proofs: leanXMSS keys and VRF roots fixed along runs

Only the upgrade from Heze to PQ rewrites the leanXMSS key and VRF root of a validator.

Along any other run, each validator keeps both.

From PQ, every accepted RANDAO reveal opens the VRF root held at the start of the run.
-/

@[expose] public section

namespace EthLib.Consensus

open Base
open Cryptography.Bls (BLSPubkey BLSSignature)

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- The key fields of the validators before are a prefix of those after. -/
private def Kept {later : Fork} (state : BeaconState preset fork)
    (after : BeaconState preset later) : Prop :=
  validatorKeyFields state <+: validatorKeyFields after

namespace Kept

private theorem refl (state : BeaconState preset fork) : Kept state state :=
  List.prefix_refl _

private theorem trans {second third : Fork} {middle : BeaconState preset second}
    {last : BeaconState preset third} (one : Kept state middle) (two : Kept middle last) :
    Kept state last :=
  List.IsPrefix.trans one two

/-- A step that keeps the array of validators keeps their key fields. -/
private theorem of_data {later : Fork} {after : BeaconState preset later}
    (same : after.validators.data = state.validators.data) : Kept state after := by
  unfold Kept validatorKeyFields
  rw [same]
  exact List.prefix_refl _

/-- A fold whose every step keeps the key fields keeps them. -/
private theorem foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (kept : ∀ {s x t}, step s x = .ok t → Kept s t) {items : List α}
    (computed : items.foldlM step state = .ok after) : Kept state after :=
  foldlM_ok_rel Kept refl trans (fun _ _ _ ok => kept ok) computed

/-- A write of a record with the key fields of the one at its position keeps them all. -/
private theorem setValidatorAt {position : Nat} {old validator : Validator}
    (found : getValidatorAt state position = .ok old)
    (set : state.setValidatorAt position validator = .ok after)
    (same : validator.keyFields = old.keyFields) : Kept state after := by
  unfold Kept
  rw [validatorKeyFields_setValidatorAt set found same]
  exact List.prefix_refl _

/-- The same write, at a validator index. -/
private theorem setValidator {index : ValidatorIndex} {old validator : Validator}
    (found : getValidator state index = .ok old)
    (set : state.setValidator index validator = .ok after)
    (same : validator.keyFields = old.keyFields) : Kept state after :=
  setValidatorAt (by rwa [← getValidator_eq_getValidatorAt])
    (by rwa [← setValidator_eq_setValidatorAt]) same

/-! ## Exits, slashings and deposits -/

/-- The start of an exit writes the exit and withdrawable epochs of one validator. -/
private theorem initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) : Kept state after := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact refl _
  · have same := (exitQueue_validators queue).1
    exact (of_data (by rw [same])).trans
      (setValidator ((getValidator_of_validators_eq same index).trans found) set rfl)

/-- A slashing starts the exit of a validator, marks it and moves balances. -/
private theorem slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    Kept state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  refine (initiateValidatorExit run.exitedOk).trans <|
    (setValidator run.validatorOk run.markedOk rfl).trans (of_data ?_)
  rw [done, run.validators_result, increaseBalance_validators run.lastOk,
    increaseBalance_validators run.raisedOk, decreaseBalance_validators run.loweredOk]

/-- A new validator joins at the end of the registry. -/
private theorem addValidatorToRegistry {pubkey : BLSPubkey} {credentials : Bytes32}
    {amount : Gwei} {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    (computed : addValidatorToRegistry state pubkey credentials amount xmssPubkey vrfRoot =
      .ok after) : Kept state after := by
  unfold Kept validatorKeyFields
  rw [addValidatorToRegistry_validators_eq_push computed, Array.toList_push, List.map_append]
  exact List.prefix_append _ _

/-- A pending deposit raises a balance or adds a validator, which may exit at once. -/
private theorem applyPendingDeposit {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    Kept state after :=
  applyPendingDeposit_of Kept refl trans
    (fun ok => of_data (by rw [increaseBalance_validators ok])) addValidatorToRegistry
    (fun _ _ _ found _ set => setValidator found set rfl) computed

/-- A deposit operation advances the deposit index and applies the deposit. -/
private theorem processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    Kept state after := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  refine (of_data (after := { state with eth1DepositIndex := fun _ => next }) rfl).trans ?_
  rcases applyDeposit_cases applied with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, ok⟩
  · exact refl _
  · exact of_data rfl
  · exact (addValidatorToRegistry added).trans (of_data rfl)
  · exact applyPendingDeposit ok

/-! ## Requests of the execution layer -/

/-- A deposit request writes the start index and the queue of pending deposits. -/
private theorem processDepositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    Kept state after := by
  obtain ⟨_, _, rfl⟩ := processDepositRequest_fields computed
  exact of_data rfl

/-- A partial withdrawal request writes the exit churn and queues a withdrawal. -/
private theorem requestPartialWithdrawal {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) : Kept state after := by
  simp only [Consensus.requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure,
    Except.pure] at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at computed
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := computed
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    exact of_data rfl
  · cases computed
    exact refl _

/-- A withdrawal request is skipped, starts an exit or queues a partial withdrawal. -/
private theorem processWithdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    Kept state after := by
  unfold Consensus.processWithdrawalRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | contradiction
    | (cases computed; exact refl _)
    | exact initiateValidatorExit (liftAccessor_ok.mp computed)
    | exact requestPartialWithdrawal computed

/-- A switch to compounding writes credentials, balances and the pending queue. -/
private theorem switchToCompoundingValidator {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : switchToCompoundingValidator state electra index = .ok after) :
    Kept state after := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps computed
  obtain ⟨_, queued⟩ := queueExcessActiveBalance_writes run.queuedOk
  exact (setValidator run.validatorOk run.switchedOk rfl).trans
    (of_data (congrArg (·.validators.data) queued))

/-- The source of a consolidation gets its exit and withdrawable epochs. -/
private theorem queueConsolidation {electra : .pectra ≤ fork} {sourceIndex : ValidatorIndex}
    {source : Validator} {targetIndex : ValidatorIndex}
    (found : state.validators.data[sourceIndex.toNat]? = some source)
    (computed : queueConsolidation config state electra sourceIndex source targetIndex =
      .ok after) : Kept state after := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  exact (of_data (after := run.churn.result.1) rfl).trans <|
    (setValidator (state := run.churn.result.1) (getValidator_eq_ok_iff.mpr found) run.writtenOk
      rfl).trans (of_data rfl)

/-- A consolidation request is skipped, switches to compounding or queues a consolidation. -/
private theorem processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    Kept state after := by
  -- The checks are taken one at a time, since a split of the whole function is too large.
  have ite {c : Prop} [Decidable c] {a b : Except TransitionError (BeaconState preset fork)}
      (one : ∀ t, a = .ok t → Kept state t) (two : ∀ t, b = .ok t → Kept state t) :
      ∀ t, (if c then a else b) = .ok t → Kept state t := by
    split <;> assumption
  have bound {α : Type} {first : Except TransitionError α}
      {rest : α → Except TransitionError (BeaconState preset fork)}
      (kept : ∀ value, first = .ok value → ∀ t, rest value = .ok t → Kept state t) :
      ∀ t, (first >>= rest) = .ok t → Kept state t := by
    intro t ok
    obtain ⟨value, firstOk, restOk⟩ := bind_ok_iff.mp ok
    exact kept value firstOk t restOk
  have skipped : ∀ t, (pure state : Except TransitionError _) = .ok t → Kept state t := by
    intro t ok
    cases ok
    exact refl _
  revert computed
  generalize after = result
  revert result
  unfold Consensus.processConsolidationRequest
  dsimp only
  repeat' first
    | exact skipped
    | exact fun _ ok => switchToCompoundingValidator (liftAccessor_ok.mp ok)
    | exact fun _ ok => queueConsolidation (getElem?_toNat_of_ofNatChecked (by assumption)) ok
    | apply ite
    | (apply bound; intro _ _)
    | split

/-- A sweep threshold request writes only the largest effective balance of one validator. -/
private theorem processSetSweepThresholdRequest {izar : .izar ≤ fork}
    {request : SetSweepThresholdRequest}
    (computed : processSetSweepThresholdRequest state izar request = .ok after) :
    Kept state after := by
  rcases processSetSweepThresholdRequest_frame computed with rfl | ⟨position, -, rfl⟩
  · exact refl _
  · refine setValidatorAt (position := position.val) (old := state.validators.data[position])
      (validator := { state.validators.data[position] with
        maxEffectiveBalance := request.threshold })
      (getValidatorAt_eq_ok_iff.mpr (by simp)) ?_ rfl
    unfold BeaconState.setValidatorAt
    rw [dite_eq_left position.isLt]

/-- From Gloas, the payload of the parent keeps the key fields, request by request. -/
private theorem processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    Kept state after :=
  processParentExecutionPayload_step_of Kept refl trans
    (fun _ same => of_data (congrArg (·.data) same)) processWithdrawalRequest
    processConsolidationRequest
    (fun ok => by
      rcases processVoluntaryExitRequest_cases ok with rfl | ⟨_, exited⟩
      · exact refl _
      · exact initiateValidatorExit exited)
    processSetSweepThresholdRequest computed

/-- From Electra to Fulu, the requests of a block keep the key fields. -/
private theorem processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    Kept state after :=
  processExecutionRequests_step_of Kept refl trans
    processDepositRequest processWithdrawalRequest processConsolidationRequest computed

/-! ## Blocks -/

/-- An attester slashing is a fold of slashings over the common indices. -/
private theorem processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    Kept state after := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  exact foldlM_slashIfSlashable_rel Kept refl trans
    (fun _ _ slashed => slashValidator slashed) folded

/-- An attestation writes participation and balances, never a validator record. -/
private theorem processAttestation {parentSlot : Slot} {attestation : Attestation preset fork}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    Kept state after := by
  have same := (processAttestation_registry computed).1
  exact of_data (by rw [same])

/-- Every block operation keeps the key fields of each validator. -/
private theorem operationLaws : BlockOperationLaws config checks (@Kept preset fork fork) where
  refl := refl
  trans := trans
  proposerSlashing ok := by
    have slashed := slashValidator_of_processProposerSlashing ok
    exact slashValidator slashed
  attesterSlashing := processAttesterSlashing
  attestation := processAttestation
  deposit := processDeposit
  initiateValidatorExit := initiateValidatorExit
  setValidatorAt found set _ written := by
    exact setValidatorAt found set (by simp only [written, Validator.keyFields])
  executionRequests := processExecutionRequests

/-- The steps of a block before its operations keep the key fields. -/
private theorem operationsInput {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    (started : OperationsInput config checks engine state block after) : Kept state after :=
  BlockInputLaws.walk
    { refl := refl
      trans := trans
      parentPayload := processParentExecutionPayload
      header := fun ok => by
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
        exact of_data rfl
      execution := processBlockExecution_step_of Kept refl trans
        (fun _ same => of_data (congrArg (·.data) same))
        (fun ok => processWithdrawals_of Kept (refl _)
          (fun _ applied => applyExpectedWithdrawals_of Kept refl trans
            (fun ok => of_data (by rw [applyWithdrawal_eq ok]))
            (fun _ same => of_data (congrArg (·.data) same)) applied) ok)
      randao := fun ok => by
        obtain ⟨_, rfl⟩ := processRandao_eq ok
        exact of_data rfl
      eth1 := fun ok => by
        obtain ⟨_, _, rest⟩ := processEth1Data_eq ok
        exact of_data (by rw [← rest]) } started

/-- A block keeps the key fields of each validator.

It runs the steps before its operations, its operations and, up to Heze, its sync aggregate. -/
private theorem processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    Kept state after := by
  unfold Consensus.processBlock at computed
  split at computed
  · unfold processBlockAltair at computed
    simp only [bind_ok_iff] at computed
    obtain ⟨_, startedOk, _, operatedOk, synced⟩ := computed
    obtain ⟨run, rfl⟩ := stateBeforeOperations_ok startedOk
    refine ((operationsInput (.of_run run)).trans
      (operationLaws.processOperations operatedOk)).trans ?_
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact of_data rfl
    · cases synced
      exact refl _
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, startedOk, operatedOk⟩ := computed
    obtain ⟨run, rfl⟩ := stateBeforeOperations_ok startedOk
    exact (operationsInput (.of_run run)).trans (operationLaws.processOperations operatedOk)

/-! ## Epochs and slots -/

/-- The registry updates write eligibility, activation and exit epochs only. -/
private theorem processRegistryUpdates
    (computed : processRegistryUpdates config state = .ok after) : Kept state after := by
  by_cases electra : .pectra ≤ fork
  · refine processRegistryUpdates_invariant_of_electra electra (Kept state)
      (fun _ _ _ _ _ before ok => before.trans ?_) (refl state) computed
    simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, found, ok⟩ := ok
    repeat' split at ok
    all_goals simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at ok
    · obtain ⟨_, _, set⟩ := ok
      exact setValidatorAt found set rfl
    · obtain ⟨_, _, exited⟩ := ok
      exact initiateValidatorExit exited
    · exact setValidatorAt found ok rfl
    · exact ok ▸ refl _
  obtain ⟨_, _, updatedOk, _, activated⟩ :=
    processRegistryUpdates_ok_of_lt_electra (Nat.lt_of_not_le electra) computed
  refine (foldlM (fun ok => ?_) updatedOk).trans (foldlM (fun ok => ?_) activated)
  -- The first pass queues a validator for activation, then may eject it.
  · simp only [updateRegistryEntry, queueForActivation, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨old, found, queued, queuedOk, _, set, ok⟩ := ok
    have same : queued.keyFields = old.keyFields := by
      split at queuedOk
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at queuedOk
        obtain ⟨_, _, rfl⟩ := queuedOk
        rfl
      · cases queuedOk
        rfl
    refine (setValidatorAt found set same).trans ?_
    split at ok
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, _, exited⟩ := ok
      exact initiateValidatorExit exited
    · cases ok
      exact refl _
  -- The second pass activates the queue.
  · simp only [activateValidator, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, found, _, _, set⟩ := ok
    exact setValidator found set rfl

/-- Each stage of an epoch keeps the key fields of each validator. -/
private theorem epochStage {stage : EpochStage}
    (edge : EpochStage.Edge config checks stage state after) : Kept state after := by
  cases stage
  case registry => exact processRegistryUpdates edge
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · unfold processPendingDepositsAtFork at edge
      exact processPendingDeposits_of Kept refl trans applyPendingDeposit
        (fun _ _ _ => of_data rfl) edge
    · exact edge ▸ refl _
  case pendingConsolidations =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · -- The pass keeps each record up to its effective balance.
      have kept := (processPendingConsolidations_kept edge).1.2.2
      unfold Kept
      suffices same : validatorKeyFields after = validatorKeyFields state by
        rw [same]
        exact List.prefix_refl _
      apply List.ext_getElem?
      intro i
      have same := congrArg (Option.map Validator.keyFields) (kept i)
      simpa [validatorKeyFields, Option.map_map, Function.comp_def, Validator.keyFields]
        using same
    · exact edge ▸ refl _
  case effectiveBalances =>
    refine processEffectiveBalanceUpdates_induction (Kept state)
      (fun _ _ _ before ok => before.trans ?_) (refl state) edge
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, found, _, _, _, _, set⟩ := ok
    exact setValidatorAt found set rfl
  -- No other stage writes the registry.
  case justification =>
    exact of_data (by rw [(processJustificationAndFinalization_keeps edge).2.2.2.2.2.1])
  case inactivity =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact of_data (by rw [processInactivityUpdates_frame edge])
    · exact edge ▸ refl _
  case rewards => exact of_data (by rw [processRewardsAndPenalties_frame edge])
  case slashings => exact of_data (by rw [processSlashings_frame edge])
  case eth1Reset =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact of_data (by rw [processEth1DataReset_frame edge])
    · exact edge ▸ refl _
  case payments =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
      exact of_data rfl
    · exact edge ▸ refl _
  case slashingsReset =>
    obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    exact of_data rfl
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    exact of_data rfl
  case history =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · unfold processHistoricalSummariesUpdate at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact of_data rfl
    · unfold processHistoricalRootsUpdate at edge
      simp only [bind_ok_iff, liftAccessor_ok] at edge
      obtain ⟨_, _, edge⟩ := edge
      split at edge
      · simp only [bind_ok_iff, liftSsz_ok, pure, Except.pure, Except.ok.injEq] at edge
        obtain ⟨_, _, _, _, rfl⟩ := edge
        exact of_data rfl
      · cases edge
        exact refl _
  case participation =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · subst edge
      exact of_data rfl
    · rename_i early
      obtain ⟨_, computed, _, _, restored⟩ :=
        processParticipationRecordUpdates_eq (state := state) (Nat.lt_of_not_le early)
      obtain rfl := Except.ok.inj (computed.symm.trans edge)
      exact of_data (congrArg (·.validators.data) restored)
  case syncCommittees =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · unfold processSyncCommitteeUpdates at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact of_data rfl
    · exact edge ▸ refl _
  case proposerLookahead =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact of_data rfl
    · exact edge ▸ refl _
  case attestingSetUpdate =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact of_data (by rw [(processAttestingSetUpdate_spec edge).1])
    · exact edge ▸ refl _
  case ptcWindow =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact of_data rfl
    · exact edge ▸ refl _

/-- A slot, with the epoch at its end if it has one, keeps the key fields. -/
private theorem advanceSlot (computed : advanceSlot config checks state = .ok after) :
    Kept state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cached : Kept state run.cached := by
    obtain ⟨_, same⟩ := processSlot_ok run.cachedOk
    rw [same]
    exact of_data rfl
  have epoched : Kept run.cached run.epoched := by
    obtain ⟨_, epochOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact (processEpoch_trace epochOk).transport Kept refl trans
        fun _ _ _ _ ok => epochStage (EpochStage.action_cases.mp ok)
    · rw [same]
      exact refl _
  exact cached.trans (epoched.trans (of_data rfl))

/-! ## Upgrades and runs -/

/-- The upgrade to Electra writes balances, effective balances and eligibility epochs. -/
private theorem upgradeToElectra {pre : BeaconState preset .dencun}
    {after : BeaconState preset .pectra} (computed : upgradeToElectra config pre = .ok after) :
    Kept pre after := by
  simp only [Consensus.upgradeToElectra, bind_ok_iff] at computed
  obtain ⟨_, -, _, -, _, -, _, -, middle, queued, compounded⟩ := computed
  -- The upgrade first carries the registry, so the two folds start from the same key fields.
  have first := foldlM (fun ok => ?_) queued
  have second := foldlM (fun ok => ?_) compounded
  · exact Kept.trans (of_data rfl) (first.trans second)
  · unfold queueCompoundingExcess at ok
    repeat' split at ok
    · obtain ⟨_, same⟩ := queueExcessActiveBalance_writes (liftAccessor_ok.mp ok)
      exact of_data (congrArg (·.validators.data) same)
    all_goals
      cases ok
      exact refl _
  · simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨old, found, _, -, _, -, _, lowered, _, set, rfl⟩ := ok
    obtain ⟨_, rfl⟩ := setBalance_ok lowered
    refine Kept.trans ?_ ((setValidator (old := old) (by exact found) set rfl).trans (of_data rfl))
    exact of_data rfl

/-- An upgrade to a fork before PQ keeps the key fields of each validator.

The upgrade from Heze to PQ is the only other one, and it rewrites them. -/
private theorem upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (early : post.val.fork < .pq) :
    Kept pre.state post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  case phase0 =>
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact of_data (upgradeToAltair_spec upgraded).1
  case altair | bellatrix | shapella =>
    subst computed
    exact of_data rfl
  case dencun =>
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeToElectra upgraded
  case pectra =>
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact of_data (upgradeToFulu_spec upgraded).1
  case fusaka =>
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact of_data (upgradeToGloas_spec upgraded).1
  case glamsterdam =>
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact of_data rfl
  case hegota =>
    -- This upgrade ends at PQ, which `early` excludes.
    obtain ⟨_, -, rfl⟩ := computed
    exact absurd early (Nat.lt_irrefl _)

/-- A chain step that does not cross into PQ keeps the key fields of each validator. -/
private theorem chainStep {first last : ForkedBeaconState preset}
    (step : ChainStep config checks first last) (within : PqUncrossed first.fork last.fork) :
    Kept first.state last.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    exact (advanceSlot slotOk).trans <|
      processUpgrades_induction_within (forked := ⟨first.fork, advanced⟩)
        (property := fun post => Kept advanced post.state)
        (fun before ok early => before.trans (upgradeNext ok early)) (refl _) upgrades within
  | block engine signed validate ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact processBlock blockRun.processedOk

/-- A run that does not cross into PQ keeps the key fields of each validator. -/
private theorem run {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (within : PqUncrossed first.fork last.fork) :
    Kept first.state last.state := by
  induction run with
  | nil => exact refl _
  | @snoc middle last pre step ih =>
    obtain ⟨before, stepWithin⟩ :=
      within_pq_split (fork_le_of_chainSteps pre.chainSteps) step.chainStep.fork_le within
    exact (ih before).trans (chainStep step.chainStep stepWithin)

end Kept

/-! ## What a run keeps -/

/-- A run that does not cross into PQ keeps every validator's leanXMSS key and VRF root.

The upgrade from Heze to PQ rewrites both, and `within` excludes only that step.

Before Izar the specification has neither field, so the content is in the runs from PQ. -/
theorem Run.validator_xmssPubkey_vrfRoot_fixed {first last : ForkedBeaconState preset}
    {index : Nat} {validator : Validator}
    -- A beacon-chain run from `first` to `last`.
    (run : Run config checks first last)
    -- The run either ends before PQ or starts at PQ or later.
    (within : PqUncrossed first.fork last.fork)
    -- The validator is present in `first` at `index`.
    (found : first.state.validators.data[index]? = some validator) :
    -- The same index holds a record `later` in `last`
    ∃ later, last.state.validators.data[index]? = some later ∧
      -- with the same leanXMSS public key
      later.xmssPubkey = validator.xmssPubkey ∧
      -- and the same VRF root.
      later.vrfRoot = validator.vrfRoot := by
  obtain ⟨later, laterFound, same⟩ :=
    validators_getElem?_of_validatorKeyFields_prefix (Kept.run run within) found
  simp only [Validator.keyFields, Prod.mk.injEq] at same
  exact ⟨later, laterFound, same.2⟩

/-- From PQ, a reveal accepted by the RANDAO step opens the proposer's initial VRF root. -/
theorem Run.randaoReveal_opens_initial_vrfRoot {first last : ForkedBeaconState preset}
    {index : ValidatorIndex} {validator : Validator}
    {body : BeaconBlockBody preset last.fork} {after : BeaconState preset last.fork}
    -- A beacon-chain run from `first` to `last`.
    (run : Run config checks first last)
    -- The run starts at PQ or later.
    (pq : Fork.pq ≤ first.fork)
    -- The end state is at PQ or later, which the run implies and the reveal of the body needs.
    (late : Fork.pq ≤ last.fork)
    -- The validator is present in `first` at `index`.
    (found : first.state.validators.data[index.toNat]? = some validator)
    -- The beacon proposer of `last` has index `index`.
    (proposes : getBeaconProposerIndex last.state = .ok index)
    -- The RANDAO step of `body` succeeds on `last`.
    (revealed : processRandao config checks last.state body = .ok after) :
    -- The body's VRF reveal is a valid proof against the validator's initial VRF root.
    isValidVrfProof validator.vrfRoot last.state.slot
      (body.vrfReveal (Nat.le_trans (by decide) late)) = true := by
  obtain ⟨step, -⟩ := processRandao_eq revealed
  have same : step.index = index := Except.ok.inj (step.indexOk.symm.trans proposes)
  obtain ⟨later, laterFound, -, root⟩ :=
    Run.validator_xmssPubkey_vrfRoot_fixed run (.of_pq_le pq) found
  have valid := step.revealOk
  rw [randaoRevealValid_of_pq_le (Nat.le_trans (by decide) late), same] at valid
  simpa only [getValidatorVrfRoot, laterFound, root, Except.ok.injEq] using valid

end EthLib.Consensus
