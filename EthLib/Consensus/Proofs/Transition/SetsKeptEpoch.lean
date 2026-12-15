module

public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.BuilderPayments
public import EthLib.Consensus.Proofs.Transition.EpochJustification

/-!
# Proofs: the epoch stages other than the update keep every attesting-set read

Only the attesting set update writes the attesting sets.

No epoch stage writes the fork versions.

So `SetsKept` meets the core laws of the epoch steps.

It also meets the laws of new validators and of the queue of pending deposits.

Every stage other than the update relates its states by `SetsKept`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- A balance write keeps every attesting-set read. -/
theorem setsKept_setBalance {index : ValidatorIndex} {balance : Gwei}
    (set : state.setBalance index balance = .ok after) : SetsKept state after := by
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact .of_eq

/-- A validator write keeps every attesting-set read. -/
theorem setsKept_setValidator {index : ValidatorIndex} {validator : Validator}
    (set : state.setValidator index validator = .ok after) : SetsKept state after := by
  obtain ⟨_, rfl⟩ := setValidator_ok set
  exact .of_eq

/-- Starting an exit keeps every attesting-set read. -/
theorem setsKept_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) : SetsKept state after := by
  obtain ⟨validator, -, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, -, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact .refl _
  · -- The queue writes its own fields, then the exit writes the validator.
    have queued : SetsKept (removeValidatorPqRegistration state index) queued := by
      unfold exitQueue at queue
      split at queue
      · obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps queue
        exact .of_eq
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at queue
        obtain ⟨_, _, rfl, _⟩ := queue
        exact .refl _
    exact (SetsKept.of_eq (after := removeValidatorPqRegistration state index)).trans
      (queued.trans (setsKept_setValidator set))

/-- A new validator keeps every attesting-set read. -/
theorem setsKept_addValidatorToRegistry {pubkey : BLSPubkey} {credentials : Bytes32}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {amount : Gwei}
    (computed : addValidatorToRegistry state pubkey credentials amount xmssPubkey vrfRoot
      = .ok after) :
    SetsKept state after := by
  unfold addValidatorToRegistry at computed
  split at computed
  · simp only [addValidatorToRegistryAltair, bind_ok_iff, liftAccessor_ok,
      pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := computed
    exact .of_eq
  · split at computed <;> cases computed
    exact .of_eq

/-- `SetsKept` meets the core laws of the epoch steps, with the frame writes of deposits. -/
theorem setsKeptFrameCoreLaws : EpochFrameCoreLaws (@SetsKept preset fork) where
  refl := SetsKept.refl
  trans := SetsKept.trans
  setValidatorAt set _ _ _ _ _ := by
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    exact .of_eq
  increaseBalance computed := by
    obtain ⟨_, set⟩ := increaseBalance_ok computed
    exact setsKept_setBalance set
  decreaseBalance computed := by
    obtain ⟨_, set⟩ := decreaseBalance_ok computed
    exact setsKept_setBalance set
  initiateValidatorExit computed := setsKept_initiateValidatorExit computed
  bookConsolidation _ _ _ _ _ _ _ _ _ := .of_eq
  eth1DataVotes _ _ := .of_eq
  inactivityScores _ _ := .of_eq
  slashings _ _ := .of_eq
  historicalRoots _ _ := .of_eq
  historicalSummaries _ _ := .of_eq
  participationRecords _ := .of_eq
  pendingConsolidations _ _ := .of_eq
  syncCommittees _ _ _ := .of_eq
  ptcWindow _ _ := .of_eq
  addValidatorToRegistry added _ := setsKept_addValidatorToRegistry added
  pendingDeposits _ _ _ := .of_eq

/-- Justification writes the checkpoints and the bits, and keeps every attesting-set read. -/
theorem setsKept_processJustificationAndFinalization
    (computed : processJustificationAndFinalization state = .ok after) : SetsKept state after := by
  rcases processJustificationAndFinalization_ok computed with rfl | ⟨_, _, _, weighed⟩
  · exact .refl _
  · simp only [weighJustificationAndFinalization, bind_ok_iff, liftAccessor_ok,
      pure, Except.pure, Except.ok.injEq] at weighed
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := weighed
    exact .of_eq

/-- Every epoch stage other than the attesting set update keeps every attesting-set read. -/
theorem setsKept_epochStage {stage : EpochStage} (other : stage ≠ .attestingSetUpdate)
    (computed : EpochStage.action config checks stage state = .ok after) :
    SetsKept state after := by
  have laws := setsKeptFrameCoreLaws (preset := preset) (fork := fork)
  have edge := EpochStage.action_cases.mp computed
  cases stage <;> simp only [EpochStage.Edge] at edge
  case attestingSetUpdate => exact absurd rfl other
  case justification => exact setsKept_processJustificationAndFinalization edge
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    exact .of_eq
  all_goals first
    | exact laws.processRewardsAndPenalties edge
    | exact laws.processRegistryUpdates edge
    | exact laws.processSlashings edge
    | exact laws.processEffectiveBalanceUpdates edge
    | exact laws.processSlashingsReset edge
    | (split at edge
       · first
         | exact laws.processInactivityUpdates edge
         | exact laws.processEth1DataReset edge
         | exact laws.processPendingConsolidations edge
         | exact laws.processHistoricalSummariesUpdate edge
         | exact laws.processSyncCommitteeUpdates edge
         | exact laws.processPtcWindow edge
         | exact laws.processPendingDepositsAtFork edge
         | (rw [processBuilderPendingPayments_eq edge]; exact .of_eq)
         | (simp only [Consensus.processProposerLookahead, bind_ok_iff, pure, Except.pure,
              Except.ok.injEq] at edge
            obtain ⟨_, _, _, _, rfl⟩ := edge
            exact .of_eq)
         | (subst edge; exact .of_eq)
       · first
         | exact laws.processHistoricalRootsUpdate edge
         | exact laws.processParticipationRecordUpdates edge
         | (subst edge; exact .refl _))

end EthLib.Consensus
