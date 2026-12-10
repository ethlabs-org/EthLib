module

public import EthLib.Consensus.Proofs.Transition.Invariants

/-!
# A block keeps the attesting sets

From PQ the attester sets are read through `getAttestingSet`, which reads the fork epoch and the
ring of sets. No step of a block writes either, so each step keeps every read (`SetsKept`).

The chain follows the retired attester-record frame step by step (cb7ff52e4).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- The two fields that `getAttestingSet` reads, with the core entry budget of the update. -/
private abbrev setsOf (s : BeaconState preset fork) :=
  (s.forkVersions.epoch, s.attestingSets, s.coreEntryBalance)

/-- A step keeps the fields that `getAttestingSet` reads. -/
private abbrev SetsSame (s t : BeaconState preset fork) : Prop := setsOf t = setsOf s

private theorem SetsSame.setsKept {s t : BeaconState preset fork} (same : SetsSame s t) :
    SetsKept s t :=
  ⟨congrArg Prod.fst same, congrArg (·.2.1) same⟩

private theorem setsSame_setValidator {index : ValidatorIndex} {validator : Validator}
    (set : state.setValidator index validator = .ok after) : SetsSame state after := by
  obtain ⟨_, rfl⟩ := setValidator_ok set
  rfl

private theorem setsSame_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) :
    SetsSame state after := by
  rw [increaseBalance_frame computed]

private theorem setsSame_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) :
    SetsSame state after := by
  obtain ⟨_, set⟩ := decreaseBalance_ok computed
  obtain ⟨_, rfl⟩ := setBalance_ok set
  rfl

private theorem setsSame_exitQueue {exitBalance : Gwei} {exitEpoch : Epoch}
    (computed : exitQueue config state exitBalance = .ok (after, exitEpoch)) :
    SetsSame state after := by
  unfold exitQueue at computed
  split at computed
  · obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps computed
    rfl
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨_, _, rfl, _⟩ := computed
    rfl

private theorem setsSame_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) :
    SetsSame state after := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · rfl
  · have chosen : SetsSame (removeValidatorPqRegistration state index) queued :=
      setsSame_exitQueue queue
    exact (setsSame_setValidator set).trans chosen

private theorem setsSame_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    SetsSame state after := by
  obtain ⟨run, rfl⟩ := slashValidator_ok computed
  rw [run.result_writes]
  have marked : SetsSame run.exited run.marked := setsSame_setValidator run.markedOk
  have slashed :
      SetsSame run.marked { run.marked with slashings := run.slashings } := rfl
  exact ((((setsSame_increaseBalance run.lastOk).trans
    (setsSame_increaseBalance run.raisedOk)).trans
    (setsSame_decreaseBalance run.loweredOk)).trans (slashed.trans marked)).trans
    (setsSame_initiateValidatorExit run.exitedOk)

/-- A proposer slashing keeps every attesting-set read. -/
private theorem setsSame_processProposerSlashing {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    SetsSame state after :=
  setsSame_slashValidator (slashValidator_of_processProposerSlashing computed)

private theorem setsSame_slashIfSlashable {step next : BeaconState preset fork × Bool}
    {index : ValidatorIndex} (computed : slashIfSlashable config step index = .ok next) :
    SetsSame step.1 next.1 := by
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps computed
  exact run.result_of slashedAny (P := fun t => SetsSame state t) rfl
    fun _ _ slashed => setsSame_slashValidator slashed

/-- An attester slashing keeps every attesting-set read. -/
private theorem setsSame_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    SetsSame state after := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  exact foldlM_ok_invariant (fun step => SetsSame state step.1)
    (fun _ _ _ before ok => (setsSame_slashIfSlashable ok).trans before)
    (show SetsSame state (state, false).1 from rfl) folded

private theorem setsSame_processDepositRequest {electra : .pectra ≤ fork}
    {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    SetsSame state after := by
  obtain ⟨_, _, _, rfl⟩ := processDepositRequest_fields computed
  rfl

private theorem setsSame_requestPartialWithdrawal {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    SetsSame state after := by
  simp only [Consensus.requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure]
    at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at computed
    obtain ⟨⟨churnedState, _⟩, churned, _, _, pending, appended, rfl⟩ := computed
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    rfl
  · cases computed
    rfl

private theorem setsSame_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    SetsSame state after := by
  rcases withdrawalRequest_cases computed with
    rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · rfl
  · exact setsSame_initiateValidatorExit exited
  · exact setsSame_requestPartialWithdrawal withdrawn

private theorem setsSame_queueExcessActiveBalance {electra : .pectra ≤ fork}
    {index : ValidatorIndex}
    (computed : queueExcessActiveBalance state electra index = .ok after) :
    SetsSame state after := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes computed
  rfl

private theorem setsSame_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    SetsSame state after := by
  rcases consolidationRequest_cases computed with rfl | ⟨_, _, _, switched⟩ |
    ⟨_, _, _, _, _, queued⟩
  · rfl
  · rcases switchToCompoundingValidator_run_or_credentials switched with
        ⟨run, rfl⟩ | ⟨rv, rc, rRead, rWrite⟩
    case inr => exact setsSame_setValidator rWrite
    exact (setsSame_queueExcessActiveBalance run.queuedOk).trans
      (setsSame_setValidator run.switchedOk)
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    show SetsSame state run.written
    exact (setsSame_setValidator run.writtenOk).trans rfl

private theorem setsSame_processVoluntaryExitRequest {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    SetsSame state after := by
  rcases processVoluntaryExitRequest_cases computed with rfl | ⟨_, exited⟩
  · rfl
  · exact setsSame_initiateValidatorExit exited

private theorem setsSame_foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s a t, step s a = .ok t → SetsSame s t) {xs : List α}
    (ok : xs.foldlM step state = .ok after) : SetsSame state after :=
  foldlM_ok_rel SetsSame (fun _ => rfl) (fun one two => two.trans one) keeps ok

private theorem setsSame_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    SetsSame state after := by
  have upToBuilders : ∀ {requests : ExecutionRequests preset fork}
      {settled deposited withdrawn consolidated builderDeposited exited},
      settleParentPayment state gloas = .ok settled →
      requests.deposits.data.toList.foldlM
        (processDepositRequest · (Nat.le_trans (by decide) gloas) ·) settled = .ok deposited →
      requests.withdrawals.data.toList.foldlM
        (processWithdrawalRequest config · (Nat.le_trans (by decide) gloas) ·) deposited =
        .ok withdrawn →
      requests.consolidations.data.toList.foldlM
        (processConsolidationRequest config · (Nat.le_trans (by decide) gloas) ·) withdrawn =
        .ok consolidated →
      (requests.builderDeposits gloas).data.toList.foldlM
        (processBuilderDepositRequest config checks · gloas ·) consolidated =
        .ok builderDeposited →
      (requests.builderExits gloas).data.toList.foldlM
        (processBuilderExitRequest config · gloas ·) builderDeposited = .ok exited →
      SetsSame state exited := fun {_ settled deposited withdrawn consolidated
        builderDeposited exited} settledOk depositsOk withdrawalsOk consolidationsOk buildersOk
        exitsOk => by
    have one : SetsSame state settled := by rw [settleParentPayment_eq settledOk]
    have two : SetsSame settled deposited :=
      setsSame_foldlM (fun _ _ _ ok => setsSame_processDepositRequest ok) depositsOk
    have three : SetsSame deposited withdrawn :=
      setsSame_foldlM (fun _ _ _ ok => setsSame_processWithdrawalRequest ok) withdrawalsOk
    have four : SetsSame withdrawn consolidated :=
      setsSame_foldlM (fun _ _ _ ok => setsSame_processConsolidationRequest ok) consolidationsOk
    have five : SetsSame consolidated builderDeposited :=
      setsSame_foldlM (fun _ _ _ ok => by
        obtain ⟨_, _, _, rfl⟩ := processBuilderDepositRequest_builders ok
        rfl) buildersOk
    have six : SetsSame builderDeposited exited := setsSame_foldlM (fun _ _ _ ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
      rfl) exitsOk
    exact six.trans (five.trans (four.trans (three.trans (two.trans one))))
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, -, _, _, _, _, _, _, _, _, _,
      settledOk, depositsOk, withdrawalsOk, consolidationsOk, buildersOk,
      exitsOk, -, -, rfl⟩ | ⟨-, pq, applied⟩
  · rfl
  · have kept := upToBuilders settledOk depositsOk withdrawalsOk consolidationsOk buildersOk
      exitsOk
    exact kept
  obtain ⟨_, _, _, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
    buildersOk, exitsOk, preregisteredOk, builderPreregisteredOk, requestedOk, -, rfl⟩ :=
    applyParentExecutionPayload_ok_of_pq pq applied
  have builders := upToBuilders settledOk depositsOk withdrawalsOk consolidationsOk buildersOk
    exitsOk
  have preregistered := setsSame_foldlM (fun _ _ _ ok => by
    obtain ⟨_, rfl⟩ := processValidatorPreregistrationRequest_eq ok
    rfl) preregisteredOk
  have builderPreregistered := setsSame_foldlM (fun _ _ _ ok => by
    obtain ⟨_, rfl⟩ := processBuilderPreregistrationRequest_eq ok
    rfl) builderPreregisteredOk
  have requested := setsSame_foldlM
    (fun _ _ _ ok => setsSame_processVoluntaryExitRequest ok) requestedOk
  exact requested.trans (builderPreregistered.trans (preregistered.trans builders))

private theorem setsSame_processBlockExecution {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    SetsSame state after :=
  processBlockExecution_of_writes SetsSame rfl (fun one two => two.trans one)
    (fun withdrawn => processWithdrawals_of SetsSame rfl
      (fun _ applied => applyExpectedWithdrawals_of_setters SetsSame (fun _ => rfl)
        (fun one two => two.trans one)
        (fun ok => by rw [applyWithdrawal_eq ok])
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) applied) withdrawn)
    (fun _ _ => rfl) computed

/-- The steps of a block before its operations keep every attesting-set read. -/
private theorem setsSame_operationsInput {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {input : BeaconState preset fork}
    (started : OperationsInput config checks engine state block input) :
    SetsSame state input :=
  started.step_of SetsSame (fun _ => rfl) (fun one two => two.trans one)
    (fun _ ok => setsSame_processParentExecutionPayload ok)
    (fun headed => by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
      rfl)
    (fun _ ok => setsSame_processBlockExecution ok)
    (fun revealed => by
      obtain ⟨_, rfl⟩ := processRandao_eq revealed
      rfl)
    (fun _ voted => by
      obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
      rw [← rest])

/-- An attestation keeps every attesting-set read. -/
private theorem setsSame_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    SetsSame state after := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    obtain ⟨_, _, _, raised, raisedOk, written⟩ := processAttestationAltair_writes computed
    rw [written]
    have participation : SetsSame state
        (setEpochParticipation state
          (attestation.data.target.epoch == getCurrentEpoch state) ‹_›) := by
      unfold setEpochParticipation
      split <;> rfl
    exact (setsSame_increaseBalance raisedOk).trans participation
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) computed
  have kept := recordPendingAttestation_ok recorded
  split at kept
  all_goals
    obtain ⟨_, rest⟩ := kept
    rw [← rest]

private theorem setsSame_addValidatorToRegistry {pubkey : BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount = .ok after) :
    SetsSame state after := by
  unfold addValidatorToRegistry at computed
  split at computed
  · simp only [addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at computed
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := computed
    rfl
  split at computed
  · cases computed
    rfl
  · cases computed

private theorem setsSame_applyPendingDeposit {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    SetsSame state after := by
  -- A registration of a new XMSS validator writes only the registrations.
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ |
    ⟨-, added, addedOk, rfl | ⟨_, _, _, rfl⟩ | ⟨_, _, _, -, -, -, -, written⟩⟩
  · rfl
  · exact setsSame_increaseBalance raised
  · exact setsSame_addValidatorToRegistry addedOk
  · exact (setsSame_addValidatorToRegistry addedOk :)
  -- An exit at once writes only the new validator.
  · exact (setsSame_setValidator written).trans (setsSame_addValidatorToRegistry addedOk)

private theorem setsSame_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    SetsSame state after := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  have kept : SetsSame { state with eth1DepositIndex := fun _ => next } after := by
    rcases applyDeposit_cases applied with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, ok⟩
    · rfl
    · rfl
    · have middle := setsSame_addValidatorToRegistry added
      exact middle
    · exact setsSame_applyPendingDeposit ok
  exact kept

private theorem setsSame_processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    SetsSame state after := by
  unfold processVoluntaryExit at computed
  simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok, liftSsz_ok] at computed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, exited⟩ := computed
  exact setsSame_initiateValidatorExit exited

private theorem setsSame_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    SetsSame state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok computed
  exact setsSame_setValidator run.nextOk

private theorem setsSame_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    SetsSame state after :=
  processExecutionRequests_step_of SetsSame (fun _ => rfl) (fun one two => two.trans one)
    (fun ok => setsSame_processDepositRequest ok) (fun ok => setsSame_processWithdrawalRequest ok)
    (fun ok => setsSame_processConsolidationRequest ok) computed

/-- A block keeps every attesting-set read: none of its steps writes one. -/
private theorem setsSame_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    SetsSame state after := by
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput computed
  obtain ⟨_, _, _, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds_of SetsSame (fun _ => rfl) (fun one two => two.trans one)
      (fun ok => setsSame_processDeposit ok) (fun ok => setsSame_processVoluntaryExit ok)
      (fun ok => setsSame_processBlsToExecutionChange ok)
      (fun ok => setsSame_processExecutionRequests ok) operated
  have tail : SetsSame last after := by
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      rfl
    · cases synced
      rfl
  have proposed := setsSame_foldlM (fun _ _ _ ok => setsSame_processProposerSlashing ok)
    proposersOk
  have slashed := setsSame_foldlM (fun _ _ _ ok => setsSame_processAttesterSlashing ok)
    slashingsOk
  have attested := setsSame_foldlM (fun _ _ _ ok => setsSame_processAttestation ok) attestedOk
  exact tail.trans (rest.trans (attested.trans (slashed.trans (proposed.trans
    (setsSame_operationsInput started)))))


/-- An attestation keeps every attesting-set read. -/
theorem setsKept_processAttestation {parentSlot : Slot} {attestation : Attestation preset fork}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    SetsKept state after :=
  (setsSame_processAttestation computed).setsKept

/-- A block keeps every attesting-set read: no step of it writes the fork epoch or the sets. -/
theorem setsKept_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    SetsKept state after :=
  (setsSame_processBlock computed).setsKept

/-- A block keeps the core entry budget: only the epoch's attesting-set update writes it. -/
theorem processBlock_coreEntryBalance {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    after.coreEntryBalance = state.coreEntryBalance :=
  congrArg (·.2.2) (setsSame_processBlock computed)

/-- The steps of a block before its operations keep every attesting-set read. -/
theorem setsKept_operationsInput {block : BeaconBlock preset fork} {input : BeaconState preset fork}
    (started : OperationsInput config checks engine state block input) : SetsKept state input :=
  (setsSame_operationsInput started).setsKept

/-- A proposer slashing keeps every attesting-set read. -/
theorem setsKept_processProposerSlashing {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    SetsKept state after :=
  (setsSame_processProposerSlashing computed).setsKept

/-- An attester slashing keeps every attesting-set read. -/
theorem setsKept_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    SetsKept state after :=
  (setsSame_processAttesterSlashing computed).setsKept

/-- A deposit keeps every attesting-set read. -/
theorem setsKept_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    SetsKept state after :=
  (setsSame_processDeposit computed).setsKept

/-- A voluntary exit keeps every attesting-set read. -/
theorem setsKept_processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    SetsKept state after :=
  (setsSame_processVoluntaryExit computed).setsKept

/-- A change of withdrawal credentials keeps every attesting-set read. -/
theorem setsKept_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    SetsKept state after :=
  (setsSame_processBlsToExecutionChange computed).setsKept

/-- From Electra and before Gloas, the execution requests of a block keep every attesting-set read.
-/
theorem setsKept_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    SetsKept state after :=
  (setsSame_processExecutionRequests computed).setsKept

end EthLib.Consensus
