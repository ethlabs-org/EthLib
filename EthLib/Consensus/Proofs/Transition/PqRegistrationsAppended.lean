module

public import EthLib.Consensus.Proofs.HonestBlockAttestations
public import EthLib.Consensus.Proofs.Transition.BlockStep
public import EthLib.Consensus.Proofs.Transition.BuilderPayments
public import EthLib.Consensus.Proofs.Transition.BuilderRequests
public import EthLib.Consensus.Proofs.Transition.EpochJustification
public import EthLib.Consensus.Proofs.Transition.FfgSlackChain
public import EthLib.Consensus.Proofs.Transition.PqDeposits
public import EthLib.Consensus.Proofs.Transition.PqRegistrations
public import EthLib.Consensus.Proofs.Transition.PqReserveExit
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoad

/-!
# Proofs: from PQ, the registrations of validators only grow at their end

Within one fork a block keeps the registrations, and slots append them for new validators only.

So each validator of a state reads the same XMSS key in every later state of the fork.
-/
@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-! ## The relations -/

/-- From PQ two states hold the same registrations. -/
def RegistrationsKept (state after : BeaconState preset fork) : Prop :=
  .pq ≤ fork → after.validatorPqRegistrations = state.validatorPqRegistrations

/-- From PQ the registrations of a later state are those of an earlier one, then more.

Each added registration is for an index at or past the registry of the earlier state.

An epoch adds one when a pending deposit seats a new validator, at the index of that validator.
-/
def RegistrationsAppended (state after : BeaconState preset fork) : Prop :=
  ∀ pq : .pq ≤ fork, ∃ added : List ValidatorPQRegistration,
    (after.validatorPqRegistrations (Nat.le_trans (by decide) pq)).data.toList =
      (state.validatorPqRegistrations (Nat.le_trans (by decide) pq)).data.toList ++ added ∧
    ∀ r ∈ added, state.validators.data.size ≤ r.validatorIndex.toNat

theorem RegistrationsKept.refl (state : BeaconState preset fork) :
    RegistrationsKept state state := fun _ => rfl

theorem RegistrationsKept.trans {middle : BeaconState preset fork}
    (one : RegistrationsKept state middle) (two : RegistrationsKept middle after) :
    RegistrationsKept state after := fun pq => (two pq).trans (one pq)

/-- Before PQ there is nothing to keep. -/
theorem RegistrationsKept.of_lt_pq (before : fork < .pq) : RegistrationsKept state after :=
  fun pq => absurd pq (Nat.not_le_of_lt before)

theorem RegistrationsAppended.refl (state : BeaconState preset fork) :
    RegistrationsAppended state state := fun _ => ⟨[], by simp, by simp⟩

/-- Two appends chain when the registry does not shrink between them. -/
theorem RegistrationsAppended.trans {middle : BeaconState preset fork}
    (one : RegistrationsAppended state middle) (two : RegistrationsAppended middle after)
    (grows : state.validators.data.size ≤ middle.validators.data.size) :
    RegistrationsAppended state after := fun pq => by
  obtain ⟨first, firstEq, firstFresh⟩ := one pq
  obtain ⟨second, secondEq, secondFresh⟩ := two pq
  refine ⟨first ++ second, by rw [secondEq, firstEq, List.append_assoc], fun r member => ?_⟩
  rcases List.mem_append.mp member with old | new
  · exact firstFresh r old
  · exact Nat.le_trans grows (secondFresh r new)

theorem RegistrationsAppended.of_kept (kept : RegistrationsKept state after) :
    RegistrationsAppended state after := fun pq => ⟨[], by rw [kept pq]; simp, by simp⟩

/-- From PQ a validator of the earlier state reads the same XMSS key in the later state.

The key is the data of the first registration at its index, and the added ones come last. -/
theorem getValidatorXmssPubkey_eq_of_appended (appended : RegistrationsAppended state after)
    (pq : .pq ≤ fork) {index : ValidatorIndex}
    (inside : index.toNat < state.validators.data.size) :
    getValidatorXmssPubkey after (Nat.le_trans (by decide) pq) index =
      getValidatorXmssPubkey state (Nat.le_trans (by decide) pq) index := by
  obtain ⟨added, eq, fresh⟩ := appended pq
  unfold getValidatorXmssPubkey
  rw [← Array.find?_toList, ← Array.find?_toList, eq, List.find?_append]
  cases found : List.find? (fun r => r.validatorIndex == index)
      (state.validatorPqRegistrations (Nat.le_trans (by decide) pq)).data.toList with
  | some r => rfl
  | none =>
    -- No added registration is at the index, since each is past the registry.
    have none : List.find? (fun r => r.validatorIndex == index) added = none := by
      rw [List.find?_eq_none]
      intro r member same
      have := fresh r member
      rw [beq_iff_eq.mp same] at this
      omega
    simp [none]

/-- The last fork is PQ. -/
private theorem eq_pq_of_pq_le (pq : .pq ≤ fork) : fork = .pq := by
  cases fork <;> first | rfl | exact absurd pq (by decide)

/-! ## The mutators -/

theorem registrationsKept_setValidatorAt {position : Nat} {validator : Validator}
    (set : state.setValidatorAt position validator = .ok after) :
    RegistrationsKept state after := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  exact fun _ => rfl

theorem registrationsKept_setValidator {index : ValidatorIndex} {validator : Validator}
    (set : state.setValidator index validator = .ok after) : RegistrationsKept state after :=
  registrationsKept_setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])

theorem registrationsKept_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : RegistrationsKept state after := by
  obtain ⟨_, set⟩ := increaseBalance_ok computed
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact fun _ => rfl

theorem registrationsKept_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : RegistrationsKept state after := by
  obtain ⟨_, set⟩ := decreaseBalance_ok computed
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact fun _ => rfl

/-- From PQ an exit keeps the registrations: `removeValidatorPqRegistration` removes nothing. -/
theorem registrationsKept_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) :
    RegistrationsKept state after := by
  intro pq
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · rfl
  obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
  rw [registrationsKept_setValidator set pq]
  funext heze
  simp [pq]

/-- The steps of an epoch other than the pending deposits keep the registrations from PQ. -/
theorem registrationsKeptLaws : EpochStepLaws (@RegistrationsKept preset fork) where
  refl := RegistrationsKept.refl
  trans := RegistrationsKept.trans
  setValidatorAt set _ _ _ _ _ := registrationsKept_setValidatorAt set
  increaseBalance := registrationsKept_increaseBalance
  decreaseBalance := registrationsKept_decreaseBalance
  initiateValidatorExit := registrationsKept_initiateValidatorExit
  bookConsolidation _ _ _ _ _ _ _ _ _ _ _ := rfl
  eth1DataVotes _ _ _ := rfl
  inactivityScores _ _ _ := rfl
  slashings _ _ _ := rfl
  randaoMixes _ _ _ := rfl
  historicalRoots _ _ _ := rfl
  historicalSummaries _ _ _ := rfl
  participationRecords _ _ := rfl
  pendingConsolidations _ _ _ := rfl
  syncCommittees _ _ _ _ := rfl
  proposerLookahead _ _ _ := rfl
  ptcWindow _ _ _ := rfl
  preregistrationExpiry _ _ _ := rfl

/-! ## Epochs -/

/-- The registry does not shrink, and the registrations grow at their end for new indices. -/
private def Grows (state after : BeaconState preset fork) : Prop :=
  state.validators.data.size ≤ after.validators.data.size ∧ RegistrationsAppended state after

private theorem Grows.refl (state : BeaconState preset fork) : Grows state state :=
  ⟨Nat.le_refl _, .refl _⟩

private theorem Grows.trans {middle : BeaconState preset fork} (one : Grows state middle)
    (two : Grows middle after) : Grows state after :=
  ⟨Nat.le_trans one.1 two.1, one.2.trans two.2 one.1⟩

/-- A step that keeps the size of the registry and the registrations. -/
private theorem Grows.of_kept (kept : LoadKept state after ∧ RegistrationsKept state after) :
    Grows state after :=
  ⟨Nat.le_of_eq kept.1.1.symm, .of_kept kept.2⟩

/-- A step that keeps the registry and the registrations. -/
private theorem Grows.of_validators (validators : after.validators = state.validators := by rfl)
    (registrations : after.validatorPqRegistrations = state.validatorPqRegistrations := by rfl) :
    Grows state after :=
  ⟨by rw [validators], .of_kept fun _ => registrations⟩

/-- The steps of an epoch other than the deposits keep the registry size and the registrations. -/
private theorem keptLaws :
    EpochStepLaws (fun state after : BeaconState preset fork =>
      LoadKept state after ∧ RegistrationsKept state after) :=
  loadKeptLaws.and registrationsKeptLaws

/-- A new validator keeps the registrations. -/
private theorem registrations_addValidatorToRegistry {pubkey : Cryptography.Bls.BLSPubkey}
    {credentials : Bytes32} {amount : Gwei}
    (added : addValidatorToRegistry state pubkey credentials amount = .ok after) :
    after.validatorPqRegistrations = state.validatorPqRegistrations := by
  unfold addValidatorToRegistry at added
  split at added
  · simp only [addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at added
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := added
    rfl
  split at added
  · cases added
    rfl
  · cases added

/-- From PQ a pending deposit grows the registry, and registers at most its new validator. -/
private theorem grows_applyPendingDepositPq {pq : .pq ≤ fork} {deposit : PendingDeposit}
    (computed : applyPendingDepositPq config checks state pq deposit = .ok after) :
    Grows state after := by
  unfold applyPendingDepositPq at computed
  dsimp only at computed
  split at computed
  · -- A known key: the balance rises, then a replacement may book its validator.
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, top⟩ := computed
    unfold PqDeposits.applyTopUp at top
    obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp top
    obtain ⟨_, _, rest⟩ := bind_ok_iff.mp rest
    have raised := Grows.of_kept (keptLaws.increaseBalance credit)
    dsimp only at rest
    split at rest
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨_, _, _, _, ⟨_, _⟩, replace, rfl⟩ := rest
      exact raised.trans (.of_kept (keptLaws.toEpochBaseLaws.pqReplace (pq := pq) replace).1)
    · cases rest
      exact raised
  · obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp computed
    cases creates
    · cases rest
      exact .refl _
    simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
    obtain ⟨index, indexOk, added, add, v, found, branch⟩ := rest
    -- The new validator joins the end of the registry, at the index.
    have pushed := addValidatorToRegistry_validators_eq_push add
    have kept := registrations_addValidatorToRegistry add
    have atEnd := (getIndexForNewValidator_ok_iff.mp indexOk).2
    have first : Grows state added :=
      ⟨by rw [pushed, Array.size_push]; omega, .of_kept fun _ => kept⟩
    -- A new validator that takes no seat starts to exit at once.
    have fastExit {t} (exit : (do
        let w ← liftAccessor (liftArith (Uint64.addChecked (getCurrentEpoch state)
          config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
        liftAccessor (added.setValidator index
          { v with exitEpoch := getCurrentEpoch state, withdrawableEpoch := w })) = .ok t) :
        Grows added t := by
      simp only [bind_ok_iff, liftAccessor_ok] at exit
      obtain ⟨_, _, set⟩ := exit
      have registrations := registrationsKept_setValidator set
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      exact ⟨Nat.le_of_eq (sameSizes_putValidator _ inside _).1.symm, .of_kept registrations⟩
    split at branch
    · simp only [bind_ok_iff, liftAccessor_ok] at branch
      obtain ⟨_, _, ⟨scheduled, won⟩, replace, finish⟩ := branch
      cases won
      · exact first.trans (fastExit finish)
      cases finish
      -- A seat registers the XMSS key at the index of the new validator, past the old registry.
      obtain ⟨size, _⟩ := keptLaws.toEpochBaseLaws.pqReplace (pq := pq) replace
      refine ⟨?_, fun pq' => ⟨[⟨index, PqDepositIdentity.depositPqData deposit⟩], ?_, ?_⟩⟩
      · rw [show (PqDepositIdentity.registerDepositIdentity scheduled _ index
          deposit).validators = scheduled.validators from rfl, size.1.1, pushed, Array.size_push]
        omega
      · simp [PqDepositIdentity.registerDepositIdentity,
          PqDeposits.replaceSmallest_registrations replace, kept]
      · simp [atEnd]
    · exact first.trans (fastExit branch)

/-- Before PQ a pending deposit grows the registry and keeps the registrations. -/
private theorem grows_applyPendingDeposit {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    Grows state after := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact .refl _
  · exact .of_kept (keptLaws.increaseBalance raised)
  · refine ⟨?_, .of_kept fun _ => registrations_addValidatorToRegistry added⟩
    rw [addValidatorToRegistry_validators_eq_push added, Array.size_push]
    omega

/-- The pending deposits of an epoch, with the applicator of their fork. -/
private theorem grows_processPendingDepositsAtFork {electra : .pectra ≤ fork}
    (computed : processPendingDepositsAtFork config checks state electra = .ok after) :
    Grows state after := by
  unfold processPendingDepositsAtFork at computed
  split at computed
  · exact processPendingDeposits_of Grows Grows.refl Grows.trans
      (fun ok => grows_applyPendingDepositPq ok) (fun _ _ _ => .of_validators) computed
  · exact processPendingDeposits_of Grows Grows.refl Grows.trans
      (fun ok => grows_applyPendingDeposit ok) (fun _ _ _ => .of_validators) computed

/-- An epoch grows the registry and appends registrations for new validators only. -/
private theorem grows_processEpoch
    (computed : processEpoch config checks state = .ok after) : Grows state after := by
  refine (processEpoch_trace computed).transport Grows Grows.refl
    (fun one two => one.trans two) fun stage _ _ _ ok => ?_
  have edge := EpochStage.action_cases.mp ok
  cases stage
  case justification =>
    simp only [EpochStage.Edge] at edge
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
    · exact .refl _
    · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
      exact .of_validators (by rw [← rest]) (by rw [← rest])
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact grows_processPendingDepositsAtFork edge
    · exact edge ▸ .refl _
  case payments =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
      exact .of_validators
    · exact edge ▸ .refl _
  case participation =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact edge ▸ .of_validators
    · exact .of_kept (keptLaws.processParticipationRecordUpdates edge)
  all_goals exact .of_kept (keptLaws.epochEdge (by simp) ok)

/-- A slot grows the registry and appends registrations for new validators only. -/
private theorem grows_advanceSlot (computed : advanceSlot config checks state = .ok after) :
    Grows state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have first : Grows state run.cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact .of_validators
  have second : Grows run.cached run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact grows_processEpoch epochedOk
    · rw [same]
      exact .refl _
  exact first.trans (second.trans .of_validators)

/-- Slots append registrations only for validators that they add. -/
theorem registrationsAppended_processSlots {slot : Slot}
    (computed : processSlots config checks state slot = .ok after) :
    RegistrationsAppended state after := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, -, advanced⟩ := computed
  have steps : ∀ (count : Nat) {state after : BeaconState preset fork},
      advanceSlots config checks count state = .ok after → Grows state after := by
    intro count
    induction count with
    | zero =>
      intro state after ok
      simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at ok
      subst ok
      exact .refl _
    | succ count ih =>
      intro state after ok
      simp only [advanceSlots, bind_ok_iff] at ok
      obtain ⟨next, nextOk, rest⟩ := ok
      exact (grows_advanceSlot nextOk).trans (ih rest)
  exact (steps _ advanced).2

/-! ## The requests of a parent payload -/

private theorem registrationsKept_initiateReserveExit {forkEpoch : Epoch}
    {index : ValidatorIndex}
    (computed : PqDeposits.initiateReserveExit forkEpoch state index = .ok (after, true)) :
    RegistrationsKept state after := by
  obtain ⟨_, _, _, _, set⟩ := PqDeposits.initiateReserveExit_success computed
  exact registrationsKept_setValidator set

private theorem registrationsKept_processDepositRequest {electra : .pectra ≤ fork}
    {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    RegistrationsKept state after := by
  intro _
  -- The start of the requests is the only other write.
  have record (s : BeaconState preset fork) :
      (recordDepositRequestsStart s request.index).validatorPqRegistrations =
        s.validatorPqRegistrations := by
    obtain ⟨_, eq⟩ := recordDepositRequestsStart_eq (state := s) (index := request.index)
    rw [eq]
  unfold processDepositRequest at computed
  simp only [pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; rfl)
    | (obtain ⟨_, rfl⟩ := addPendingDeposit_eq (liftAccessor_ok.mp computed)
       exact record _)

private theorem registrationsKept_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    RegistrationsKept state after := by
  rcases withdrawalRequest_cases computed with rfl | ⟨-, _, -, reserve⟩ | ⟨_, _, _, exited⟩ |
    ⟨_, _, _, _, withdrawn⟩
  · exact .refl _
  · exact registrationsKept_initiateReserveExit reserve
  · exact registrationsKept_initiateValidatorExit exited
  · intro _
    simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure]
      at withdrawn
    obtain ⟨_, _, _, _, withdrawn⟩ := withdrawn
    split at withdrawn
    · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at withdrawn
      obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := withdrawn
      obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
      rfl
    · cases withdrawn
      rfl

private theorem registrationsKept_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    RegistrationsKept state after := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, _, queued⟩
  · exact .refl _
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    obtain ⟨_, queuedEq⟩ := queueExcessActiveBalance_writes run.queuedOk
    refine (registrationsKept_setValidator run.switchedOk).trans fun _ => ?_
    rw [show run.result = run.queued from rfl, queuedEq]
  · intro pq
    obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    have written := registrationsKept_setValidator run.writtenOk pq
    funext heze
    simp only [pq, ↓reduceIte, written]

private theorem registrationsKept_processVoluntaryExitRequest {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    RegistrationsKept state after := by
  rcases processVoluntaryExitRequest_cases computed with rfl | ⟨_, reserve⟩ | ⟨_, exited⟩
  · exact .refl _
  · exact registrationsKept_initiateReserveExit reserve
  · exact registrationsKept_initiateValidatorExit exited

/-- From PQ the payload of the parent keeps the registrations.

Its deposit requests only queue deposits, and its exits and preregistrations register none. -/
theorem registrationsKept_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    RegistrationsKept state after := by
  intro pq
  have laws : KeptLaws (@RegistrationsKept preset fork) :=
    ⟨RegistrationsKept.refl, RegistrationsKept.trans⟩
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ | ⟨-, before, -⟩ |
    ⟨-, -, applied⟩
  · rfl
  · exact absurd pq (Nat.not_le_of_lt before)
  obtain ⟨settled, _, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk, consolidationsOk,
    buildersOk, exitsOk, preregisteredOk, requestedOk, -, rfl⟩ :=
    applyParentExecutionPayload_ok_of_pq pq applied
  have first : RegistrationsKept state settled := fun _ => by
    rw [settleParentPayment_eq settledOk]
  have kept := first.trans <|
    (laws.foldlM (fun _ _ _ ok => registrationsKept_processDepositRequest ok) depositsOk).trans <|
    (laws.foldlM (fun _ _ _ ok => registrationsKept_processWithdrawalRequest ok)
      withdrawalsOk).trans <|
    (laws.foldlM (fun _ _ _ ok => registrationsKept_processConsolidationRequest ok)
      consolidationsOk).trans <|
    (laws.foldlM (fun _ _ _ ok => by
      obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
      exact .refl _) buildersOk).trans <|
    (laws.foldlM (fun _ _ _ ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
      exact .refl _) exitsOk).trans <|
    (laws.foldlM (fun _ _ _ ok => by
      obtain ⟨_, rfl⟩ := processValidatorPreregistrationRequest_eq ok
      exact .refl _) preregisteredOk).trans <|
    laws.foldlM (fun _ _ _ ok => registrationsKept_processVoluntaryExitRequest ok) requestedOk
  exact kept pq

/-! ## Blocks -/

/-- The withdrawals of a block change balances and the withdrawal queues only. -/
private theorem registrationsKept_processWithdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) :
    RegistrationsKept state after :=
  processWithdrawals_of RegistrationsKept (.refl _) (fun _ applied =>
    applyExpectedWithdrawals_of_setters RegistrationsKept RegistrationsKept.refl
      RegistrationsKept.trans (fun withdrawn => by
        unfold applyWithdrawal at withdrawn
        split at withdrawn
        · obtain ⟨_, _, set⟩ := bind_ok_iff.mp withdrawn
          obtain ⟨_, rfl⟩ := setBuilder_ok set
          exact fun _ => rfl
        · exact registrationsKept_decreaseBalance withdrawn)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) applied) computed

/-- The steps of a block before its operations keep the registrations from PQ. -/
theorem registrationsKept_blockInputLaws :
    BlockInputLaws config checks (@RegistrationsKept preset fork) where
  refl := RegistrationsKept.refl
  trans := RegistrationsKept.trans
  parentPayload := registrationsKept_processParentExecutionPayload
  header headed := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
    exact fun _ => rfl
  execution executed := processBlockExecution_of_writes RegistrationsKept (.refl _)
    RegistrationsKept.trans registrationsKept_processWithdrawals (fun _ _ _ => rfl) executed
  randao revealed := by
    obtain ⟨_, rfl⟩ := processRandao_eq revealed
    exact fun _ => rfl
  eth1 := fun {_ _ before _} _ => .of_lt_pq (Nat.lt_trans before (by decide))

/-- The steps of a block before its operations keep the registrations from PQ. -/
theorem OperationsInput.registrationsKept {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    (started : OperationsInput config checks engine state block after) :
    RegistrationsKept state after :=
  registrationsKept_blockInputLaws.walk started

/-- The operations of a block keep the registrations from PQ. -/
theorem registrationsKept_blockOperationLaws :
    BlockOperationLaws config checks (@RegistrationsKept preset fork) where
  refl := RegistrationsKept.refl
  trans := RegistrationsKept.trans
  proposerSlashing ok pq := by
    obtain rfl := eq_pq_of_pq_le pq
    exact pqRegistrationsKept_processProposerSlashing ok
  attesterSlashing ok pq := by
    obtain rfl := eq_pq_of_pq_le pq
    exact pqRegistrationsKept_processAttesterSlashing ok
  attestation ok pq := by
    obtain rfl := eq_pq_of_pq_le pq
    exact pqRegistrationsKept_processAttestation ok
  deposit := fun {_ _ before _} _ => .of_lt_pq (Nat.lt_trans before (by decide))
  initiateValidatorExit := registrationsKept_initiateValidatorExit
  setValidatorAt _ set _ _ := registrationsKept_setValidatorAt set
  executionRequests := fun {_ _ _ electra} _ => .of_lt_pq (Nat.lt_trans electra.2 (by decide))

/-- A block keeps the registrations from PQ. -/
theorem registrationsKept_processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    RegistrationsKept state after :=
  registrationsKept_blockOperationLaws.processBlock (fun started => started.registrationsKept)
    (fun {_ _ during _} _ => .of_lt_pq during.2) computed

/-- The state where a block checks an indexed attestation keeps the registrations of its input.

The steps between them are slashings and attestations. -/
theorem AttestationSite.registrationsKept {input checked : BeaconState preset fork}
    {body : BeaconBlockBody preset fork} {parentSlot : Slot}
    {indexed : IndexedAttestation preset fork}
    (site : AttestationSite config checks input body parentSlot checked indexed) :
    RegistrationsKept input checked := by
  have laws := registrationsKept_blockOperationLaws (config := config) (checks := checks)
    (preset := preset) (fork := fork)
  have folds {α : Type} {step : BeaconState preset fork → α → Except TransitionError _}
      (each : ∀ {s x t}, step s x = .ok t → RegistrationsKept s t) {items : List α}
      {s t : BeaconState preset fork} (ok : items.foldlM step s = .ok t) :
      RegistrationsKept s t :=
    foldlM_ok_rel RegistrationsKept laws.refl laws.trans (fun _ _ _ ok => each ok) ok
  cases site with
  | slashing _ proposers earlier =>
    exact (folds laws.proposerSlashing proposers).trans (folds laws.attesterSlashing earlier)
  | attestation _ proposers slashings earlier processed =>
    have mid := (folds laws.proposerSlashing proposers).trans <|
      (folds laws.attesterSlashing slashings).trans (folds laws.attestation earlier)
    -- Before Altair the check runs after the attestation, on the state that it returns.
    split
    · exact mid
    · exact mid.trans (laws.attestation processed)

end EthLib.Consensus
