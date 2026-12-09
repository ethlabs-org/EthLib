module

public import EthLib.Consensus.Proofs.Transition.BlockStep
public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
public import EthLib.Consensus.Xmss
import EthLib.Consensus.Proofs.Transition.BuilderPayments
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.EpochJustification
import EthLib.Consensus.Proofs.Transition.ParentPayload
import EthLib.Consensus.Proofs.Transition.PqRegistrations
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.Withdrawals

/-!
# Proofs: from PQ the validator registrations only grow

From PQ no step removes or rewrites the PQ registration of a validator.

A block keeps the registrations.
An epoch appends a registration only for a validator that it adds to the registry.

So from PQ each validator of a state has the same XMSS key in every later state of the run.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- From PQ, the registrations of a later state are those of an earlier state, then registrations
of validators that the earlier state did not hold.

The registry does not shrink. -/
def RegistrationsAppend (s t : BeaconState preset fork) : Prop :=
  s.validators.data.size ≤ t.validators.data.size ∧
    ∀ pq : .pq ≤ fork, ∃ extra : List ValidatorPQRegistration,
      (t.validatorPqRegistrations (Nat.le_trans (by decide) pq)).data.toList =
        (s.validatorPqRegistrations (Nat.le_trans (by decide) pq)).data.toList ++ extra ∧
      ∀ r ∈ extra, s.validators.data.size ≤ r.validatorIndex.toNat

namespace RegistrationsAppend

theorem refl (s : BeaconState preset fork) : RegistrationsAppend s s :=
  ⟨Nat.le_refl _, fun _ => ⟨[], by simp, by simp⟩⟩

theorem trans {s m t : BeaconState preset fork} (one : RegistrationsAppend s m)
    (two : RegistrationsAppend m t) : RegistrationsAppend s t := by
  refine ⟨Nat.le_trans one.1 two.1, fun pq => ?_⟩
  obtain ⟨first, firstEq, firstFresh⟩ := one.2 pq
  obtain ⟨second, secondEq, secondFresh⟩ := two.2 pq
  refine ⟨first ++ second, by rw [secondEq, firstEq, List.append_assoc], fun r mem => ?_⟩
  rcases List.mem_append.mp mem with early | late
  · exact firstFresh r early
  · exact Nat.le_trans one.1 (secondFresh r late)

/-- A step that keeps the registrations from PQ, and does not shrink the registry. -/
theorem of_eq {s t : BeaconState preset fork}
    (size : s.validators.data.size ≤ t.validators.data.size)
    (same : .pq ≤ fork → t.validatorPqRegistrations = s.validatorPqRegistrations) :
    RegistrationsAppend s t :=
  ⟨size, fun pq => ⟨[], by rw [same pq, List.append_nil], by simp⟩⟩

/-- From PQ, a validator of the earlier state has the same XMSS key in the later state. -/
theorem xmssPubkey_eq {s t : BeaconState preset fork} (kept : RegistrationsAppend s t)
    (pq : .pq ≤ fork) {index : ValidatorIndex} (inside : index.toNat < s.validators.data.size) :
    getValidatorXmssPubkey t (Nat.le_trans (by decide) pq) index =
      getValidatorXmssPubkey s (Nat.le_trans (by decide) pq) index := by
  obtain ⟨extra, extended, fresh⟩ := kept.2 pq
  -- No new registration names the index, so the first one that does is the old one.
  have none : extra.find? (·.validatorIndex == index) = none := by
    refine List.find?_eq_none.mpr fun r mem named => ?_
    have bound := fresh r mem
    rw [beq_iff_eq.mp named] at bound
    omega
  have found : (t.validatorPqRegistrations (Nat.le_trans (by decide) pq)).data.find?
      (·.validatorIndex == index) =
      (s.validatorPqRegistrations (Nat.le_trans (by decide) pq)).data.find?
        (·.validatorIndex == index) := by
    rw [← Array.find?_toList, ← Array.find?_toList, extended, List.find?_append, none,
      Option.or_none]
  unfold getValidatorXmssPubkey
  rw [found]

end RegistrationsAppend

/-! ## The steps that keep the registrations -/

section Steps

variable {s t : BeaconState preset fork}

private theorem regs_setValidatorAt {position : Nat} {validator : Validator}
    (set : s.setValidatorAt position validator = .ok t) :
    t.validatorPqRegistrations = s.validatorPqRegistrations := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  rfl

private theorem regs_setValidator {index : ValidatorIndex} {validator : Validator}
    (set : s.setValidator index validator = .ok t) :
    t.validatorPqRegistrations = s.validatorPqRegistrations := by
  rw [setValidator_eq_setValidatorAt] at set
  exact regs_setValidatorAt set

private theorem size_setValidator {index : ValidatorIndex} {validator : Validator}
    (set : s.setValidator index validator = .ok t) :
    t.validators.data.size = s.validators.data.size := by
  rw [setValidator_eq_setValidatorAt] at set
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  exact (sameSizes_putValidator s inside _).1

private theorem regs_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance s index delta = .ok t) :
    t.validatorPqRegistrations = s.validatorPqRegistrations := by
  obtain ⟨_, set⟩ := increaseBalance_ok computed
  obtain ⟨_, rfl⟩ := setBalance_ok set
  rfl

private theorem regs_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance s index delta = .ok t) :
    t.validatorPqRegistrations = s.validatorPqRegistrations := by
  obtain ⟨_, set⟩ := decreaseBalance_ok computed
  obtain ⟨_, rfl⟩ := setBalance_ok set
  rfl

/-- From PQ an exit keeps the registrations: `removeValidatorPqRegistration` removes nothing. -/
private theorem regs_initiateValidatorExit (pq : .pq ≤ fork) {index : ValidatorIndex}
    (computed : initiateValidatorExit config s index = .ok t) :
    t.validatorPqRegistrations = s.validatorPqRegistrations := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · rfl
  rw [regs_setValidator set]
  have removed : (removeValidatorPqRegistration s index).validatorPqRegistrations =
      s.validatorPqRegistrations := by
    funext heze
    simp [pq]
  rw [← removed]
  unfold exitQueue at queue
  split at queue
  · obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps queue
    rfl
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at queue
    obtain ⟨_, _, rfl, _⟩ := queue
    rfl

private theorem regs_slashValidator (pq : .pq ≤ fork) {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config s slashedIndex whistleblowerIndex = .ok t) :
    t.validatorPqRegistrations = s.validatorPqRegistrations := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  have last : t.validatorPqRegistrations = run.last.validatorPqRegistrations := by
    rw [done, run.result_writes]
  rw [last, regs_increaseBalance run.lastOk, regs_increaseBalance run.raisedOk,
    regs_decreaseBalance run.loweredOk]
  change run.marked.validatorPqRegistrations = _
  rw [regs_setValidator run.markedOk, regs_initiateValidatorExit pq run.exitedOk]

private theorem regs_processWithdrawalRequest (pq : .pq ≤ fork) {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config s electra request = .ok t) :
    t.validatorPqRegistrations = s.validatorPqRegistrations := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, partialOk⟩
  · rfl
  · exact regs_initiateValidatorExit pq exited
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at partialOk
  obtain ⟨_, _, _, _, rest⟩ := partialOk
  split at rest
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at rest
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := rest
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    rfl
  · cases rest
    rfl

private theorem regs_processConsolidationRequest (pq : .pq ≤ fork) {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (ok : processConsolidationRequest config s electra request = .ok t) :
    t.validatorPqRegistrations = s.validatorPqRegistrations := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switch⟩ | ⟨_, _, _, _, _, queue⟩
  · rfl
  · rcases switchToCompoundingValidator_run_or_credentials switch with
        ⟨run, rfl⟩ | ⟨rv, rc, rRead, rWrite⟩
    case inr => exact regs_setValidator rWrite
    obtain ⟨_, written⟩ := queueExcessActiveBalance_writes run.queuedOk
    have switched := regs_setValidator run.switchedOk
    change run.queued.validatorPqRegistrations = _
    rw [written]
    exact switched
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queue
    have written := regs_setValidator run.writtenOk
    funext heze
    simp only [pq, ↓reduceIte]
    exact congrFun written heze

private theorem regs_processVoluntaryExitRequest (pq : .pq ≤ fork)
    {request : VoluntaryExitRequest}
    (ok : processVoluntaryExitRequest config s pq request = .ok t) :
    t.validatorPqRegistrations = s.validatorPqRegistrations := by
  rcases processVoluntaryExitRequest_cases ok with rfl | ⟨_, exited⟩
  · rfl
  · exact regs_initiateValidatorExit pq exited

/-- The relation of two states with the same registrations. -/
private abbrev SameRegs (a b : BeaconState preset fork) : Prop :=
  b.validatorPqRegistrations = a.validatorPqRegistrations

private theorem regs_fold {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ a x b, step a x = .ok b → SameRegs a b) {items : List α}
    (computed : items.foldlM step s = .ok t) : SameRegs s t :=
  foldlM_ok_rel SameRegs (fun _ => rfl) (fun one two => two.trans one) keeps computed

/-- From PQ, the payload of the parent block keeps the registrations.

A full parent runs the preregistrations and the voluntary exits, and no registration handler. -/
private theorem regs_processParentExecutionPayload (pq : .pq ≤ fork)
    {gloas : .glamsterdam ≤ fork} {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks s gloas body = .ok t) :
    t.validatorPqRegistrations = s.validatorPqRegistrations := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ | ⟨-, early, -⟩ |
    ⟨-, -, applied⟩
  · rfl
  · exact absurd pq (Nat.not_le_of_lt early)
  obtain ⟨settledState, _, _, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk,
    consolidationsOk, buildersOk, exitsOk, preregisteredOk, requestedOk, -, rfl⟩ :=
    applyParentExecutionPayload_ok_of_pq pq applied
  have settled : SameRegs s settledState := by rw [settleParentPayment_eq settledOk]
  have deposited := regs_fold (fun _ _ _ ok => by
    obtain ⟨_, _, _, rfl⟩ := processDepositRequest_fields ok
    rfl) depositsOk
  have withdrawn := regs_fold (fun _ _ _ ok => regs_processWithdrawalRequest pq ok)
    withdrawalsOk
  have consolidated := regs_fold (fun _ _ _ ok => regs_processConsolidationRequest pq ok)
    consolidationsOk
  have builders := regs_fold (fun _ _ _ ok => by
    obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
    rfl) buildersOk
  have exits := regs_fold (fun _ _ _ ok => by
    obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
    rfl) exitsOk
  have preregistered := regs_fold (fun _ _ _ ok => by
    obtain ⟨_, rfl⟩ := processValidatorPreregistrationRequest_eq ok
    rfl) preregisteredOk
  have requested := regs_fold (fun _ _ _ ok => regs_processVoluntaryExitRequest pq ok)
    requestedOk
  exact requested.trans <| preregistered.trans <| exits.trans <| builders.trans <|
    consolidated.trans <| withdrawn.trans <| deposited.trans settled

/-- From PQ, a proposer slashing keeps the registrations. -/
theorem validatorPqRegistrations_processProposerSlashing (pq : .pq ≤ fork)
    {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks s slashing = .ok t) :
    t.validatorPqRegistrations = s.validatorPqRegistrations :=
  regs_slashValidator pq (slashValidator_of_processProposerSlashing computed)

/-- From PQ, an attester slashing keeps the registrations. -/
theorem validatorPqRegistrations_processAttesterSlashing (pq : .pq ≤ fork)
    {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks s slashing = .ok t) :
    t.validatorPqRegistrations = s.validatorPqRegistrations := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  refine foldlM_ok_invariant (fun step => SameRegs s step.1)
    (fun step _ _ before ok => ?_) (show SameRegs s (s, false).1 from rfl) folded
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps ok
  have step : SameRegs state (run.result slashedAny).1 :=
    run.result_of slashedAny rfl fun _ _ slashed => regs_slashValidator pq slashed
  exact step.trans before

/-- From PQ, an attestation keeps the registrations. -/
theorem validatorPqRegistrations_processAttestation (pq : .pq ≤ fork) {parentSlot : Slot}
    {attestation : Attestation preset fork}
    (computed : processAttestation config checks s parentSlot attestation = .ok t) :
    t.validatorPqRegistrations = s.validatorPqRegistrations := by
  rw [processAttestation_of_altair (Nat.le_trans (by decide) pq)] at computed
  obtain ⟨_, _, _, _, raisedOk, written⟩ := processAttestationAltair_writes computed
  rw [written]
  change _ = s.validatorPqRegistrations
  rw [regs_increaseBalance raisedOk]
  unfold setEpochParticipation
  split <;> rfl

/-- From PQ, the steps of a block that keep the registrations. -/
private theorem operationLaws (pq : .pq ≤ fork) :
    BlockOperationLaws config checks (@SameRegs preset fork) where
  refl _ := rfl
  trans one two := two.trans one
  proposerSlashing ok := validatorPqRegistrations_processProposerSlashing pq ok
  attesterSlashing ok := validatorPqRegistrations_processAttesterSlashing pq ok
  attestation ok := validatorPqRegistrations_processAttestation pq ok
  deposit {_ _ before} _ := absurd before (Nat.not_lt_of_ge (Nat.le_trans (by decide) pq))
  initiateValidatorExit ok := regs_initiateValidatorExit pq ok
  setValidatorAt _ set _ _ := regs_setValidatorAt set
  executionRequests {_ _ _ electra} _ :=
    absurd electra.2 (Nat.not_lt_of_ge (Nat.le_trans (by decide) pq))

/-- From PQ, the steps of a block before its operations keep the registrations. -/
private theorem inputLaws (pq : .pq ≤ fork) :
    BlockInputLaws config checks (@SameRegs preset fork) where
  refl _ := rfl
  trans one two := two.trans one
  parentPayload ok := regs_processParentExecutionPayload pq ok
  header ok := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
    rfl
  execution ok := processBlockExecution_of_writes SameRegs rfl (fun one two => two.trans one)
    (fun withdrew => processWithdrawals_of SameRegs rfl (fun _ applied =>
      applyExpectedWithdrawals_of_setters SameRegs (fun _ => rfl) (fun one two => two.trans one)
        (fun w => by rw [applyWithdrawal_eq w]) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) applied) withdrew)
    (fun _ _ => rfl) ok
  randao ok := by
    obtain ⟨_, rfl⟩ := processRandao_eq ok
    rfl
  eth1 {_ _ before} _ := absurd before (Nat.not_lt_of_ge (Nat.le_trans (by decide) pq))

/-- From PQ, the steps of a block before its operations keep the registrations. -/
theorem validatorPqRegistrations_operationsInput (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (started : OperationsInput config checks engine state block after) :
    after.validatorPqRegistrations = state.validatorPqRegistrations :=
  (inputLaws pq).walk started

/-- From PQ, a block keeps the registrations. -/
theorem validatorPqRegistrations_processBlock (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    after.validatorPqRegistrations = state.validatorPqRegistrations :=
  (operationLaws pq).processBlock (fun started => (inputLaws pq).walk started)
    (fun {_ _ during} _ => absurd during.2 (Nat.not_lt_of_ge pq)) computed

end Steps

/-- A block is in the relation: from PQ it keeps the registrations. -/
theorem registrationsAppend_processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    RegistrationsAppend state after :=
  .of_eq (frame_processBlock computed).registryGrows
    fun pq => validatorPqRegistrations_processBlock pq computed

/-! ## The steps of an epoch -/

/-- A step that writes fields other than the registry and the registrations. -/
private theorem RegistrationsAppend.of_write {s t : BeaconState preset fork}
    (validators : t.validators = s.validators := by rfl)
    (same : t.validatorPqRegistrations = s.validatorPqRegistrations := by rfl) :
    RegistrationsAppend s t :=
  .of_eq (Nat.le_of_eq (by rw [validators])) fun _ => same

/-- Every step of an epoch but justification, the payments, the rotation of the flags and the
pending deposits is in the relation.

From PQ none of them writes the registrations, and none removes a validator. -/
private theorem stepLaws : EpochStepLaws (@RegistrationsAppend preset fork) where
  refl := .refl
  trans one two := one.trans two
  setValidatorAt set _ _ _ _ _ := by
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
    exact .of_eq (Nat.le_of_eq (sameSizes_putValidator _ inside _).1.symm) fun _ => rfl
  increaseBalance ok := by
    obtain ⟨_, set⟩ := increaseBalance_ok ok
    obtain ⟨_, rfl⟩ := setBalance_ok set
    exact .of_write
  decreaseBalance ok := by
    obtain ⟨_, set⟩ := decreaseBalance_ok ok
    obtain ⟨_, rfl⟩ := setBalance_ok set
    exact .of_write
  initiateValidatorExit ok :=
    .of_eq (frame_initiateValidatorExit ok).registryGrows fun pq => regs_initiateValidatorExit pq ok
  bookConsolidation := by intros; exact .of_write
  coreEntryBalance _ _ := .of_write
  attestingSets _ _ := .of_write
  eth1DataVotes _ _ := .of_write
  inactivityScores _ _ := .of_write
  slashings _ _ := .of_write
  historicalRoots _ _ := .of_write
  historicalSummaries _ _ := .of_write
  participationRecords _ := .of_write
  pendingConsolidations _ _ := .of_write
  syncCommittees _ _ _ := .of_write
  ptcWindow _ _ := .of_write
  randaoMixes _ _ := .of_write
  proposerLookahead _ _ := .of_write
  preregistrationExpiry _ _ := .of_write

/-- From PQ, a pending deposit registers only the validator that it adds.

That validator is at the first index past the registry of the state before it. -/
private theorem registrationsAppend_applyPendingDeposit (pq : .pq ≤ fork)
    {s t : BeaconState preset fork} {d : PendingDeposit}
    (run : applyPendingDeposit config checks s d = .ok t) : RegistrationsAppend s t := by
  unfold applyPendingDeposit at run
  split at run
  rotate_left
  · -- A known key raises the balance of its validator.
    simp only [liftAccessor_ok, bind_ok_iff] at run
    obtain ⟨_, _, raised⟩ := run
    exact stepLaws.toEpochBaseLaws.increaseBalance raised
  split at run
  · simp only [pure, Except.pure, Except.ok.injEq] at run
    subst run
    exact .refl _
  dsimp only at run
  obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp run
  cases creates
  · cases rest
    exact .refl _
  simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
  obtain ⟨index, indexOk, added, add, branch⟩ := rest
  have indexNat := (getIndexForNewValidator_ok_iff.mp indexOk).2
  have pushed := addValidatorToRegistry_validators_eq_push add
  -- Adding the validator writes no registration.
  have addedRegs : added.validatorPqRegistrations = s.validatorPqRegistrations := by
    have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
    simp only [addValidatorToRegistry, altair, ↓reduceDIte, addValidatorToRegistryAltair,
      liftAccessor_ok, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at add
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := add
    rfl
  have grows : s.validators.data.size ≤ added.validators.data.size := by
    rw [pushed, Array.size_push]
    omega
  -- A new validator that no registration names exits at once: one validator write.
  have exits : ∀ {entered : BeaconState preset fork},
      (if isRegisteredValidator entered pq index then pure entered else do
        let withdrawableEpoch ← liftAccessor (liftArith
          (Uint64.addChecked (getCurrentEpoch entered) config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
        let validator ← liftAccessor (getValidator entered index)
        liftAccessor (entered.setValidator index { validator with
          exitEpoch := getCurrentEpoch entered, withdrawableEpoch })) = .ok t →
      RegistrationsAppend entered t := by
    intro entered computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed
      exact .refl _
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨_, -, _, -, set⟩ := computed
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      exact .of_eq (Nat.le_of_eq (sameSizes_putValidator _ inside _).1.symm) fun _ => rfl
  by_cases may : PqDepositIdentity.mayEnter added (Nat.le_trans (by decide) pq) d = true
  · simp only [may, ↓reduceIte] at branch
    refine RegistrationsAppend.trans ?_ (exits branch)
    -- The registration of the new validator joins the end of the list.
    refine ⟨grows, fun pq' => ⟨[⟨index, PqDepositIdentity.depositPqData d⟩], ?_, ?_⟩⟩
    · simp only [PqDepositIdentity.registerDepositIdentity, Array.toList_push, addedRegs]
    · intro r mem
      rw [List.mem_singleton] at mem
      subst mem
      exact Nat.le_of_eq indexNat.symm
  · -- Any other new validator stays unregistered.
    simp only [may, Bool.false_eq_true, ↓reduceIte] at branch
    exact (RegistrationsAppend.of_eq grows fun _ => addedRegs).trans (exits branch)

/-- From PQ, each stage of an epoch is in the relation. -/
private theorem registrationsAppend_stage (pq : .pq ≤ fork) {k : EpochStage}
    {s t : BeaconState preset fork} (action : EpochStage.action config checks k s = .ok t) :
    RegistrationsAppend s t := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have edge := EpochStage.action_cases.mp action
  by_cases deposits : k = .pendingDeposits
  · subst deposits
    simp only [EpochStage.Edge, electra, ↓reduceDIte, processPendingDepositsAtFork] at edge
    exact processPendingDeposits_of RegistrationsAppend .refl (fun one two => one.trans two)
      (fun ok => registrationsAppend_applyPendingDeposit pq ok) (fun _ _ _ => .of_write) edge
  by_cases ordinary : k ≠ .justification ∧ k ≠ .payments ∧ k ≠ .participation
  · exact stepLaws.epochEdge ⟨ordinary.1, ordinary.2.1, ordinary.2.2, deposits⟩ action
  cases k <;> simp only [EpochStage.Edge, gloas, altair, ↓reduceDIte] at edge
  case justification =>
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
    · exact .refl _
    · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
      exact .of_write (by rw [← rest]) (by rw [← rest])
  case payments =>
    rw [processBuilderPendingPayments_eq edge]
    exact .of_write
  case participation =>
    subst edge
    exact .of_write
  all_goals exact absurd ⟨nofun, nofun, nofun⟩ ordinary

/-- From PQ, an epoch is in the relation. -/
theorem registrationsAppend_processEpoch (pq : .pq ≤ fork)
    (computed : processEpoch config checks state = .ok after) :
    RegistrationsAppend state after :=
  (processEpoch_trace computed).transport RegistrationsAppend .refl
    (fun one two => one.trans two) fun _ _ _ _ action => registrationsAppend_stage pq action

/-- From PQ, a slot is in the relation. -/
theorem registrationsAppend_advanceSlot (pq : .pq ≤ fork)
    (computed : advanceSlot config checks state = .ok after) :
    RegistrationsAppend state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cached⟩ := processSlot_ok run.cachedOk
  have first : RegistrationsAppend state run.cached := by
    rw [cached]
    exact .of_write
  refine first.trans ?_
  change RegistrationsAppend run.cached run.epoched
  rcases epochIfLast_cases run.epochedOk with ⟨_, crossed⟩ | ⟨_, same⟩
  · exact registrationsAppend_processEpoch pq crossed
  · rw [same]
    exact .refl _

/-- From PQ, some count of slots is in the relation. -/
private theorem registrationsAppend_advanceSlots (pq : .pq ≤ fork) :
    ∀ {count : Nat} {s t : BeaconState preset fork},
      advanceSlots config checks count s = .ok t → RegistrationsAppend s t
  | 0, s, t, computed => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ .refl s
  | count + 1, s, t, computed => by
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    exact (registrationsAppend_advanceSlot pq nextOk).trans
      (registrationsAppend_advanceSlots pq rest)

/-- From PQ, advancing to a later slot is in the relation. -/
theorem registrationsAppend_processSlots (pq : .pq ≤ fork) {slot : Slot}
    (computed : processSlots config checks state slot = .ok after) :
    RegistrationsAppend state after := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨-, -, advanced⟩ := computed
  exact registrationsAppend_advanceSlots pq advanced

end EthLib.Consensus
