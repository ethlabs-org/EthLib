module

public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Transition.PqRegistrations
import Std.Data.TreeSet.Lemmas

/-!
# Proofs: a registered validator has not started to exit

From Heze and before PQ, a PQ registration names a validator whose exit epoch is
`FAR_FUTURE_EPOCH`.

A registration request admits only such a validator, and the two steps that start an exit,
`initiateValidatorExit` and `queueConsolidation`, remove the registration before PQ.

Every other step keeps the registrations and each exit epoch that is `FAR_FUTURE_EPOCH`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- From Heze and before PQ, each registered validator has not started to exit. -/
def RegistrationsUnexited (state : BeaconState preset fork) : Prop :=
  ∀ (heze : .hegota ≤ fork), fork < .pq →
    ∀ r ∈ (state.validatorPqRegistrations heze).data, ∃ v,
      state.validators.data[r.validatorIndex.toNat]? = some v ∧
        v.exitEpoch = FAR_FUTURE_EPOCH

/-- Outside Heze the invariant holds of every state. -/
theorem RegistrationsUnexited.of_not_heze (outside : ¬(.hegota ≤ fork ∧ fork < .pq))
    (state : BeaconState preset fork) : RegistrationsUnexited state :=
  fun heze early => absurd ⟨heze, early⟩ outside

namespace RegistrationsUnexited

/-- A step that keeps the invariant. -/
def Kept (state after : BeaconState preset fork) : Prop :=
  RegistrationsUnexited state → RegistrationsUnexited after

theorem Kept.refl (state : BeaconState preset fork) : Kept state state := id

theorem Kept.trans {first second third : BeaconState preset fork} (one : Kept first second)
    (two : Kept second third) : Kept first third := two ∘ one

theorem Kept.of_not_heze (outside : ¬(.hegota ≤ fork ∧ fork < .pq)) : Kept state after :=
  fun _ => _root_.EthLib.Consensus.RegistrationsUnexited.of_not_heze outside after

/-- A step that drops no registration it did not have, and keeps each unstarted exit. -/
def Frame (state after : BeaconState preset fork) : Prop :=
  (∀ (heze : .hegota ≤ fork), ∀ r ∈ (after.validatorPqRegistrations heze).data,
      r ∈ (state.validatorPqRegistrations heze).data) ∧
    ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
      v.exitEpoch = FAR_FUTURE_EPOCH →
        ∃ w, after.validators.data[i]? = some w ∧ w.exitEpoch = FAR_FUTURE_EPOCH

theorem Frame.refl (state : BeaconState preset fork) : Frame state state :=
  ⟨fun _ _ m => m, fun _ v found far => ⟨v, found, far⟩⟩

theorem Frame.trans {first second third : BeaconState preset fork} (one : Frame first second)
    (two : Frame second third) : Frame first third := by
  refine ⟨fun heze r m => one.1 heze r (two.1 heze r m), fun i v found far => ?_⟩
  obtain ⟨u, middle, far'⟩ := one.2 i v found far
  exact two.2 i u middle far'

theorem Frame.kept (frame : Frame state after) : Kept state after := by
  intro holds heze early r member
  obtain ⟨v, found, far⟩ := holds heze early r (frame.1 heze r member)
  exact frame.2 _ v found far

theorem Frame.of_eq
    (registrations : after.validatorPqRegistrations = state.validatorPqRegistrations := by rfl)
    (validators : after.validators.data = state.validators.data := by rfl) : Frame state after :=
  ⟨fun _ r m => by rw [registrations] at m; exact m,
    fun _ v found far => ⟨v, by rw [validators]; exact found, far⟩⟩

theorem Frame.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s x s', step s x = .ok s' → Frame s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : Frame state after :=
  foldlM_ok_invariant (Frame state) (fun _ _ _ before ok => before.trans (keeps _ _ _ ok))
    (Frame.refl state) computed

theorem Kept.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s x s', step s x = .ok s' → Kept s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : Kept state after :=
  foldlM_ok_invariant (Kept state) (fun _ _ _ before ok => before.trans (keeps _ _ _ ok))
    (Kept.refl state) computed

/-- A write of a validator that keeps its exit epoch. -/
theorem Frame.setValidatorAt {position : Nat} {old new : Validator}
    (found : getValidatorAt state position = .ok old)
    (set : state.setValidatorAt position new = .ok after)
    (exit : new.exitEpoch = old.exitEpoch) : Frame state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : state.validators.data[position] = old := by
    simpa [getValidatorAt, inside] using found
  refine ⟨fun _ r m => m, fun j v read far => ?_⟩
  by_cases same : j = position
  · subst same
    obtain rfl : v = old := by simpa [Array.getElem?_eq_getElem inside, oldEq] using read.symm
    exact ⟨new, by
      simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside],
      exit.trans far⟩
  · refine ⟨v, ?_, far⟩
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, Ne.symm same, ↓reduceIte]
    exact read

theorem Frame.setValidator {index : ValidatorIndex} {old new : Validator}
    (found : getValidator state index = .ok old)
    (set : state.setValidator index new = .ok after)
    (exit : new.exitEpoch = old.exitEpoch) : Frame state after :=
  Frame.setValidatorAt (by rwa [← getValidator_eq_getValidatorAt])
    (by rwa [← setValidator_eq_setValidatorAt]) exit

/-- An append to the registry. -/
theorem Frame.push {validator : Validator}
    (added : after.validators.data = state.validators.data.push validator)
    (registrations : after.validatorPqRegistrations = state.validatorPqRegistrations := by rfl) :
    Frame state after := by
  refine ⟨fun _ r m => by rw [registrations] at m; exact m, fun j v before far => ?_⟩
  have inside := (Array.getElem?_eq_some_iff.mp before).1
  refine ⟨v, ?_, far⟩
  rw [added, Array.getElem?_push_lt inside, ← Array.getElem?_eq_getElem inside]
  exact before

theorem Frame.increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : Frame state after := by
  obtain ⟨_, set⟩ := increaseBalance_ok computed
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact .of_eq

theorem Frame.decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : Frame state after := by
  obtain ⟨_, set⟩ := decreaseBalance_ok computed
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact .of_eq

/-! ## The writers -/

/-- Before PQ, starting an exit removes the registration of the validator. -/
theorem kept_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) : Kept state after := by
  intro holds
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · exact holds
  obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  intro heze early r member
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt early
  simp only [BeaconState.putValidator, notPq, ↓reduceIte, Array.mem_filter, bne_iff_ne,
    ne_eq] at member
  obtain ⟨member, other⟩ := member
  obtain ⟨v, found, far⟩ := holds heze early r member
  refine ⟨v, ?_, far⟩
  have apart : r.validatorIndex.toNat ≠ index.toNat := fun same => other (UInt64.toNat_inj.mp same)
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set, Ne.symm apart, ↓reduceIte]
  exact found

private theorem kept_with {state : BeaconState preset fork}
    (heze : .hegota ≤ fork) (holds : RegistrationsUnexited state) {v : UInt64}
    (index : v.toNat < state.validators.data.size)
    (far : state.validators.data[v.toNat].exitEpoch = FAR_FUTURE_EPOCH)
    {regs : Array ValidatorPQRegistration}
    (sub : ∀ r ∈ regs, r ∈ (state.validatorPqRegistrations heze).data ∨ r.validatorIndex = v) :
    RegistrationsUnexited { state with validatorPqRegistrations := fun _ => ⟨regs⟩ } := by
  intro heze' early r member
  rcases sub r member with old | rfl
  · exact holds heze' early r old
  · exact ⟨_, Array.getElem?_eq_getElem index, far⟩

/-- A registration request admits only a validator that has not started to exit. -/
theorem kept_processValidatorPqRegistrationRequest {heze : .hegota ≤ fork}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after) :
    Kept state after := by
  intro holds
  unfold processValidatorPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals try (cases computed; exact holds)
  all_goals try (cases computed; done)
  case h_1 =>
    rename_i _ position _ _ v conv far _ _ _ _ _ _
    have index : v.toNat = position.val := by
      cases h : Uint64.ofNatChecked position.val with
      | error e => simp [liftAccessor, liftArith, Except.mapError, h] at conv
      | ok k =>
        simp [liftAccessor, liftArith, Except.mapError, h] at conv
        subst conv
        exact (Uint64.ofNatChecked_ok_iff.mp h).2
    have inside : v.toNat < state.validators.data.size := index ▸ position.isLt
    have far' : state.validators.data[v.toNat].exitEpoch = FAR_FUTURE_EPOCH := by
      simp only [index]
      simpa using far
    cases computed
    apply kept_with heze holds inside far'
    intro r member
    exact (Array.mem_or_eq_of_mem_set member).imp id (fun eq => by rw [eq])
  case h_2 =>
    rename_i _ position _ _ v conv far _ _ _ _ _
    have index : v.toNat = position.val := by
      cases h : Uint64.ofNatChecked position.val with
      | error e => simp [liftAccessor, liftArith, Except.mapError, h] at conv
      | ok k =>
        simp [liftAccessor, liftArith, Except.mapError, h] at conv
        subst conv
        exact (Uint64.ofNatChecked_ok_iff.mp h).2
    have inside : v.toNat < state.validators.data.size := index ▸ position.isLt
    have far' : state.validators.data[v.toNat].exitEpoch = FAR_FUTURE_EPOCH := by
      simp only [index]
      simpa using far
    cases computed
    apply kept_with heze holds inside far'
    intro r member
    rw [Array.mem_push] at member
    exact member.imp id (fun eq => by rw [eq])

/-- Before PQ, queueing a consolidation removes the registration of the source it exits. -/
theorem kept_queueConsolidation {electra : .pectra ≤ fork} {sourceIndex : ValidatorIndex}
    {source : Validator} {targetIndex : ValidatorIndex}
    (computed : queueConsolidation config state electra sourceIndex source targetIndex =
      .ok after) : Kept state after := by
  intro holds
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  obtain ⟨inside, written⟩ := setValidator_ok run.writtenOk
  intro heze early r member
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt early
  simp only [notPq, ↓reduceIte, Array.mem_filter, bne_iff_ne,
    ne_eq] at member
  obtain ⟨member, other⟩ := member
  rw [written] at member
  obtain ⟨v, found, far⟩ := holds heze early r member
  refine ⟨v, ?_, far⟩
  have apart : r.validatorIndex.toNat ≠ sourceIndex.toNat :=
    fun same => other (UInt64.toNat_inj.mp same)
  simp only [written, BeaconState.putValidator,
    Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set, Ne.symm apart, ↓reduceIte]
  exact found

theorem Kept.of_pq (pq : .pq ≤ fork) : Kept state after :=
  Kept.of_not_heze fun ⟨_, early⟩ => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le early pq)

theorem Kept.of_lt_hegota (before : fork < .hegota) : Kept state after :=
  Kept.of_not_heze fun ⟨heze, _⟩ => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le before heze)

private theorem frame_requestPartialWithdrawal {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) : Frame state after := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at computed
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := computed
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps churned
    exact .of_eq
  · cases computed
    exact .refl _

private theorem kept_liftInitiateValidatorExit {index : ValidatorIndex}
    (computed : liftAccessor (initiateValidatorExit config state index) = .ok after) :
    Kept state after :=
  kept_initiateValidatorExit (liftAccessor_ok.mp computed)

/-- A withdrawal request keeps the invariant: a full exit goes through `initiateValidatorExit`,
and a reserve exit happens only from PQ. -/
theorem kept_processWithdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    Kept state after := by
  by_cases pq : .pq ≤ fork
  · exact .of_pq pq
  unfold processWithdrawalRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact .refl _)
    | exact (frame_requestPartialWithdrawal computed).kept
    | exact kept_liftInitiateValidatorExit computed
    | simp_all

theorem kept_processDepositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) : Kept state after := by
  obtain ⟨_, _, _, rfl⟩ := processDepositRequest_fields computed
  exact Frame.kept .of_eq

theorem kept_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    Kept state after := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, _, queued⟩
  · exact .refl _
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    obtain ⟨_, queued⟩ := queueExcessActiveBalance_writes run.queuedOk
    have queuedStep : Frame run.switched run.queued := by
      rw [queued]
      exact .of_eq
    exact ((Frame.setValidator run.validatorOk run.switchedOk rfl).trans queuedStep).kept
  · exact kept_queueConsolidation queued

private theorem kept_processBuilderDepositRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    Kept state after := by
  unfold processBuilderDepositRequest addBuilderToRegistry at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact Frame.kept .of_eq)

private theorem kept_processBuilderExitRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    Kept state after := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, _, _, _, _, exited⟩
  · exact .refl _
  · simp only [initiateBuilderExit, bind_ok_iff] at exited
    obtain ⟨_, _, _, _, set⟩ := exited
    obtain ⟨_, rfl⟩ := setBuilder_ok set
    exact Frame.kept .of_eq

private theorem kept_processBuilderPqRegistrationRequest {heze : .hegota ≤ fork}
    {request : BuilderPQRegistrationRequest}
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after) :
    Kept state after := by
  unfold processBuilderPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact Frame.kept .of_eq)

/-- The requests of a parent payload keep the invariant. -/
theorem kept_processParentRequests {gloas : .glamsterdam ≤ fork}
    {requests : ExecutionRequests preset fork}
    (computed : processParentRequests config checks state gloas requests = .ok after) :
    Kept state after := by
  by_cases pq : .pq ≤ fork
  · exact .of_pq pq
  unfold processParentRequests at computed
  simp only [bind_ok_iff, ← Array.foldlM_toList, pq, ↓reduceDIte] at computed
  obtain ⟨_, depositsOk, _, withdrawalsOk, _, consolidationsOk, _, buildersOk, _, exitsOk,
    computed⟩ := computed
  refine (Kept.foldlM (fun _ _ _ ok => kept_processDepositRequest ok) depositsOk).trans <|
    (Kept.foldlM (fun _ _ _ ok => kept_processWithdrawalRequest ok) withdrawalsOk).trans <|
    (Kept.foldlM (fun _ _ _ ok => kept_processConsolidationRequest ok) consolidationsOk).trans <|
    (Kept.foldlM (fun _ _ _ ok => kept_processBuilderDepositRequest ok) buildersOk).trans <|
    (Kept.foldlM (fun _ _ _ ok => kept_processBuilderExitRequest ok) exitsOk).trans ?_
  unfold processParentPqRegistrations at computed
  split at computed
  · simp only [bind_ok_iff, ← Array.foldlM_toList] at computed
    obtain ⟨_, validatorsOk, buildersOk⟩ := computed
    exact (Kept.foldlM (fun _ _ _ ok => kept_processValidatorPqRegistrationRequest ok)
      validatorsOk).trans
      (Kept.foldlM (fun _ _ _ ok => kept_processBuilderPqRegistrationRequest ok) buildersOk)
  · cases computed
    exact .refl _

/-- The parent payload of a block keeps the invariant. -/
theorem kept_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    Kept state after := by
  rcases processParentExecutionPayload_cases computed with rfl | applied
  · exact .refl _
  obtain ⟨settled, _, _, paid, ran, -, rfl⟩ := applyParentExecutionPayload_writes applied
  have settledStep : Frame state settled := by
    rw [settleParentPayment_eq paid]
    exact .of_eq
  exact settledStep.kept.trans ((kept_processParentRequests ran).trans (Frame.kept .of_eq))

/-! ## Blocks -/

private theorem kept_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    Kept state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  refine (kept_initiateValidatorExit run.exitedOk).trans <|
    (Frame.kept <| (Frame.setValidator
      (new := { run.validator with slashed := true, withdrawableEpoch := _ })
      run.validatorOk run.markedOk rfl).trans <|
    (Frame.of_eq :
      Frame run.marked { run.marked with slashings := run.slashings }).trans <|
    (Frame.decreaseBalance run.loweredOk).trans <|
    (Frame.increaseBalance run.raisedOk).trans <|
    (Frame.increaseBalance run.lastOk).trans ?_)
  rw [done, run.result_writes]
  exact .refl _

private theorem kept_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    Kept state after := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    obtain ⟨_, _, _, raised, raisedOk, written⟩ := processAttestationAltair_writes computed
    obtain ⟨_, set⟩ := increaseBalance_ok raisedOk
    obtain ⟨_, rfl⟩ := setBalance_ok set
    rw [written]
    unfold setEpochParticipation
    split <;> exact Frame.kept .of_eq
  · exact .of_lt_hegota (Nat.lt_of_lt_of_le (Nat.lt_of_not_le altair) (by decide))

private theorem kept_processBlockExecution {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork} {engine : ExecutionEngine preset fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    Kept state after :=
  Frame.kept <| processBlockExecution_of_writes Frame (Frame.refl _) (fun one two => one.trans two)
    (fun withdrawn => processWithdrawals_of Frame (Frame.refl _)
      (fun _ applied => applyExpectedWithdrawals_of_updates Frame Frame.refl
        (fun one two => one.trans two)
        (fun ok => by
          obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases ok
          · exact .of_eq
          · exact .decreaseBalance lowered)
        (fun _ _ => .of_eq) (fun _ _ _ => .of_eq) (fun _ _ _ _ => .of_eq) (fun _ _ => .of_eq)
        (fun _ _ => .of_eq) (fun s electra count => by
          unfold updatePendingPartialWithdrawals
          exact .of_eq) applied) withdrawn)
    (fun _ _ => .of_eq) computed

/-- The laws of the block operations, for the invariant. -/
theorem keptBlockLaws : BlockOperationLaws config checks (@Kept preset fork) where
  refl := Kept.refl
  trans := fun one two => one.trans two
  proposerSlashing computed := kept_slashValidator (slashValidator_of_processProposerSlashing computed)
  attesterSlashing computed :=
    foldlM_slashIfSlashable_rel Kept Kept.refl .trans
      (fun _ _ slashed => kept_slashValidator slashed)
      (foldlM_slashIfSlashable_of_processAttesterSlashing computed)
  attestation := kept_processAttestation
  deposit {_ _ before} := fun _ => .of_lt_hegota before
  initiateValidatorExit := kept_initiateValidatorExit
  setValidatorAt found set _ written := by
    subst written
    exact (Frame.setValidatorAt found set rfl).kept
  executionRequests {_ _ _ electra} _ :=
    .of_lt_hegota (Nat.lt_trans electra.2 (by decide))

/-- A block keeps the invariant. -/
theorem kept_processBlock {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) : Kept state after :=
  keptBlockLaws.processBlock
    (fun started => BlockInputLaws.walk
      { refl := Kept.refl
        trans := fun one two => one.trans two
        parentPayload := kept_processParentExecutionPayload
        header := fun ok => by
          obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
          exact Frame.kept .of_eq
        execution := kept_processBlockExecution
        randao := fun ok => by
          obtain ⟨_, rfl⟩ := processRandao_eq ok
          exact Frame.kept .of_eq
        eth1 := fun {_ _ before} => fun _ => .of_lt_hegota before } started)
    (fun ok => by
      obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok
      exact Frame.kept .of_eq) computed

private theorem frame_addValidatorToRegistry {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    (added : addValidatorToRegistry state pubkey withdrawalCredentials amount = .ok after) :
    Frame state after := by
  refine Frame.push (addValidatorToRegistry_validators_eq_push added) ?_
  unfold addValidatorToRegistry at added
  split at added
  · simp only [addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at added
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := added
    rfl
  · split at added
    · cases added
      rfl
    · cases added

/-! ## Epochs -/

private theorem kept_updateRegistryEntryElectra {activationEpoch : Epoch} {index : Nat}
    (computed : updateRegistryEntryElectra config activationEpoch state index = .ok after) :
    Kept state after := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, set⟩ := computed
    exact (Frame.setValidatorAt found set rfl).kept
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, exited⟩ := computed
    exact kept_initiateValidatorExit exited
  split at computed
  · rw [liftAccessor_ok] at computed
    exact (Frame.setValidatorAt found computed rfl).kept
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ .refl _

/-- Each epoch stage keeps the invariant. -/
theorem kept_edge {k : EpochStage} (edge : EpochStage.Edge config checks k state after) :
    Kept state after := by
  by_cases pq : .pq ≤ fork
  · exact .of_pq pq
  rcases Nat.lt_or_ge fork.ctorIdx Fork.hegota.ctorIdx with before | heze
  · exact .of_lt_hegota before
  have beforePq : fork < .pq := Nat.lt_of_not_le pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) heze
  cases k
  case registry =>
    exact processRegistryUpdates_invariant_of_electra electra beforePq (Kept state)
      (fun _ _ _ _ _ before ok => before.trans (kept_updateRegistryEntryElectra ok))
      (.refl _) edge
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · rw [processPendingDepositsAtFork_of_before _ _ _ _ beforePq] at edge
      exact Frame.kept <| processPendingDeposits_of Frame Frame.refl (fun one two => one.trans two)
        (fun applied => by
          rcases applyPendingDeposit_cases applied with rfl | ⟨_, raised⟩ | ⟨_, added⟩
          · exact .refl _
          · exact .increaseBalance raised
          · exact frame_addValidatorToRegistry added)
        (fun _ _ _ => .of_eq) edge
    · exact absurd electra ‹_›
  case effectiveBalances =>
    refine processEffectiveBalanceUpdates_induction (Kept state)
      (fun _ _ _ before ok => before.trans ?_) (.refl state) edge
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, found, _, _, _, _, set⟩ := ok
    exact (Frame.setValidatorAt found set rfl).kept
  case pendingConsolidations =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · simp only [processPendingConsolidations, bind, Except.bind, pure, Except.pure] at edge
      split at edge
      · cases edge
      split at edge
      · cases edge
      rename_i passed
      cases edge
      exact Frame.kept <| (passPendingConsolidations_of Frame Frame.refl
        (fun one two => one.trans two) (fun _ => True)
        (fun _ _ _ lowered raised => (Frame.decreaseBalance lowered).trans
          (Frame.increaseBalance raised)) (fun _ _ => trivial) passed).2.trans .of_eq
    · exact absurd electra ‹_›
  case rewards =>
    rw [processRewardsAndPenalties_frame edge]
    exact Frame.kept .of_eq
  case slashings =>
    rw [processSlashings_frame edge]
    exact Frame.kept .of_eq
  all_goals simp only [EpochStage.Edge] at edge
  case reserveRewards =>
    split at edge
    · exact absurd ‹_› pq
    · subst edge
      exact .refl _
  case justification =>
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
    · exact .refl _
    · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
      rw [← rest]
      exact Frame.kept .of_eq
  case inactivity =>
    split at edge
    · rw [processInactivityUpdates_frame edge]
      exact Frame.kept .of_eq
    · subst edge
      exact .refl _
  case eth1Reset =>
    split at edge
    · rw [processEth1DataReset_frame edge]
      exact Frame.kept .of_eq
    · subst edge
      exact .refl _
  case payments =>
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
      exact Frame.kept .of_eq
    · subst edge
      exact .refl _
  case slashingsReset =>
    obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    exact Frame.kept .of_eq
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    exact Frame.kept .of_eq
  case history =>
    split at edge
    · unfold processHistoricalSummariesUpdate at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact Frame.kept .of_eq
    · unfold processHistoricalRootsUpdate at edge
      simp only [bind_ok_iff, liftAccessor_ok] at edge
      obtain ⟨_, _, edge⟩ := edge
      split at edge
      · simp only [bind_ok_iff, liftSsz_ok, pure, Except.pure, Except.ok.injEq] at edge
        obtain ⟨_, _, _, _, rfl⟩ := edge
        exact Frame.kept .of_eq
      · cases edge
        exact .refl _
  case participation =>
    split at edge
    · subst edge
      exact Frame.kept .of_eq
    · exact .of_lt_hegota (Nat.lt_of_lt_of_le (Nat.lt_of_not_le ‹_›) (by decide))
  case syncCommittees =>
    split at edge
    · unfold processSyncCommitteeUpdates at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact Frame.kept .of_eq
    · subst edge
      exact .refl _
  case proposerLookahead =>
    split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact Frame.kept .of_eq
    · subst edge
      exact .refl _
  case ptcWindow =>
    split at edge
    · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact Frame.kept .of_eq
    · subst edge
      exact .refl _
  case preregistrationExpiry =>
    split at edge
    · exact absurd ‹_› pq
    · subst edge
      exact .refl _

/-- The epoch step keeps the invariant. -/
theorem kept_processEpoch (computed : processEpoch config checks state = .ok after) :
    Kept state after := by
  apply (processEpoch_trace computed).transport Kept Kept.refl (fun a b => a.trans b)
  intro k _ a b ok
  exact kept_edge (EpochStage.action_cases.mp ok)

/-! ## Slots, upgrades and runs -/

/-- One slot keeps the invariant, through its epoch step if it has one. -/
theorem kept_advanceSlot (computed : advanceSlot config checks state = .ok after) :
    Kept state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cached : Kept state run.cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact Frame.kept .of_eq
  have epoched : Kept run.cached run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact kept_processEpoch epochedOk
    · rw [same]
      exact .refl _
  exact cached.trans (epoched.trans (Frame.kept .of_eq))

/-- The upgrade to Heze starts with no registration. -/
theorem upgradeHezeFields_unexited (pre : BeaconState preset .glamsterdam) :
    RegistrationsUnexited (upgradeHezeFields config pre) := by
  intro _ _ r member
  simp [upgradeHezeFields] at member

/-- An upgrade gives a state that satisfies the invariant: only Heze reads it, and it starts with
no registration. -/
theorem unexited_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) :
    RegistrationsUnexited post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  case glamsterdam =>
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact upgradeHezeFields_unexited _
  all_goals
    obtain ⟨_, _, rfl⟩ := computed
    exact of_not_heze (by dsimp only; decide) _

/-- The upgrades due at a slot keep the invariant. -/
theorem unexited_processUpgrades {forked after : ForkedBeaconState preset}
    (holds : RegistrationsUnexited forked.state)
    (computed : processUpgrades config checks forked = .ok after) :
    RegistrationsUnexited after.state :=
  processUpgrades_induction (property := fun f => RegistrationsUnexited f.state)
    (fun _ next => unexited_upgradeNext next) holds computed

/-- Each step of a run keeps the invariant. -/
theorem Step.registrationsUnexited {first last : ForkedBeaconState preset}
    (step : Step config checks first last) (holds : RegistrationsUnexited first.state) :
    RegistrationsUnexited last.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    exact unexited_processUpgrades (forked := ⟨first.fork, advanced⟩)
      (kept_advanceSlot slotOk holds) upgrades
  | block engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    exact kept_processBlock run.processedOk holds

end RegistrationsUnexited

/-- A run keeps the invariant from its first state. -/
theorem Run.registrationsUnexited {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (start : RegistrationsUnexited first.state) :
    RegistrationsUnexited last.state := by
  induction run with
  | nil => exact start
  | snoc _ step ih => exact RegistrationsUnexited.Step.registrationsUnexited step ih

end EthLib.Consensus
