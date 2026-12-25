module

public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.EpochPending
public import EthLib.Consensus.Proofs.Transition.Requests
public import EthLib.Consensus.Proofs.Transition.ParentPayload
public import EthLib.Consensus.Proofs.Transition.PqRegistrations
public import EthLib.Consensus.Proofs.Transition.BuilderRequests
public import EthLib.Consensus.Proofs.Transition.Withdrawals
public import EthLib.Consensus.Proofs.Transition.EligibilityAppended
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoadBlock
public import EthLib.Consensus.Proofs.Transition.BalanceNotRaised

/-!
# Proofs: from PQ, what each step does to the registry and to the queue of pending deposits

These are the frames that the provenance of a bound key reads (`BoundKeyProvenance.lean`).

From PQ a block and each stage of an epoch other than the pending deposits keep the registry.

Each validator keeps its position, its key and its execution address.

Such a step only appends to the queue, a deposit that names no BLS key or the key of a validator.

The pass over the pending deposits reads a prefix of the queue in order.

It applies or postpones each deposit it reads, and only a deposit it applies adds a validator.

That validator goes at the end of the registry, with the key that the deposit searched for.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## Credentials -/

/-- Credentials `later` keep bytes 1 to 31 of `first`.

Their prefix byte is that of `first`, or it moves from 0x01 to the compounding prefix 0x02. -/
def CredentialsFrom (first later : Bytes32) : Prop :=
  (∀ (j : Nat) (inside : j < 32), 0 < j → later[j] = first[j]) ∧
    (later[0] = first[0] ∨
      (first[0] = ETH1_ADDRESS_WITHDRAWAL_PREFIX[0] ∧ later[0] = COMPOUNDING_WITHDRAWAL_PREFIX[0]))

/-- The switch to compounding credentials rewrites only the prefix, from 0x01 to 0x02. -/
theorem credentialsFrom_switch {credentials : Bytes32}
    (eth1 : credentials[0] = ETH1_ADDRESS_WITHDRAWAL_PREFIX[0]) :
    CredentialsFrom credentials (credentials.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0]) :=
  ⟨fun j _ positive => by simp [Nat.ne_of_lt positive], .inr ⟨eth1, by simp⟩⟩

/-! ## The records of the registry -/

/-- Each validator keeps its position, its key and its execution address. -/
def RecordKept (state after : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
    ∃ w, after.validators.data[i]? = some w ∧ w.pubkey = v.pubkey ∧
      w.executionAddress = v.executionAddress

namespace RecordKept

variable {state after : BeaconState preset fork}

theorem refl (state : BeaconState preset fork) : RecordKept state state :=
  fun _ v found => ⟨v, found, rfl, rfl⟩

theorem trans {middle : BeaconState preset fork} (one : RecordKept state middle)
    (two : RecordKept middle after) : RecordKept state after := fun i v found => by
  obtain ⟨m, atMiddle, mKey, mAddress⟩ := one i v found
  obtain ⟨w, atAfter, wKey, wAddress⟩ := two i m atMiddle
  exact ⟨w, atAfter, wKey.trans mKey, wAddress.trans mAddress⟩

/-- A state with the same registry keeps each record. -/
theorem of_validators (same : after.validators = state.validators) : RecordKept state after :=
  fun _ v found => ⟨v, by rw [same]; exact found, rfl, rfl⟩

/-- Each key of the registry stays a key of the registry. -/
theorem keys_mem (kept : RecordKept state after) {key : BLSPubkey}
    (member : key ∈ validatorKeys state) : key ∈ validatorKeys after := by
  simp only [validatorKeys, List.mem_map, Array.mem_toList_iff] at member ⊢
  obtain ⟨v, inside, rfl⟩ := member
  obtain ⟨i, bound, rfl⟩ := Array.mem_iff_getElem.mp inside
  obtain ⟨w, found, key, -⟩ := kept i _ (Array.getElem?_eq_getElem bound)
  exact ⟨w, Array.mem_of_getElem? found, key⟩

/-- A registry of the same size that keeps each record has the same keys. -/
theorem validatorKeys_eq (kept : RecordKept state after)
    (size : after.validators.data.size = state.validators.data.size) :
    validatorKeys after = validatorKeys state := by
  refine List.ext_getElem (by simp [validatorKeys, size]) fun i inAfter inState => ?_
  simp only [validatorKeys, List.length_map, Array.length_toList] at inAfter inState
  obtain ⟨w, found, key, -⟩ := kept i _ (Array.getElem?_eq_getElem inState)
  simp only [validatorKeys, List.getElem_map, Array.getElem_toList,
    Option.some.inj ((Array.getElem?_eq_getElem inAfter).symm.trans found), key]

/-- Replacing a validator by one with its key and its execution address. -/
theorem putValidator {index : Nat} {validator : Validator}
    (inside : index < state.validators.data.size)
    (key : validator.pubkey = state.validators.data[index].pubkey)
    (address : validator.executionAddress = state.validators.data[index].executionAddress) :
    RecordKept state (state.putValidator index inside validator) := by
  intro other old found
  simp only [BeaconState.putValidator, RootedForkList.data_set, Array.getElem?_set]
  split
  · rename_i same
    subst same
    have equal : state.validators.data[index] = old := by
      rw [Array.getElem?_eq_getElem inside] at found
      exact Option.some.inj found
    exact ⟨validator, by simp, equal ▸ key, equal ▸ address⟩
  · exact ⟨old, found, rfl, rfl⟩

theorem setValidator {index : ValidatorIndex} {old validator : Validator}
    (found : getValidator state index = .ok old)
    (set : state.setValidator index validator = .ok after)
    (key : validator.pubkey = old.pubkey)
    (address : validator.executionAddress = old.executionAddress) :
    RecordKept state after := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  have read : state.validators.data[index.toNat] = old := by
    have read := getValidator_eq_ok_iff.mp found
    rw [Array.getElem?_eq_getElem inside] at read
    exact Option.some.inj read
  exact putValidator inside (read ▸ key) (read ▸ address)

theorem setValidatorAt {position : Nat} {old validator : Validator}
    (found : getValidatorAt state position = .ok old)
    (set : state.setValidatorAt position validator = .ok after)
    (key : validator.pubkey = old.pubkey)
    (address : validator.executionAddress = old.executionAddress) :
    RecordKept state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have read : state.validators.data[position] = old := by
    have read := getValidatorAt_eq_ok_iff.mp found
    rw [Array.getElem?_eq_getElem inside] at read
    exact Option.some.inj read
  exact putValidator inside (read ▸ key) (read ▸ address)

theorem foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (kept : ∀ s x s', step s x = .ok s' → RecordKept s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : RecordKept state after :=
  foldlM_ok_invariant (RecordKept state)
    (fun _ _ _ before ok => before.trans (kept _ _ _ ok)) (.refl state) computed

end RecordKept

/-! ## The records through the writes of a block -/

theorem recordKept_initiateValidatorExit {state after : BeaconState preset fork}
    {index : ValidatorIndex} (computed : initiateValidatorExit config state index = .ok after) :
    RecordKept state after := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨-, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact .refl _
  · have same := (exitEpochAndUpdateChurnAtFork_validators queue).1
    exact (RecordKept.of_validators same).trans <|
      .setValidator ((getValidator_of_validators_eq same index).trans found) set rfl rfl

theorem recordKept_slashValidator {state after : BeaconState preset fork}
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    RecordKept state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  have cancelled : after.validators = run.whistleblowerPaid.validators := by
    rw [done, run.validators_result]
  have lowered : run.lowered.validators = run.marked.validators := by
    have same := decreaseBalance_validators run.loweredOk
    exact same
  have raised : run.raised.validators = run.lowered.validators :=
    increaseBalance_validators run.raisedOk
  have last : run.whistleblowerPaid.validators = run.raised.validators :=
    increaseBalance_validators run.whistleblowerPaidOk
  exact (recordKept_initiateValidatorExit run.exitedOk).trans <|
    (RecordKept.setValidator run.validatorOk run.markedOk rfl rfl).trans
      (.of_validators (by rw [cancelled, last, raised, lowered]))

theorem recordKept_processProposerSlashing {state after : BeaconState preset fork}
    {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    RecordKept state after :=
  recordKept_slashValidator (slashValidator_of_processProposerSlashing computed)

theorem recordKept_processAttesterSlashing {state after : BeaconState preset fork}
    {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    RecordKept state after :=
  foldlM_slashIfSlashable_rel RecordKept .refl (fun one two => one.trans two)
    (fun _ _ ok => recordKept_slashValidator ok)
    (foldlM_slashIfSlashable_of_processAttesterSlashing computed)

theorem recordKept_processAttestation {state after : BeaconState preset fork}
    {attestation : Attestation preset fork} {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    RecordKept state after := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processAttestation_of_altair altair] at computed
    obtain ⟨_, _, _, raised, raisedOk, written⟩ := processAttestationAltair_writes computed
    have last : RecordKept raised after := by
      rw [written]
      exact .of_validators rfl
    have flagged : ∀ (current : Bool) (participation : EpochParticipation preset fork),
        RecordKept state (setEpochParticipation state current participation) := by
      intro current participation
      unfold setEpochParticipation
      split <;> exact .of_validators rfl
    exact (flagged _ _).trans
      ((RecordKept.of_validators (increaseBalance_validators raisedOk)).trans last)
  obtain ⟨_, _, _, _, _, recorded, _⟩ :=
    processAttestation_records (Nat.lt_of_not_le altair) computed
  have kept := recordPendingAttestation_ok recorded
  split at kept <;>
  · obtain ⟨_, rest⟩ := kept
    exact .of_validators (by rw [← rest])

theorem recordKept_processVoluntaryExit {state after : BeaconState preset fork}
    {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    RecordKept state after :=
  recordKept_initiateValidatorExit (processVoluntaryExit_initiates computed)

/-- A change of BLS credentials writes credentials only over the BLS prefix 0x00. -/
theorem recordKept_processBlsToExecutionChange {state after : BeaconState preset fork}
    {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    RecordKept state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok computed
  exact .setValidator run.validatorOk run.nextOk rfl rfl

theorem recordKept_processWithdrawalRequest {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    RecordKept state after := by
  rcases withdrawalRequest_cases computed with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact .refl _
  · exact recordKept_initiateValidatorExit exited
  · exact .of_validators (requestPartialWithdrawal_kept withdrawn).1

theorem recordKept_queueConsolidation {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {sourceIndex : ValidatorIndex} {source : Validator}
    {targetIndex : ValidatorIndex}
    (found : state.validators.data[sourceIndex.toNat]? = some source)
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    RecordKept state after := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  exact (RecordKept.setValidator (old := source) (by exact getValidator_eq_ok_iff.mpr found)
    run.writtenOk rfl rfl).trans (by exact .of_validators rfl)

/-- A switch to compounding credentials moves the prefix from 0x01 to 0x02. -/
theorem recordKept_switchToCompoundingValidator {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {validator : Validator}
    (found : state.validators.data[index.toNat]? = some validator)
    (eth1 : hasEth1WithdrawalCredential validator = true)
    (computed : switchToCompoundingValidator state electra index = .ok after) :
    RecordKept state after := by
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps computed
  have same : run.validator = validator :=
    Option.some.inj ((getValidator_eq_ok_iff.mp run.validatorOk).symm.trans found)
  subst same
  have prefix_ : run.validator.withdrawalCredentials[0] = ETH1_ADDRESS_WITHDRAWAL_PREFIX[0] :=
    beq_iff_eq.mp eth1
  obtain ⟨_, queued⟩ := queueExcessActiveBalance_writes run.queuedOk
  exact (RecordKept.setValidator run.validatorOk run.switchedOk rfl rfl).trans
      (.of_validators (by show run.queued.validators = _; rw [queued]))

theorem recordKept_processConsolidationRequest {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    RecordKept state after := by
  rcases consolidationRequest_cases computed with rfl | ⟨_, _, accepted, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact .refl _
  · have valid := accepted.valid
    simp only [isValidSwitchToCompoundingRequest, Bool.and_eq_true] at valid
    exact recordKept_switchToCompoundingValidator accepted.found valid.1.1.2 switched
  · exact recordKept_queueConsolidation accepted.sourceAt queued

/-! ## Steps that keep the records and the queue -/

/-- A step that keeps each record, the size of the registry, the pending deposits and the slot. -/
structure QueueKept (state after : BeaconState preset fork) : Prop where
  records : RecordKept state after
  load : LoadKept state after
  slot : after.slot = state.slot

theorem QueueKept.refl (state : BeaconState preset fork) : QueueKept state state :=
  ⟨.refl state, .refl state, rfl⟩

theorem QueueKept.trans {state middle after : BeaconState preset fork}
    (one : QueueKept state middle) (two : QueueKept middle after) : QueueKept state after :=
  ⟨one.records.trans two.records, one.load.trans two.load, two.slot.trans one.slot⟩

theorem QueueKept.of_validators {state after : BeaconState preset fork}
    (validators : after.validators = state.validators := by rfl)
    (queue : after.pendingDeposits = state.pendingDeposits := by rfl)
    (slot : after.slot = state.slot := by rfl) : QueueKept state after :=
  ⟨.of_validators validators, ⟨by rw [validators], queue⟩, slot⟩

/-- The keys of the registry stay. -/
theorem QueueKept.validatorKeys_eq {state after : BeaconState preset fork}
    (kept : QueueKept state after) : validatorKeys after = validatorKeys state :=
  kept.records.validatorKeys_eq kept.load.1

/-- From Izar a consolidation request switches no validator, so it leaves the queue alone. -/
theorem queueKept_processConsolidationRequest (izar : .izar ≤ fork)
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    QueueKept state after := by
  rcases consolidationRequest_cases computed with rfl | ⟨_, _, accepted, -⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact .refl _
  · have valid := accepted.valid
    simp [isValidSwitchToCompoundingRequest, izar] at valid
  · exact ⟨recordKept_queueConsolidation accepted.sourceAt queued,
      loadKept_queueConsolidation queued, (frame_processConsolidationRequest computed).slot⟩

/-! ## The steps from Izar

A block changes the registry size or the queue only through its late registrations.

An epoch does so only through its pending deposits. -/

/-- A relation holds across the parent payload from Izar when it holds across these steps. -/
theorem processParentExecutionPayload_of_pq (pq : .pq ≤ fork)
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- It holds across a step that keeps the records and the queue.
    (keep : ∀ {s t}, QueueKept s t → R s t)
    -- It holds across a late registration.
    (late : ∀ {s t} {request : ValidatorPQRegistrationRequest},
      LateRegistration s pq request t → R s t)
    -- The fork is Gloas or later.
    {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    -- Processing the parent payload of `body` takes `state` to `after`.
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    -- The relation holds from `state` to `after`.
    R state after := by
  have izar : .izar ≤ fork := Nat.le_trans (by decide) pq
  have refl := fun s => keep (QueueKept.refl s)
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ |
    ⟨-, settled, deposited, _, consolidated, builderDeposited, _, _, _, settledOk, depositsOk,
      withdrawalsOk, consolidationsOk, buildersOk, exitsOk,
      registeredOk, -, rfl⟩
  · exact refl _
  · refine trans (m := settled) (keep ?_) <| trans (m := deposited) (keep ?_) <|
      trans (foldlM_ok_rel R refl trans (fun _ _ _ ok => keep
        ⟨recordKept_processWithdrawalRequest ok, loadKept_processWithdrawalRequest ok,
          (frame_processWithdrawalRequest ok).slot⟩)
          withdrawalsOk) <|
      trans (foldlM_ok_rel R refl trans (fun _ _ _ ok => keep
        (queueKept_processConsolidationRequest izar ok)) consolidationsOk) <|
      trans (s := consolidated) (m := builderDeposited) (keep ?_) <|
      trans (foldlM_ok_rel R refl trans (fun _ _ _ ok => keep (by
        obtain ⟨_, rfl⟩ := processBuilderExitRequest_builders ok
        exact .of_validators)) exitsOk) <|
      trans (processParentPqRegistrations_of R refl trans
        (fun _ _ _ => keep .of_validators) (fun run => late run) registeredOk) <|
      keep .of_validators
    · rw [settleParentPayment_eq settledOk]
      exact .of_validators
    · -- From Izar no deposit request is applied.
      simp only [ExecutionRequests.appliedDeposits, pq, ↓reduceIte, List.foldlM_nil, pure,
        Except.pure, Except.ok.injEq] at depositsOk
      exact depositsOk ▸ .refl _
    · exact foldlM_ok_rel QueueKept QueueKept.refl (fun one two => one.trans two)
        (fun _ _ _ ok => by
          obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders ok
          exact .of_validators) buildersOk

/-- A relation holds across a block from Izar when it holds across these steps. -/
theorem processBlock_of_pq (pq : .pq ≤ fork)
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- It holds across a step that keeps the records and the queue.
    (keep : ∀ {s t}, QueueKept s t → R s t)
    -- It holds across a late registration.
    (late : ∀ {s t} {request : ValidatorPQRegistrationRequest},
      LateRegistration s pq request t → R s t)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {state after : BeaconState preset fork}
    -- Processing `block` takes `state` to `after`, and then the relation holds across it.
    (computed : processBlock config checks engine state block = .ok after) : R state after := by
  have izar : .izar ≤ fork := Nat.le_trans (by decide) pq
  have refl := fun s => keep (QueueKept.refl s)
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput computed
  have tail : after = last := by
    have late : ¬ (Fork.altair ≤ fork ∧ fork < .izar) := fun during =>
      absurd during.2 (Nat.not_lt_of_ge izar)
    simp only [late, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at synced
    exact synced.symm
  subst tail
  have head : R state input :=
    started.step_of R refl trans
      (fun _ paid => processParentExecutionPayload_of_pq pq R trans keep late paid)
      (fun headed => by
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
        exact keep .of_validators)
      (fun _ executed => keep ⟨.of_validators (processBlockExecution_validators executed),
        loadKept_processBlockExecution executed, (frame_processBlockExecution executed).slot⟩)
      (fun revealed => by
        obtain ⟨_, rfl⟩ := processRandao_eq revealed
        exact keep .of_validators)
      (fun _ voted => by
        obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
        rw [← rest]
        exact keep .of_validators)
  rcases processOperations_cut_of R refl trans
      (fun ok => keep ⟨recordKept_processProposerSlashing ok, loadKept_processProposerSlashing ok,
        (frame_processProposerSlashing ok).slot⟩)
      (fun ok => keep ⟨recordKept_processAttesterSlashing ok, loadKept_processAttesterSlashing ok,
        (frame_processAttesterSlashing ok).slot⟩)
      (fun ok => keep ⟨recordKept_processAttestation ok, loadKept_processAttestation ok,
        (frame_processAttestation ok).slot⟩)
      (fun ok => keep ⟨recordKept_processVoluntaryExit ok, loadKeptLaws.processVoluntaryExit ok,
        (frame_processVoluntaryExit ok).slot⟩)
      (fun ok => keep ⟨recordKept_processBlsToExecutionChange ok,
        loadKeptLaws.processBlsToExecutionChange ok, (frame_processBlsToExecutionChange ok).slot⟩)
          operated with
    ⟨_, operations⟩ | ⟨early, -⟩
  · exact trans head operations
  · exact absurd (Nat.le_trans (by decide) izar) early

/-- The registry updates write only epochs, so they keep each record. -/
private theorem recordKept_processRegistryUpdates {state after : BeaconState preset fork}
    (computed : processRegistryUpdates config state = .ok after) : RecordKept state after := by
  by_cases electra : .pectra ≤ fork
  · refine processRegistryUpdates_invariant_of_electra electra (RecordKept state)
      (fun _ _ _ _ _ before ok => before.trans ?_) (.refl state) computed
    simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, found, ok⟩ := ok
    split at ok
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, _, set⟩ := ok
      exact .setValidatorAt found set rfl rfl
    split at ok
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, _, exited⟩ := ok
      exact recordKept_initiateValidatorExit exited
    split at ok
    · exact .setValidatorAt found (liftAccessor_ok.mp ok) rfl rfl
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      exact ok ▸ .refl _
  obtain ⟨_, _, updatedOk, _, activated⟩ :=
    processRegistryUpdates_ok_of_lt_electra (Nat.lt_of_not_le electra) computed
  refine (RecordKept.foldlM (fun _ _ _ ok => ?_) updatedOk).trans
    (RecordKept.foldlM (fun _ _ _ ok => ?_) activated)
  · simp only [updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨old, found, queued, queuedOk, _, markedOk, ok⟩ := ok
    have same : queued.pubkey = old.pubkey ∧ queued.executionAddress = old.executionAddress := by
      unfold queueForActivation at queuedOk
      split at queuedOk
      · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at queuedOk
        obtain ⟨_, _, rfl⟩ := queuedOk
        exact ⟨rfl, rfl⟩
      · simp only [pure, Except.pure, Except.ok.injEq] at queuedOk
        exact queuedOk ▸ ⟨rfl, rfl⟩
    have set := RecordKept.setValidatorAt found markedOk same.1 same.2
    split at ok
    · simp only [bind_ok_iff, liftAccessor_ok] at ok
      obtain ⟨_, _, exited⟩ := ok
      exact set.trans (recordKept_initiateValidatorExit exited)
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      exact ok ▸ set
  · simp only [activateValidator, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, found, _, _, set⟩ := ok
    exact .setValidator found set rfl rfl

/-- From PQ, each stage of an epoch other than the pending deposits keeps each record. -/
theorem recordKept_epochStage {k : EpochStage} {state after : BeaconState preset fork}
    (other : k ≠ .pendingDeposits) (edge : EpochStage.Edge config checks k state after) :
    RecordKept state after := by
  by_cases kept : k ≠ .registry ∧ k ≠ .pendingDeposits ∧ k ≠ .effectiveBalances ∧
      (.pq ≤ fork → k ≠ .pendingConsolidations)
  · exact .of_validators (edge.validators_eq kept)
  cases k
  case registry =>
    simp only [EpochStage.Edge] at edge
    exact recordKept_processRegistryUpdates edge
  case effectiveBalances =>
    simp only [EpochStage.Edge] at edge
    refine processEffectiveBalanceUpdates_induction (RecordKept state)
      (fun _ _ _ before ok => before.trans ?_) (.refl state) edge
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨validator, found, _, _, _, _, set⟩ := ok
    exact .setValidatorAt found set rfl rfl
  case pendingConsolidations =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · intro i v found
      obtain ⟨w, read, same⟩ := (processPendingConsolidations_kept edge).1.lookup found
      have address : w.executionAddress = v.executionAddress := by
        have equal := congrArg Validator.executionAddress same
        exact equal
      have key : w.pubkey = v.pubkey := by
        have equal := congrArg Validator.pubkey same
        exact equal
      exact ⟨w, read, key, address⟩
    · subst edge
      exact .refl _
  all_goals first
    | exact absurd rfl other
    | exact absurd ⟨nofun, nofun, nofun, fun _ => nofun⟩ kept

/-- Each stage of an epoch other than the pending deposits keeps the registry size and the queue.
-/
theorem loadKept_epochStage {k : EpochStage} {state after : BeaconState preset fork}
    (other : k ≠ .pendingDeposits)
    (computed : EpochStage.action config checks k state = .ok after) : LoadKept state after := by
  have edge := EpochStage.action_cases.mp computed
  cases k
  case justification => exact loadKept_justification edge
  case payments =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact loadKept_builderPayments edge
    · exact edge ▸ LoadKept.refl _
  case participation =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · subst edge
      exact ⟨rfl, rfl⟩
    · exact loadKeptLaws.processParticipationRecordUpdates edge
  case pendingDeposits => exact absurd rfl other
  all_goals exact loadKeptLaws.epochEdge (by simp) computed

/-- A relation holds across a slot from Izar when it holds across these steps. -/
theorem advanceSlot_of_pq (pq : .pq ≤ fork)
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- It holds across a step that keeps the records and the queue.
    (keep : ∀ {s t}, QueueKept s t → R s t)
    {state after : BeaconState preset fork}
    -- It holds across the pending deposits of an epoch, which read the last finalized checkpoint.
    (deposits : ∀ {s t} {electra : .pectra ≤ fork},
      s.finalizedCheckpoint = after.finalizedCheckpoint →
      processPendingDepositsIzar s electra = .ok t → R s t)
    -- The slot ends with the new slot number.
    (finish : ∀ s next, R s { s with slot := next })
    -- Advancing `state` one slot gives `after`, and then the relation holds across it.
    (computed : advanceSlot config checks state = .ok after) : R state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  refine trans (m := run.cached) ?_ (trans (m := run.epoched) ?_ (finish _ _))
  · obtain ⟨_, eq⟩ := processSlot_ok run.cachedOk
    exact keep (by rw [eq]; exact .of_validators)
  obtain ⟨_, epochedOk⟩ | ⟨_, unchanged⟩ := processEpochIfLastSlot_cases run.epochedOk
  · obtain ⟨reset, deposited, head, depositedOk, rest⟩ :=
      processEpoch_cut .pendingDeposits epochedOk
    -- Every other stage keeps the records and the queue.
    have others {ks : List EpochStage} {a b : BeaconState preset fork}
        (trace : EpochTrace (EpochStage.action config checks) ks a b)
        (without : EpochStage.pendingDeposits ∉ ks) : QueueKept a b := by
      refine trace.transport QueueKept QueueKept.refl (fun one two => one.trans two) ?_
      intro stage member s t ok
      have deposit : stage ≠ .pendingDeposits := fun same => without (same ▸ member)
      have edge := EpochStage.action_cases.mp ok
      refine ⟨recordKept_epochStage deposit edge, loadKept_epochStage deposit ok, ?_⟩
      by_cases justification : stage = .justification
      · subst justification
        exact processJustificationAndFinalization_slot edge
      · exact (edge.frame justification).slot
    have edge := EpochStage.action_cases.mp depositedOk
    -- The stages after the pending deposits keep the finalized checkpoint.
    have finalized : run.epoched.finalizedCheckpoint = deposited.finalizedCheckpoint := by
      refine rest.transport (fun a b : BeaconState preset fork =>
        b.finalizedCheckpoint = a.finalizedCheckpoint) (fun _ => rfl)
          (fun one two => two.trans one) ?_
      intro stage member s t ok
      exact ((EpochStage.action_cases.mp ok).frame (by rintro rfl; revert member; decide)).finalized
    refine trans (keep (others head (by decide))) (trans ?_ (keep (others rest (by decide))))
    have before := (edge.frame (by decide)).finalized
    simp only [EpochStage.Edge] at edge
    split at edge
    · unfold processPendingDepositsAtFork at edge
      rw [ite_eq_left pq] at edge
      exact deposits (before.symm.trans finalized.symm) edge
    · exact edge ▸ keep (.refl _)
  · rw [unchanged]
    exact keep (.refl _)

/-! ## Distinct keys from Izar -/

/-- No two validators share a key, now or after the queued deposits create their validators.

Each queued deposit names the key of its new validator, which no validator holds yet.

No two queued deposits name one key. -/
structure KeysDistinct (pq : .pq ≤ fork) (state : BeaconState preset fork) : Prop where
  registry : PubkeysDistinct state
  queue : ((state.pendingDeposits (Nat.le_trans (by decide) pq)).data.toList.map (·.pubkey)).Nodup
  fresh : ∀ d ∈ (state.pendingDeposits (Nat.le_trans (by decide) pq)).data,
    d.pubkey ∉ validatorKeys state
  named : ∀ d ∈ (state.pendingDeposits (Nat.le_trans (by decide) pq)).data,
    d.pubkey = requestPubkey (requestXmssPubkey d.pubkey.bytes)

theorem KeysDistinct.of_queueKept {pq : .pq ≤ fork} {state after : BeaconState preset fork}
    (holds : KeysDistinct pq state) (kept : QueueKept state after) : KeysDistinct pq after := by
  have keys := kept.validatorKeys_eq
  have queue := kept.load.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold PubkeysDistinct
    rw [keys]
    exact holds.registry
  · rw [queue]; exact holds.queue
  · rw [queue, keys]; exact holds.fresh
  · rw [queue]; exact holds.named

/-- **A late registration keeps the keys distinct.**

It is ignored when a validator or a queued deposit has its key. -/
theorem KeysDistinct.lateRegistration {pq : .pq ≤ fork} {state after : BeaconState preset fork}
    {request : ValidatorPQRegistrationRequest} (holds : KeysDistinct pq state)
    (run : LateRegistration state pq request after) : KeysDistinct pq after := by
  have keys : validatorKeys after = validatorKeys state := by
    unfold validatorKeys
    rw [run.validators_eq]
  have absent : requestPubkey (pqKey request.pqData) ∉ validatorKeys state := by
    intro member
    simp only [validatorKeys, List.mem_map, Array.mem_toList_iff] at member
    obtain ⟨v, inside, key⟩ := member
    obtain ⟨i, bound, rfl⟩ := Array.mem_iff_getElem.mp inside
    have none := run.fresh
    simp only [findValidatorByPubkey] at none
    exact absurd (Array.findFinIdx?_eq_none_iff.mp none _ inside) (by simp [key])
  obtain ⟨_, _, pending, eq, -, -, queue⟩ := run.after_eq
  have data := (congrArg (fun s : BeaconState preset fork =>
    (s.pendingDeposits (Nat.le_trans (by decide) pq)).data) eq).trans queue
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold PubkeysDistinct
    rw [keys]
    exact holds.registry
  · rw [data, Array.toList_push, List.map_append, List.nodup_append]
    refine ⟨holds.queue, by simp, ?_⟩
    intro key member other single equal
    obtain ⟨d, queued, rfl⟩ := List.mem_map.mp member
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at single
    exact run.unqueued d (Array.mem_toList_iff.mp queued) (equal.trans single)
  · intro d member
    rw [keys]
    rw [data, Array.mem_push] at member
    rcases member with old | rfl
    · exact holds.fresh d old
    · exact absent
  · intro d member
    rw [data, Array.mem_push] at member
    rcases member with old | rfl
    · exact holds.named d old
    · simp only [lateRegistrationDeposit, requestXmssPubkey_requestPubkey]

/-- **The pending deposits of an epoch keep the keys distinct**, though they compare no keys. -/
theorem KeysDistinct.processPendingDepositsIzar {pq : .pq ≤ fork}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    (holds : KeysDistinct pq state)
    (computed : processPendingDepositsIzar state electra = .ok after) :
    KeysDistinct pq after := by
  obtain ⟨ready, split, registry⟩ := (processPendingDepositsIzar_frame computed).registry
  have queue := holds.queue
  have fresh := holds.fresh
  have named := holds.named
  simp only [← Array.mem_toList_iff, ← split] at queue fresh named
  rw [List.map_append, List.nodup_append] at queue
  obtain ⟨readyDistinct, restDistinct, apart⟩ := queue
  have keys : validatorKeys after = validatorKeys state ++ ready.map (·.pubkey) := by
    simp only [validatorKeys, registry, Array.toList_append, List.map_append, List.map_map]
    refine congrArg _ (List.map_congr_left fun d member => ?_)
    exact (named d (List.mem_append_left _ member)).symm
  refine ⟨?_, restDistinct, fun d member => ?_, fun d member => ?_⟩
  · unfold PubkeysDistinct
    rw [keys, List.nodup_append]
    refine ⟨holds.registry, readyDistinct, fun key old other new equal => ?_⟩
    obtain ⟨d, member, rfl⟩ := List.mem_map.mp new
    exact fresh d (List.mem_append_left _ member) (equal ▸ old)
  · rw [← Array.mem_toList_iff] at member
    rw [keys, List.mem_append]
    rintro (old | new)
    · exact fresh d (List.mem_append_right _ member) old
    · exact apart _ new _ (List.mem_map_of_mem member) rfl
  · exact named d (List.mem_append_right _ (Array.mem_toList_iff.mpr member))

theorem KeysDistinct.processBlock {pq : .pq ≤ fork} {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {state after : BeaconState preset fork}
    (holds : KeysDistinct pq state)
    (computed : processBlock config checks engine state block = .ok after) :
    KeysDistinct pq after :=
  processBlock_of_pq pq (fun s t => KeysDistinct pq s → KeysDistinct pq t)
    (fun one two holds => two (one holds)) (fun kept holds => holds.of_queueKept kept)
    (fun run holds => holds.lateRegistration run) computed holds

theorem KeysDistinct.advanceSlot {pq : .pq ≤ fork} {state after : BeaconState preset fork}
    (holds : KeysDistinct pq state) (computed : advanceSlot config checks state = .ok after) :
    KeysDistinct pq after :=
  advanceSlot_of_pq pq (fun s t => KeysDistinct pq s → KeysDistinct pq t)
    (fun one two holds => two (one holds)) (fun kept holds => holds.of_queueKept kept)
    (fun _ ok holds => holds.processPendingDepositsIzar ok)
    (fun _ _ holds => ⟨holds.registry, holds.queue, holds.fresh, holds.named⟩) computed holds

end EthLib.Consensus
