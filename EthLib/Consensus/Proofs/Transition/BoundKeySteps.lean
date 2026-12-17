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

Each validator keeps its position and its key.

Its credentials keep bytes 1 to 31, and their prefix stays or moves from 0x01 to 0x02.

A change of BLS credentials, from the prefix 0x00, is the one exception.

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

/-- Credentials `later` follow from `first`, unless `first` has the BLS prefix 0x00.

A change of BLS credentials rewrites the whole field, and only from the prefix 0x00. -/
def CredentialsReach (first later : Bytes32) : Prop :=
  first[0] = BLS_WITHDRAWAL_PREFIX[0] ∨ CredentialsFrom first later

theorem CredentialsFrom.refl (credentials : Bytes32) : CredentialsFrom credentials credentials :=
  ⟨fun _ _ _ => rfl, .inl rfl⟩

theorem CredentialsFrom.trans {first second third : Bytes32} (one : CredentialsFrom first second)
    (two : CredentialsFrom second third) : CredentialsFrom first third := by
  refine ⟨fun j inside positive => (two.1 j inside positive).trans (one.1 j inside positive), ?_⟩
  rcases one.2 with same | ⟨eth1, compounding⟩ <;> rcases two.2 with same' | ⟨eth1', compounding'⟩
  · exact .inl (same'.trans same)
  · exact .inr ⟨same.symm.trans eth1', compounding'⟩
  · exact .inr ⟨eth1, same'.trans compounding⟩
  · exact absurd (compounding.symm.trans eth1') (by decide)

theorem CredentialsReach.refl (credentials : Bytes32) : CredentialsReach credentials credentials :=
  .inr (.refl credentials)

theorem CredentialsReach.trans {first second third : Bytes32} (one : CredentialsReach first second)
    (two : CredentialsReach second third) : CredentialsReach first third := by
  rcases one with bls | earlier
  · exact .inl bls
  rcases two with bls | later
  · -- Credentials that follow from others have the BLS prefix only if the others have it.
    rcases earlier.2 with same | ⟨-, compounding⟩
    · exact .inl (same.symm.trans bls)
    · exact absurd (compounding.symm.trans bls) (by decide)
  · exact .inr (earlier.trans later)

/-- Credentials that do not start with the BLS prefix reach only the credentials that follow. -/
theorem CredentialsReach.credentialsFrom {first later : Bytes32}
    (reach : CredentialsReach first later) (notBls : first[0] ≠ BLS_WITHDRAWAL_PREFIX[0]) :
    CredentialsFrom first later :=
  reach.resolve_left notBls

/-- The switch to compounding credentials rewrites only the prefix, from 0x01 to 0x02. -/
theorem credentialsFrom_switch {credentials : Bytes32}
    (eth1 : credentials[0] = ETH1_ADDRESS_WITHDRAWAL_PREFIX[0]) :
    CredentialsFrom credentials (credentials.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0]) :=
  ⟨fun j _ positive => by simp [Nat.ne_of_lt positive], .inr ⟨eth1, by simp⟩⟩

/-! ## The records of the registry -/

/-- Each validator keeps its position and its key, and its credentials reach their new value. -/
def RecordKept (state after : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
    ∃ w, after.validators.data[i]? = some w ∧ w.pubkey = v.pubkey ∧
      CredentialsReach v.withdrawalCredentials w.withdrawalCredentials

namespace RecordKept

variable {state after : BeaconState preset fork}

theorem refl (state : BeaconState preset fork) : RecordKept state state :=
  fun _ v found => ⟨v, found, rfl, .refl _⟩

theorem trans {middle : BeaconState preset fork} (one : RecordKept state middle)
    (two : RecordKept middle after) : RecordKept state after := fun i v found => by
  obtain ⟨m, atMiddle, mKey, mReach⟩ := one i v found
  obtain ⟨w, atAfter, wKey, wReach⟩ := two i m atMiddle
  exact ⟨w, atAfter, wKey.trans mKey, mReach.trans wReach⟩

/-- A state with the same registry keeps each record. -/
theorem of_validators (same : after.validators = state.validators) : RecordKept state after :=
  fun _ v found => ⟨v, by rw [same]; exact found, rfl, .refl _⟩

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

/-- Replacing a validator by one with its key and reachable credentials. -/
theorem putValidator {index : Nat} {validator : Validator}
    (inside : index < state.validators.data.size)
    (key : validator.pubkey = state.validators.data[index].pubkey)
    (reach : CredentialsReach state.validators.data[index].withdrawalCredentials
      validator.withdrawalCredentials) :
    RecordKept state (state.putValidator index inside validator) := by
  intro other old found
  simp only [BeaconState.putValidator, RootedForkList.data_set, Array.getElem?_set]
  split
  · rename_i same
    subst same
    have equal : state.validators.data[index] = old := by
      rw [Array.getElem?_eq_getElem inside] at found
      exact Option.some.inj found
    exact ⟨validator, by simp, equal ▸ key, equal ▸ reach⟩
  · exact ⟨old, found, rfl, .refl _⟩

theorem setValidator {index : ValidatorIndex} {old validator : Validator}
    (found : getValidator state index = .ok old)
    (set : state.setValidator index validator = .ok after)
    (key : validator.pubkey = old.pubkey)
    (reach : CredentialsReach old.withdrawalCredentials validator.withdrawalCredentials) :
    RecordKept state after := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  have read : state.validators.data[index.toNat] = old := by
    have read := getValidator_eq_ok_iff.mp found
    rw [Array.getElem?_eq_getElem inside] at read
    exact Option.some.inj read
  exact putValidator inside (read ▸ key) (read ▸ reach)

theorem setValidatorAt {position : Nat} {old validator : Validator}
    (found : getValidatorAt state position = .ok old)
    (set : state.setValidatorAt position validator = .ok after)
    (key : validator.pubkey = old.pubkey)
    (reach : CredentialsReach old.withdrawalCredentials validator.withdrawalCredentials) :
    RecordKept state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have read : state.validators.data[position] = old := by
    have read := getValidatorAt_eq_ok_iff.mp found
    rw [Array.getElem?_eq_getElem inside] at read
    exact Option.some.inj read
  exact putValidator inside (read ▸ key) (read ▸ reach)

/-- A write that keeps every field the relation reads but the epochs keeps each record. -/
theorem setValidator_same {index : ValidatorIndex} {old validator : Validator}
    (found : getValidator state index = .ok old)
    (set : state.setValidator index validator = .ok after)
    (key : validator.pubkey = old.pubkey)
    (credentials : validator.withdrawalCredentials = old.withdrawalCredentials) :
    RecordKept state after :=
  setValidator found set key (credentials ▸ .refl _)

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
  · have same := (exitQueue_validators_removed queue).1
    exact (RecordKept.of_validators same).trans <|
      .setValidator_same ((getValidator_of_validators_eq same index).trans found) set rfl rfl

theorem recordKept_slashValidator {state after : BeaconState preset fork}
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    RecordKept state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  have cancelled : after.validators = run.last.validators := by
    rw [done, run.validators_result]
  have lowered : run.lowered.validators = run.marked.validators := by
    have same := decreaseBalance_validators run.loweredOk
    exact same
  have raised : run.raised.validators = run.lowered.validators :=
    increaseBalance_validators run.raisedOk
  have last : run.last.validators = run.raised.validators :=
    increaseBalance_validators run.lastOk
  exact (recordKept_initiateValidatorExit run.exitedOk).trans <|
    (RecordKept.setValidator_same run.validatorOk run.markedOk rfl rfl).trans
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
  exact .setValidator run.validatorOk run.nextOk rfl (.inl run.blsPrefix)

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
  exact (RecordKept.setValidator_same (old := source) (by exact getValidator_eq_ok_iff.mpr found)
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
  exact (RecordKept.setValidator run.validatorOk run.switchedOk rfl
    (.inr (credentialsFrom_switch prefix_))).trans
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

theorem recordKept_processVoluntaryExitRequest {state after : BeaconState preset fork}
    {pq : .izar ≤ fork} {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    RecordKept state after := by
  rcases processVoluntaryExitRequest_cases computed with rfl | ⟨_, exited⟩
  · exact .refl _
  · exact recordKept_initiateValidatorExit exited

/-! ## The queue of pending deposits through the writes of a block -/

/-- A step keeps each record, and only appends to the queue of pending deposits.

Each deposit that it appends names no BLS key, or the key of a validator after it. -/
structure DepositsKept (state after : BeaconState preset fork) : Prop where
  records : RecordKept state after
  queue : ∀ electra : .pectra ≤ fork, ∃ added : List PendingDeposit,
    (after.pendingDeposits electra).data.toList =
        (state.pendingDeposits electra).data.toList ++ added ∧
      ∀ deposit ∈ added,
        isLegacyPubkey deposit.pubkey.bytes = false ∨ deposit.pubkey ∈ validatorKeys after

namespace DepositsKept

variable {state after : BeaconState preset fork}

theorem refl (state : BeaconState preset fork) : DepositsKept state state :=
  ⟨.refl state, fun _ => ⟨[], by simp, by simp⟩⟩

theorem trans {middle : BeaconState preset fork} (one : DepositsKept state middle)
    (two : DepositsKept middle after) : DepositsKept state after := by
  refine ⟨one.records.trans two.records, fun electra => ?_⟩
  obtain ⟨first, firstEq, firstNamed⟩ := one.queue electra
  obtain ⟨second, secondEq, secondNamed⟩ := two.queue electra
  refine ⟨first ++ second, by rw [secondEq, firstEq, List.append_assoc], fun deposit member => ?_⟩
  rcases List.mem_append.mp member with early | late
  · exact (firstNamed deposit early).imp_right two.records.keys_mem
  · exact secondNamed deposit late

/-- A step that keeps each record and the queue. -/
theorem of_queue (records : RecordKept state after)
    (queue : after.pendingDeposits = state.pendingDeposits) : DepositsKept state after :=
  ⟨records, fun _ => ⟨[], by rw [queue]; simp, by simp⟩⟩

/-- A step that keeps the registry and the queue. -/
theorem of_validators (validators : after.validators = state.validators := by rfl)
    (queue : after.pendingDeposits = state.pendingDeposits := by rfl) : DepositsKept state after :=
  .of_queue (.of_validators validators) queue

/-- A step that keeps each record, the size of the registry and the queue. -/
theorem of_load (records : RecordKept state after) (load : LoadKept state after) :
    DepositsKept state after :=
  .of_queue records load.2

theorem foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    {items : List α} (kept : ∀ s x s', x ∈ items → step s x = .ok s' → DepositsKept s s')
    (computed : items.foldlM step state = .ok after) : DepositsKept state after :=
  foldlM_ok_invariant_of_mem (DepositsKept state)
    (fun _ x _ member before ok => before.trans (kept _ x _ member ok)) (.refl state) computed

/-- A write of one validator keeps the queue. -/
theorem setValidator {index : ValidatorIndex} {old validator : Validator}
    (found : getValidator state index = .ok old)
    (set : state.setValidator index validator = .ok after)
    (key : validator.pubkey = old.pubkey)
    (reach : CredentialsReach old.withdrawalCredentials validator.withdrawalCredentials) :
    DepositsKept state after := by
  refine .of_queue (.setValidator found set key reach) ?_
  obtain ⟨_, rfl⟩ := setValidator_ok set
  rfl

end DepositsKept

/-- From PQ a deposit request appends a deposit that names no BLS key, or changes nothing. -/
theorem depositsKept_processDepositRequest (pq : .pq ≤ fork) {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    DepositsKept state after := by
  by_cases legacy : isLegacyPubkey request.pubkey.bytes = true
  · rw [processDepositRequest_of_legacy electra (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq) legacy] at computed
    cases computed
    exact .refl _
  rcases processDepositRequest_unchanged_or_push computed with rfl | pushed
  · exact .refl _
  refine ⟨.of_validators (processDepositRequest_registry_balances computed).1, fun _ =>
    ⟨[⟨request.pubkey, request.withdrawalCredentials, request.amount, request.signature,
      state.slot⟩], by rw [pushed]; simp, fun deposit member => ?_⟩⟩
  rw [List.mem_singleton] at member
  subst member
  exact .inl (Bool.eq_false_iff.mpr legacy)

/-- The excess balance of a validator waits as a deposit for the key of that validator. -/
theorem depositsKept_queueExcessActiveBalance {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : queueExcessActiveBalance state electra index = .ok after) :
    DepositsKept state after := by
  obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps computed
  have validators : run.result.validators = state.validators := by
    rw [run.result_writes]
  by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance
  · refine ⟨.of_validators validators, fun _ => ⟨[⟨run.validator.pubkey,
      run.validator.withdrawalCredentials, run.balance - preset.MIN_ACTIVATION_BALANCE,
      excessDepositSignature fork, GENESIS_SLOT⟩], ?_, ?_⟩⟩
    · rw [run.pendingDeposits_result, ite_eq_left above,
        appendWithinLimit_data (run.pendingOk above)]
      simp
    · intro deposit member
      rw [List.mem_singleton] at member
      subst member
      refine .inr ?_
      simp only [validatorKeys, validators, List.mem_map, Array.mem_toList_iff]
      exact ⟨run.validator, mem_of_getValidator (run.validatorOk above), rfl⟩
  · exact .of_validators validators
      (funext fun _ => by rw [run.pendingDeposits_result, ite_eq_right above])

theorem depositsKept_processConsolidationRequest {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    DepositsKept state after := by
  rcases consolidationRequest_cases computed with rfl | ⟨_, _, accepted, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact .refl _
  · have valid := accepted.valid
    simp only [isValidSwitchToCompoundingRequest, Bool.and_eq_true] at valid
    obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    have same : run.validator = _ :=
      Option.some.inj ((getValidator_eq_ok_iff.mp run.validatorOk).symm.trans accepted.found)
    have eth1 : run.validator.withdrawalCredentials[0] = ETH1_ADDRESS_WITHDRAWAL_PREFIX[0] := by
      rw [same]
      exact beq_iff_eq.mp valid.1.1.2
    exact (DepositsKept.setValidator run.validatorOk run.switchedOk rfl
      (.inr (credentialsFrom_switch eth1))).trans
      (depositsKept_queueExcessActiveBalance run.queuedOk)
  · exact .of_load (recordKept_queueConsolidation accepted.sourceAt queued)
      (loadKept_queueConsolidation queued)

theorem depositsKept_processWithdrawalRequest {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    DepositsKept state after :=
  .of_load (recordKept_processWithdrawalRequest computed)
    (loadKept_processWithdrawalRequest computed)

theorem depositsKept_initiateValidatorExit {state after : BeaconState preset fork}
    {index : ValidatorIndex} (computed : initiateValidatorExit config state index = .ok after) :
    DepositsKept state after :=
  .of_load (recordKept_initiateValidatorExit computed) (loadKeptLaws.initiateValidatorExit computed)

theorem depositsKept_processVoluntaryExitRequest {state after : BeaconState preset fork}
    {pq : .izar ≤ fork} {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    DepositsKept state after := by
  rcases processVoluntaryExitRequest_cases computed with rfl | ⟨_, exited⟩
  · exact .refl _
  · exact depositsKept_initiateValidatorExit exited

theorem depositsKept_processValidatorPreregistrationRequest {state after : BeaconState preset fork}
    {izar : .izar ≤ fork} {request : ValidatorPreregistrationRequest}
    (computed : processValidatorPreregistrationRequest state izar request = .ok after) :
    DepositsKept state after := by
  unfold processValidatorPreregistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact .of_validators)

/-- From PQ, the payload of the parent block keeps each record and only appends to the queue. -/
theorem depositsKept_processParentExecutionPayload (pq : .pq ≤ fork)
    {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    DepositsKept state after := by
  rcases processParentExecutionPayload_cases computed with rfl | applied
  · exact .refl _
  obtain ⟨settled, requested, _, settledOk, requestedOk, -, rfl⟩ :=
    applyParentExecutionPayload_writes applied
  have zero : DepositsKept state settled := by
    rw [settleParentPayment_eq settledOk]
    exact .of_validators
  simp only [processParentRequests, bind_ok_iff, ← Array.foldlM_toList] at requestedOk
  obtain ⟨_, depositsOk, _, withdrawalsOk, _, consolidationsOk, _, buildersOk, exited, exitsOk,
    rest⟩ := requestedOk
  have one := DepositsKept.foldlM (fun _ _ _ _ ok => depositsKept_processDepositRequest pq ok)
    depositsOk
  have two := DepositsKept.foldlM (fun _ _ _ _ ok => depositsKept_processWithdrawalRequest ok)
    withdrawalsOk
  have three := DepositsKept.foldlM
    (fun _ _ _ _ ok => depositsKept_processConsolidationRequest ok) consolidationsOk
  have four := DepositsKept.foldlM (fun _ _ _ _ ok => by
      obtain ⟨_, _, _, rfl⟩ := processBuilderDepositRequest_builders ok
      exact .of_validators) buildersOk
  have five := DepositsKept.foldlM (fun _ _ _ _ ok => by
      obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders ok
      exact .of_validators) exitsOk
  have six : DepositsKept exited requested := by
    simp only [show Fork.izar ≤ fork from Nat.le_trans (by decide) pq, ↓reduceDIte,
      bind_ok_iff] at rest
    obtain ⟨_, preregisteredOk, _, builderPre, exitedOk⟩ := rest
    exact (DepositsKept.foldlM
        (fun _ _ _ _ ok => depositsKept_processValidatorPreregistrationRequest ok)
        (by simpa only [← Array.foldlM_toList] using preregisteredOk)).trans <|
      (DepositsKept.foldlM (fun _ _ _ _ ok => by
        obtain ⟨_, rfl⟩ := processBuilderPreregistrationRequest_eq ok
        exact .of_validators) (by simpa only [← Array.foldlM_toList] using builderPre)).trans
      (DepositsKept.foldlM (fun _ _ _ _ ok => depositsKept_processVoluntaryExitRequest ok)
        (by simpa only [← Array.foldlM_toList] using exitedOk))
  exact zero.trans (one.trans (two.trans (three.trans (four.trans (five.trans
    (six.trans .of_validators))))))

/-- From PQ, a block keeps each record and only appends to the queue of pending deposits. -/
theorem depositsKept_processBlock (pq : .pq ≤ fork) {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {state after : BeaconState preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    DepositsKept state after := by
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput computed
  have tail : after = last := by
    have late : ¬ (Fork.altair ≤ fork ∧ fork < .izar) := fun during =>
      absurd during.2 (Nat.not_lt_of_ge (Nat.le_trans (by decide) pq))
    simp only [late, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at synced
    exact synced.symm
  subst tail
  have head : DepositsKept state input :=
    started.step_of DepositsKept DepositsKept.refl (fun one two => one.trans two)
      (fun _ paid => depositsKept_processParentExecutionPayload pq paid)
      (fun headed => by
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
        exact .of_validators)
      (fun _ executed => .of_load (.of_validators (processBlockExecution_validators executed))
        (loadKept_processBlockExecution executed))
      (fun revealed => by
        obtain ⟨_, rfl⟩ := processRandao_eq revealed
        exact .of_validators)
      (fun _ voted => by
        obtain ⟨_, _, rest⟩ := processEth1Data_eq voted
        rw [← rest]
        exact .of_validators)
  rcases processOperations_cut_of DepositsKept DepositsKept.refl (fun one two => one.trans two)
      (fun ok => .of_load (recordKept_processProposerSlashing ok)
        (loadKept_processProposerSlashing ok))
      (fun ok => .of_load (recordKept_processAttesterSlashing ok)
        (loadKept_processAttesterSlashing ok))
      (fun ok => .of_load (recordKept_processAttestation ok) (loadKept_processAttestation ok))
      (fun ok => .of_load (recordKept_processVoluntaryExit ok)
        (loadKeptLaws.processVoluntaryExit ok))
      (fun ok => .of_load (recordKept_processBlsToExecutionChange ok)
        (loadKeptLaws.processBlsToExecutionChange ok)) operated with
    ⟨_, operations⟩ | ⟨early, -⟩
  · exact head.trans operations
  · exact absurd (Nat.le_trans (by decide) pq) early

/-! ## Steps that keep the registry -/

/-- A step that keeps the size of the registry and each record, and only appends to the queue.

It also keeps one balance for each validator. -/
structure RecordsKept (state after : BeaconState preset fork) : Prop where
  size : after.validators.data.size = state.validators.data.size
  kept : DepositsKept state after
  balancesMatch : BalancesMatch state → BalancesMatch after

namespace RecordsKept

variable {state after : BeaconState preset fork}

theorem refl (state : BeaconState preset fork) : RecordsKept state state :=
  ⟨rfl, .refl state, id⟩

theorem trans {middle : BeaconState preset fork} (one : RecordsKept state middle)
    (two : RecordsKept middle after) : RecordsKept state after :=
  ⟨two.size.trans one.size, one.kept.trans two.kept, two.balancesMatch ∘ one.balancesMatch⟩

/-- A step that keeps the registry, the balances and the queue. -/
theorem of_validators (validators : after.validators = state.validators := by rfl)
    (balances : after.balances = state.balances := by rfl)
    (queue : after.pendingDeposits = state.pendingDeposits := by rfl) : RecordsKept state after :=
  ⟨by rw [validators], .of_validators validators queue, fun matched => by
    unfold BalancesMatch at matched ⊢
    rw [validators, balances]
    exact matched⟩

/-- The keys of the registry stay. -/
theorem validatorKeys_eq (kept : RecordsKept state after) :
    validatorKeys after = validatorKeys state :=
  kept.kept.records.validatorKeys_eq kept.size

end RecordsKept

/-- From PQ, a block keeps the registry and only appends to the queue. -/
theorem recordsKept_processBlock (pq : .pq ≤ fork) {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {state after : BeaconState preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    RecordsKept state after :=
  ⟨processBlock_validators_size pq computed, depositsKept_processBlock pq computed,
    (frame_processBlock computed).balancesMatch⟩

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
    intro i v found
    obtain ⟨w, read, same⟩ := (processRegistryUpdates_kept edge).1 i v found
    exact ⟨w, read, same.1, by rw [same.2.2.1]; exact .refl _⟩
  case effectiveBalances =>
    simp only [EpochStage.Edge] at edge
    refine processEffectiveBalanceUpdates_induction (RecordKept state)
      (fun _ _ _ before ok => before.trans ?_) (.refl state) edge
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨validator, found, _, _, _, _, set⟩ := ok
    exact .setValidatorAt found set rfl (.refl _)
  case pendingConsolidations =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · intro i v found
      obtain ⟨w, read, same⟩ := (processPendingConsolidations_kept edge).1.lookup found
      have credentials : w.withdrawalCredentials = v.withdrawalCredentials := by
        have equal := congrArg Validator.withdrawalCredentials same
        exact equal
      have key : w.pubkey = v.pubkey := by
        have equal := congrArg Validator.pubkey same
        exact equal
      exact ⟨w, read, key, by rw [credentials]; exact .refl _⟩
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

/-- Each stage of an epoch other than the pending deposits keeps the registry and the queue. -/
theorem recordsKept_epochStage {k : EpochStage} {state after : BeaconState preset fork}
    (other : k ≠ .pendingDeposits)
    (computed : EpochStage.action config checks k state = .ok after) : RecordsKept state after := by
  have edge := EpochStage.action_cases.mp computed
  have load := loadKept_epochStage other computed
  refine ⟨load.1, .of_load (recordKept_epochStage other edge) load, fun matched => ?_⟩
  by_cases justification : k = .justification
  · subst justification
    obtain ⟨validators, balances, -⟩ := edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
    unfold BalancesMatch at matched ⊢
    rw [validators, balances]
    exact matched
  · exact (edge.frame justification).balancesMatch matched

/-- The caching of a slot keeps the registry, the balances and the queue. -/
theorem recordsKept_processSlot {state after : BeaconState preset fork}
    (computed : processSlot state = .ok after) : RecordsKept state after := by
  obtain ⟨_, rfl⟩ := processSlot_ok computed
  exact .of_validators

/-! ## The pass over the pending deposits -/

/-- From PQ, a pending deposit keeps the registry, or adds one validator at its end.

It adds one exactly when it reaches no validator and its credentials are not BLS ones.

That validator holds the key that the deposit searched for, and its credentials. -/
theorem applyPendingDeposit_registry_pq (pq : .pq ≤ fork) {state after : BeaconState preset fork}
    {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    (after.validators = state.validators ∧
      (depositTargetPosition state deposit.pubkey deposit.withdrawalCredentials = none →
        deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0])) ∨
      (depositTargetPosition state deposit.pubkey deposit.withdrawalCredentials = none ∧
        ∃ v : Validator, after.validators.data = state.validators.data.push v ∧
          v.pubkey =
            validatorDepositRecordPubkey fork deposit.pubkey deposit.withdrawalCredentials ∧
          v.withdrawalCredentials = deposit.withdrawalCredentials) := by
  cases located : depositTargetPosition state deposit.pubkey deposit.withdrawalCredentials with
  | some position =>
    exact .inl ⟨(applyPendingDeposit_known located computed).2, nofun⟩
  | none =>
    by_cases bls : deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]
    · rw [applyPendingDeposit_of_blsCredentials (Nat.le_trans (by decide) pq) located bls]
        at computed
      cases computed
      exact .inl ⟨rfl, fun _ => bls⟩
    obtain ⟨added, addedOk, ⟨-, rfl⟩ | ⟨-, index, validator, withdrawable, position, read, -,
      written⟩⟩ := applyPendingDeposit_new_pq (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq) located bls computed
    · exact .inr ⟨rfl, _, addValidatorToRegistry_validators_eq_push addedOk, rfl, rfl⟩
    · exact .inr ⟨rfl, _, (exitAtOnce_spec addedOk position read written).1, rfl, rfl⟩

/-- A walk along the deposits that a pass reads.

`walk state pending postponed` reads a state, the deposits still to read and those postponed.

It must survive a postponed deposit and an applied one.

Then it holds at the end of the pass, and wherever the pass applies a deposit, before it. -/
theorem passPendingDeposits_walk {nextEpoch : Epoch}
    {walk : BeaconState preset fork → List PendingDeposit → List PendingDeposit → Prop}
    (move : ∀ {s e pending postponed}, walk s (e :: pending) postponed →
      depositTargetStatus s nextEpoch e.pubkey e.withdrawalCredentials = .ok (true, false) →
      walk s pending (postponed ++ [e]))
    (apply : ∀ {s t e pending postponed}, walk s (e :: pending) postponed →
      applyPendingDeposit config checks s e = .ok t → walk t pending postponed) :
    ∀ {read : List PendingDeposit} {statuses : List (Bool × Bool)}
      {state final : BeaconState preset fork} {rest postponed : List PendingDeposit},
      statuses.length = read.length →
      (∀ (i : Nat) (h : i < read.length) (hs : i < statuses.length), ∃ mid,
        (selectByStatus (· != (true, false)) (read.take i) (statuses.take i)).foldlM
            (applyPendingDeposit config checks) state = .ok mid ∧
          depositTargetStatus mid nextEpoch read[i].pubkey read[i].withdrawalCredentials =
            .ok statuses[i]) →
      (selectByStatus (· != (true, false)) read statuses).foldlM
        (applyPendingDeposit config checks) state = .ok final →
      walk state (read ++ rest) postponed →
      (∀ before e after u,
          selectByStatus (· != (true, false)) read statuses = before ++ e :: after →
          before.foldlM (applyPendingDeposit config checks) state = .ok u →
          ∃ pending postponed, walk u (e :: pending) postponed) ∧
        walk final rest (postponed ++ selectByStatus (· == (true, false)) read statuses)
  | [], statuses, state, final, rest, postponed, length, _, applies, holds => by
    cases statuses with
    | cons => simp at length
    | nil =>
      simp only [selectByStatus_nil, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at applies
      subst applies
      refine ⟨fun before e after _ split => absurd split.symm (by simp), ?_⟩
      simpa using holds
  | e :: read, [], _, _, _, _, length, _, _, _ => by simp at length
  | e :: read, status :: statuses, state, final, rest, postponed, length, statusAt, applies,
      holds => by
    obtain ⟨mid, midOk, first⟩ := statusAt 0 (by simp) (by simp)
    simp only [List.take_zero, selectByStatus_nil, List.foldlM_nil, pure, Except.pure,
      Except.ok.injEq] at midOk
    subst midOk
    simp only [List.getElem_cons_zero] at first
    have length' : statuses.length = read.length := by simpa using length
    by_cases moved : status = (true, false)
    · subst moved
      -- A postponed deposit: the walk moves it to the postponed ones, on the same state.
      have statusAt' : ∀ (i : Nat) (h : i < read.length) (hs : i < statuses.length), ∃ mid,
          (selectByStatus (· != (true, false)) (read.take i) (statuses.take i)).foldlM
              (applyPendingDeposit config checks) state = .ok mid ∧
            depositTargetStatus mid nextEpoch read[i].pubkey read[i].withdrawalCredentials =
              .ok statuses[i] := fun i h hs => by
        obtain ⟨mid, midOk, status⟩ := statusAt (i + 1) (by simpa using h) (by simpa using hs)
        refine ⟨mid, ?_, by simpa using status⟩
        simpa using midOk
      have applies' : (selectByStatus (· != (true, false)) read statuses).foldlM
          (applyPendingDeposit config checks) state = .ok final := by simpa using applies
      obtain ⟨inside, last⟩ := passPendingDeposits_walk move apply length' statusAt' applies'
        (move holds first)
      refine ⟨fun before e' after u split reached => inside before e' after u
        (by simpa using split) reached, ?_⟩
      simpa using last
    · -- An applied deposit: the walk continues on the state after it.
      have keep : (status != (true, false)) = true := by simpa [bne_iff_ne] using moved
      have skip : (status == (true, false)) = false := by simpa using moved
      simp only [selectByStatus_cons, keep, ↓reduceIte, List.foldlM_cons, bind_ok_iff] at applies
      obtain ⟨next, step, applies'⟩ := applies
      have statusAt' : ∀ (i : Nat) (h : i < read.length) (hs : i < statuses.length), ∃ mid,
          (selectByStatus (· != (true, false)) (read.take i) (statuses.take i)).foldlM
              (applyPendingDeposit config checks) next = .ok mid ∧
            depositTargetStatus mid nextEpoch read[i].pubkey read[i].withdrawalCredentials =
              .ok statuses[i] := fun i h hs => by
        obtain ⟨mid, midOk, status⟩ := statusAt (i + 1) (by simpa using h) (by simpa using hs)
        refine ⟨mid, ?_, by simpa using status⟩
        simp only [List.take_succ_cons, selectByStatus_cons, keep, ↓reduceIte, List.foldlM_cons,
          bind_ok_iff] at midOk
        obtain ⟨next', step', rest'⟩ := midOk
        rw [step] at step'
        cases step'
        exact rest'
      obtain ⟨inside, last⟩ := passPendingDeposits_walk move apply length' statusAt' applies'
        (apply holds step)
      refine ⟨fun before e' after u split reached => ?_, by simpa [skip] using last⟩
      simp only [selectByStatus_cons, keep, ↓reduceIte] at split
      cases before with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at split
        obtain ⟨rfl, -⟩ := split
        simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at reached
        subst reached
        exact ⟨read ++ rest, postponed, holds⟩
      | cons head before =>
        simp only [List.cons_append, List.cons.injEq] at split
        obtain ⟨rfl, split⟩ := split
        simp only [List.foldlM_cons, bind_ok_iff] at reached
        obtain ⟨next', step', reached⟩ := reached
        rw [step] at step'
        cases step'
        exact inside before e' after u split reached

/-- A walk along a pass holds at its end, and wherever the pass applies a deposit, before it. -/
theorem PassPendingDepositsFacts.walk {stop : PendingDeposit → Bool} {nextEpoch : Epoch}
    {available processed : Gwei} {count : Nat} {postponed : Array PendingDeposit}
    {deposits : List PendingDeposit} {pass : PendingDepositsPass preset fork}
    {read applied moved : List PendingDeposit} {statuses : List (Bool × Bool)}
    {state : BeaconState preset fork}
    (facts : PassPendingDepositsFacts config checks stop nextEpoch available state processed
      count postponed deposits pass read applied moved statuses)
    {walk : BeaconState preset fork → List PendingDeposit → List PendingDeposit → Prop}
    (move : ∀ {s e pending postponed}, walk s (e :: pending) postponed →
      depositTargetStatus s nextEpoch e.pubkey e.withdrawalCredentials = .ok (true, false) →
      walk s pending (postponed ++ [e]))
    (apply : ∀ {s t e pending postponed}, walk s (e :: pending) postponed →
      applyPendingDeposit config checks s e = .ok t → walk t pending postponed)
    (holds : walk state deposits postponed.toList) :
    (∀ before e after u, applied = before ++ e :: after →
        before.foldlM (applyPendingDeposit config checks) state = .ok u →
        ∃ pending postponed, walk u (e :: pending) postponed) ∧
      walk pass.state pass.rest pass.postponed.toList := by
  have applies := facts.applies
  rw [facts.appliedFilter] at applies
  obtain ⟨inside, last⟩ := passPendingDeposits_walk move apply facts.statusesLength
    facts.statusesAt applies (facts.split ▸ holds)
  refine ⟨fun before e after u split reached => inside before e after u
    (facts.appliedFilter ▸ split) reached, ?_⟩
  rw [facts.pushed, facts.movedFilter]
  exact last

/-- A walk along the pass of an epoch holds at its end.

The registry and the balances after the epoch's pending deposits are those of that end.

Its queue is the deposits not read, then those postponed. -/
theorem processPendingDeposits_walk {electra : .pectra ≤ fork}
    {state after : BeaconState preset fork}
    (computed : processPendingDeposits config checks state electra = .ok after)
    {walk : BeaconState preset fork → List PendingDeposit → List PendingDeposit → Prop}
    (move : ∀ {s e pending postponed} {nextEpoch : Epoch}, walk s (e :: pending) postponed →
      depositTargetStatus s nextEpoch e.pubkey e.withdrawalCredentials = .ok (true, false) →
      walk s pending (postponed ++ [e]))
    (apply : ∀ {s t e pending postponed}, walk s (e :: pending) postponed →
      applyPendingDeposit config checks s e = .ok t → walk t pending postponed)
    (holds : walk state (state.pendingDeposits electra).data.toList []) :
    ∃ last pending postponed, walk last pending postponed ∧
      after.validators = last.validators ∧ after.balances = last.balances ∧
      (after.pendingDeposits electra).data.toList = pending ++ postponed := by
  obtain ⟨_, _, _, _, pass, _, _, _, _, passed, validators, balances, queue, _⟩ :=
    processPendingDeposits_pass computed
  obtain ⟨_, _, _, _, facts⟩ := passPendingDeposits_applied passed
  obtain ⟨-, last⟩ := facts.walk move apply holds
  exact ⟨_, _, _, last, validators, balances, by rw [queue]; simp⟩

end EthLib.Consensus
