module

public import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle

/-!
# Proofs: the valid changes of BLS credentials of a Gloas or Heze block succeed

The conditions on a change are facts that a reader checks on the change and on one state.

A change writes only its own validator, so the changes of distinct validators succeed in order.

No other step of a block writes the credentials of a validator that has BLS credentials.

So a change that is valid before a block is still valid where the changes of the block start.

[EIP-4895] adds the withdrawals that these credentials receive.

[EIP-4895]: https://eips.ethereum.org/EIPS/eip-4895
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- A signed change by the key that the BLS credentials of a validator commit to. -/
structure ValidCredentialChange (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (signed : SignedBLSToExecutionChange) : Prop where
  /-- The validator has BLS credentials, with the hash of the key of the change. -/
  validator : ∃ validator, getValidator state signed.message.validatorIndex = .ok validator ∧
    validator.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0] ∧
    ∀ i : Fin 31, validator.withdrawalCredentials[i.val + 1] =
      (Cryptography.Hash.Sha256.hash32
        ⟨signed.message.fromBlsPubkey.bytes.toArray⟩)[i.val + 1]
  /-- That key signed the change, under the genesis fork version. -/
  signed : ∃ domain root, computeDomain config DOMAIN_BLS_TO_EXECUTION_CHANGE
      (genesisValidatorsRoot := state.genesisValidatorsRoot) = .ok domain ∧
    computeSigningRoot signed.message domain = .ok root ∧
    checks.verify signed.message.fromBlsPubkey (bytesOfVector root) signed.signature = true

/-- **A valid change of BLS credentials succeeds**, and leaves every other validator. -/
theorem processBlsToExecutionChange_exists_ok_of_valid {signed : SignedBLSToExecutionChange}
    (valid : ValidCredentialChange config checks state signed) :
    ∃ after, processBlsToExecutionChange config checks state signed = .ok after ∧
      after.genesisValidatorsRoot = state.genesisValidatorsRoot ∧
      ∀ other, other ≠ signed.message.validatorIndex.toNat →
        after.validators.data[other]? = state.validators.data[other]? := by
  obtain ⟨validator, found, blsPrefix, keyCommitted⟩ := valid.validator
  obtain ⟨domain, root, domainOk, rootOk, verified⟩ := valid.signed
  have inside := (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1
  let next := state.putValidator signed.message.validatorIndex.toNat inside
    { validator with
      withdrawalCredentials := eth1WithdrawalCredentials signed.message.toExecutionAddress }
  have written : state.setValidator signed.message.validatorIndex
      { validator with
        withdrawalCredentials := eth1WithdrawalCredentials signed.message.toExecutionAddress } =
      .ok next := by
    simp only [BeaconState.setValidator, inside, ↓reduceDIte, next]
  refine ⟨next, processBlsToExecutionChange_eq_result ⟨validator, domain, root, next, found,
    blsPrefix, keyCommitted, domainOk, rootOk, verified, written⟩, rfl, fun other apart => ?_⟩
  simp only [next, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
  exact Array.getElem?_set_ne inside (Ne.symm apart)

/-- **Valid changes of the credentials of distinct validators succeed in order.** -/
theorem foldlM_processBlsToExecutionChange_exists_ok_of_valid :
    ∀ {changes : List SignedBLSToExecutionChange} {state : BeaconState preset fork},
      -- Each change is valid, and no two name one validator.
      (∀ signed ∈ changes, ValidCredentialChange config checks state signed) →
      (changes.map (·.message.validatorIndex)).Nodup →
      ∃ after, changes.foldlM (processBlsToExecutionChange config checks) state = .ok after
  | [], state, _, _ => ⟨state, rfl⟩
  | signed :: rest, state, valid, apart => by
    obtain ⟨absent, distinct⟩ := List.nodup_cons.mp apart
    obtain ⟨middle, ok, root, others⟩ :=
      processBlsToExecutionChange_exists_ok_of_valid (valid signed List.mem_cons_self)
    obtain ⟨after, restOk⟩ := foldlM_processBlsToExecutionChange_exists_ok_of_valid
      (state := middle) (fun other listed => by
        have before := valid other (List.mem_cons_of_mem _ listed)
        have different : other.message.validatorIndex.toNat ≠
            signed.message.validatorIndex.toNat := fun same =>
          absent (List.mem_map.mpr ⟨other, listed, UInt64.toNat_inj.mp same⟩)
        obtain ⟨validator, found, credentials⟩ := before.validator
        refine ⟨⟨validator, ?_, credentials⟩, by rw [root]; exact before.signed⟩
        rw [getValidator_eq_ok_iff] at found ⊢
        rw [others _ different]
        exact found) distinct
    exact ⟨after, by rw [List.foldlM_cons, ok]; exact restOk⟩

/-! ## The steps of a block before its changes -/

/-- A step that keeps the credentials of each validator that has BLS credentials. -/
private def BlsKept (state after : BeaconState preset fork) : Prop :=
  ∀ (index : Nat) (old : Validator), state.validators.data[index]? = some old →
    old.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0] →
    ∃ later, after.validators.data[index]? = some later ∧
      later.withdrawalCredentials = old.withdrawalCredentials

private theorem BlsKept.of_validators (same : after.validators = state.validators) :
    BlsKept state after := fun _ old found _ => ⟨old, by rw [same]; exact found, rfl⟩

private theorem BlsKept.refl (state : BeaconState preset fork) : BlsKept state state :=
  .of_validators rfl

private theorem BlsKept.trans {first second third : BeaconState preset fork}
    (one : BlsKept first second) (two : BlsKept second third) : BlsKept first third :=
  fun index old found bls => by
    obtain ⟨middle, read, same⟩ := one index old found bls
    obtain ⟨later, last, again⟩ := two index middle read (by rw [same]; exact bls)
    exact ⟨later, last, again.trans same⟩

private theorem BlsKept.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (each : ∀ s x t, step s x = .ok t → BlsKept s t) {items : List α}
    (ok : items.foldlM step state = .ok after) : BlsKept state after :=
  foldlM_ok_rel BlsKept .refl .trans each ok

/-- Writing a validator keeps the BLS credentials, when the write keeps those that it replaces. -/
private theorem BlsKept.setValidator {index : ValidatorIndex} {old validator : Validator}
    (found : getValidator state index = .ok old)
    (set : state.setValidator index validator = .ok after)
    (same : old.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0] →
      validator.withdrawalCredentials = old.withdrawalCredentials) : BlsKept state after := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  intro other current read bls
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set]
  split
  · rename_i equal
    subst equal
    obtain rfl := Option.some.inj ((getValidator_eq_ok_iff.mp found).symm.trans read)
    exact ⟨validator, by simp, same bls⟩
  · exact ⟨current, read, rfl⟩

private theorem blsKept_initiateValidatorExit {index : ValidatorIndex}
    (ok : initiateValidatorExit config state index = .ok after) : BlsKept state after := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨-, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok ok
  · exact .refl _
  · have same := (exitEpochAndUpdateChurnAtFork_validators queue).1
    exact (BlsKept.of_validators same).trans
      (.setValidator ((getValidator_of_validators_eq same index).trans found) set fun _ => rfl)

private theorem blsKept_slashValidator {index : ValidatorIndex}
    (ok : slashValidator config state index = .ok after) : BlsKept state after := by
  obtain ⟨run, done⟩ := slashValidator_ok ok
  have lowered : run.lowered.validators = run.marked.validators := by
    have same := decreaseBalance_validators run.loweredOk
    exact same
  exact (blsKept_initiateValidatorExit run.exitedOk).trans <|
    (BlsKept.setValidator run.validatorOk run.markedOk fun _ => rfl).trans
      (.of_validators (by
        rw [done, run.validators_result, increaseBalance_validators run.whistleblowerPaidOk,
          increaseBalance_validators run.raisedOk, lowered]))

private theorem blsKept_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (ok : processWithdrawalRequest config state electra request = .ok after) :
    BlsKept state after := by
  rcases withdrawalRequest_cases ok with rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact .refl _
  · exact blsKept_initiateValidatorExit exited
  · exact .of_validators (requestPartialWithdrawal_kept withdrawn).1

/-- A consolidation request switches only a validator with an execution address. -/
private theorem blsKept_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (ok : processConsolidationRequest config state electra request = .ok after) :
    BlsKept state after := by
  rcases consolidationRequest_cases ok with rfl | ⟨index, validator, accepted, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact .refl _
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    have same : run.validator = validator := Option.some.inj
      ((getValidator_eq_ok_iff.mp run.validatorOk).symm.trans accepted.found)
    refine (BlsKept.setValidator run.validatorOk run.switchedOk fun bls => ?_).trans
      (.of_validators (queueExcessActiveBalance_validators run.queuedOk))
    have address := accepted.valid
    simp only [isValidSwitchToCompoundingRequest, Bool.and_eq_true] at address
    have eth1 := address.1.1.2
    rw [← same] at eth1
    simp only [hasEth1WithdrawalCredential, bls] at eth1
    exact absurd eth1 (by decide)
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    have written : BlsKept run.churn.result.1 run.written :=
      .setValidator (getValidator_eq_ok_iff.mpr accepted.sourceAt) run.writtenOk fun _ => rfl
    exact fun other old found bls => written other old found bls

/-- **A change that is valid before a block is valid where the changes of the block start.**

No earlier step can break it, so it needs no condition on the rest of the block. -/
theorem ValidCredentialChange.exited {signed : SignedBLSToExecutionChange}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {input proposed first attested exited : BeaconState preset fork} {parentSlot : Slot}
    (valid : ValidCredentialChange config checks state signed)
    -- The steps before the changes succeed.
    (started : OperationsInput config checks engine state block input)
    -- The proposer slashings of the block pass on the input state.
    (proposedOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposed)
    -- Then the attester slashings of the block pass.
    (slashedOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposed = .ok first)
    -- Then the attestations of the block pass.
    (attestedOk : block.body.attestations.data.toList.foldlM
      (processAttestation config checks · parentSlot ·) first = .ok attested)
    -- Then the voluntary exits of the block pass.
    (exitedOk : block.body.exits.toList.foldlM (processVoluntaryExit config checks) attested =
      .ok exited) : ValidCredentialChange config checks exited signed := by
  have root := ((frame_operationsInput started).toFrame.trans <|
    (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok)
      proposedOk).toFrame.trans <|
    (BlockFrame.foldlM (fun _ _ _ ok => frame_processAttesterSlashing ok)
      slashedOk).toFrame.trans <|
    (Frame.foldlM (fun _ _ _ ok => frame_processAttestation ok) attestedOk).trans
      (BlockFrame.foldlM (fun _ _ _ ok => frame_processVoluntaryExit ok)
        exitedOk).toFrame).genesisValidatorsRoot
  have kept : BlsKept state exited :=
    (started.step_of BlsKept .refl .trans
      (fun _ ok => processParentExecutionPayload_step_of BlsKept .refl .trans
        (fun _ same => .of_validators same) blsKept_processWithdrawalRequest
        blsKept_processConsolidationRequest ok)
      (fun ok => by
        obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
        exact .of_validators rfl)
      (fun _ ok => .of_validators (processBlockExecution_validators ok))
      (fun ok => by
        obtain ⟨_, rfl⟩ := processRandao_eq ok
        exact .of_validators rfl)
      (fun _ ok => by
        obtain ⟨-, -, rest⟩ := processEth1Data_eq ok
        exact .of_validators (by rw [← rest]))).trans <|
    (BlsKept.foldlM (fun _ _ _ ok =>
      blsKept_slashValidator (slashValidator_of_processProposerSlashing ok)) proposedOk).trans <|
    (BlsKept.foldlM (fun _ _ _ ok => foldlM_slashIfSlashable_rel BlsKept .refl .trans
      (fun _ _ ok => blsKept_slashValidator ok)
      (foldlM_slashIfSlashable_of_processAttesterSlashing ok)) slashedOk).trans <|
    (BlsKept.foldlM (fun _ _ _ ok => .of_validators (processAttestation_registry ok).1)
      attestedOk).trans
      (BlsKept.foldlM (fun _ _ _ ok =>
        blsKept_initiateValidatorExit (processVoluntaryExit_initiates ok)) exitedOk)
  obtain ⟨validator, found, bls, committed⟩ := valid.validator
  obtain ⟨later, read, same⟩ := kept _ validator (getValidator_eq_ok_iff.mp found) bls
  exact ⟨⟨later, getValidator_eq_ok_iff.mpr read, by rw [same]; exact bls,
    by rw [same]; exact committed⟩, by rw [root]; exact valid.signed⟩

end EthLib.Consensus
