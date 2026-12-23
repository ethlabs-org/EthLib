module

public import EthLib.Consensus.Proofs.Transition.EligibilityAppended
public import EthLib.Consensus.Proofs.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Transition.ValidatorKeys
public import EthLib.Consensus.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
import EthLib.Consensus.Proofs.Transition.BuilderDebtSlots
import EthLib.Consensus.Proofs.Transition.BuilderDebtBid
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.IzarCapAtUpgrade
import EthLib.Consensus.Proofs.Transition.IzarConsolidations
import EthLib.Consensus.Proofs.Transition.LegacyValidatorExits
import EthLib.Consensus.Proofs.Transition.ParentPayload
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.Withdrawals

/-!
# Proofs: from Izar, every validator and every builder holds its keys in request form

From Izar the record of a validator stores the request form of its XMSS key (`Validator.KeysAt`).

Its withdrawal credentials are zero.

The record of a builder stores that form too (`Builder.KeysAt`).

The upgrade to Izar writes both for each validator, and the key for each builder.

Each later slot and block keeps it.

A slot appends a validator only for a pending deposit.

That deposit names the key through `compute_deposit_pubkey`.

A block appends no validator.

It appends a builder only for a builder deposit request, which names the key in the same way.

Every other write keeps the key fields and the credentials of the record it changes.

Two steps write credentials: a change of BLS credentials and a switch to compounding.

From Izar a block holds no change, and no request is a valid switch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## The invariant -/

/-- Each validator of the registry holds its keys as its fork requires. -/
def ValidatorsKeysAt (state : BeaconState preset fork) : Prop :=
  ∀ validator ∈ state.validators.data, validator.KeysAt fork

/-- From Gloas, each builder of the registry holds its keys as its fork requires. -/
def BuildersKeysAt (state : BeaconState preset fork) : Prop :=
  ∀ gloas : .glamsterdam ≤ fork, ∀ builder ∈ (state.builders gloas).data, builder.KeysAt fork

/-- Each validator and each builder holds its keys as its fork requires.

From Izar that is the request form of its XMSS key, and zero credentials for a validator. -/
def RegistryKeysAt (state : BeaconState preset fork) : Prop :=
  ValidatorsKeysAt state ∧ BuildersKeysAt state

/-- A state at PQ or later holds the keys of its registries as they are from Izar. -/
def ForkedKeysAt (forked : ForkedBeaconState preset) : Prop :=
  .izar ≤ forked.fork → RegistryKeysAt forked.state

/-- A builder with the keys of another builder that holds its keys holds its keys. -/
private theorem Builder.KeysAt.of_keyFields {old builder : Builder}
    (pubkey : builder.pubkey = old.pubkey) (xmss : builder.xmssPubkey = old.xmssPubkey)
    (held : old.KeysAt fork) : builder.KeysAt fork := by
  unfold Builder.KeysAt at held ⊢
  rw [pubkey, xmss]
  exact held

/-! ## The validators -/

namespace ValidatorsKeysAt

variable {state after : BeaconState preset fork}

/-- A state with the same validators holds the keys of its validators. -/
private theorem of_validators (held : ValidatorsKeysAt state)
    (same : after.validators = state.validators) :
    ValidatorsKeysAt after := by
  intro validator member
  rw [same] at member
  exact held validator member

/-- Replacing a validator by one that holds its keys keeps the keys. -/
private theorem putValidator {index : Nat} {inside : index < state.validators.data.size}
    {validator : Validator} (held : ValidatorsKeysAt state) (new : validator.KeysAt fork) :
    ValidatorsKeysAt (state.putValidator index inside validator) := by
  intro other member
  have member : other ∈ state.validators.data.set index validator inside := member
  rcases Array.mem_or_eq_of_mem_set member with old | rfl
  · exact held other old
  · exact new

/-- Appending a validator that holds its keys keeps the keys. -/
private theorem push {validator : Validator} (held : ValidatorsKeysAt state)
    (added : after.validators.data = state.validators.data.push validator)
    (new : validator.KeysAt fork) : ValidatorsKeysAt after := by
  intro other member
  rw [added, Array.mem_push] at member
  rcases member with old | rfl
  · exact held other old
  · exact new

end ValidatorsKeysAt

/-- A step that keeps each validator holding its keys. -/
private def ValidatorKeysKept (state after : BeaconState preset fork) : Prop :=
  ValidatorsKeysAt state → ValidatorsKeysAt after

namespace ValidatorKeysKept

variable {state after : BeaconState preset fork}

private theorem refl (state : BeaconState preset fork) : ValidatorKeysKept state state :=
  fun held => held

private theorem trans {middle : BeaconState preset fork} (one : ValidatorKeysKept state middle)
    (two : ValidatorKeysKept middle after) : ValidatorKeysKept state after :=
  fun held => two (one held)

/-- A write of other fields keeps the keys of the validators. -/
private theorem of_validators (same : after.validators = state.validators) :
    ValidatorKeysKept state after :=
  fun held => held.of_validators same

/-- Rewriting a validator keeps the keys when the new record holds its keys if the old one does. -/
private theorem setValidatorAt {position : Nat} {old new : Validator}
    (found : getValidatorAt state position = .ok old)
    (set : state.setValidatorAt position new = .ok after)
    (keeps : old.KeysAt fork → new.KeysAt fork) : ValidatorKeysKept state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  exact fun held => held.putValidator (keeps (held _ (mem_of_getValidatorAt found)))

/-- The same for a write at a 64-bit index. -/
private theorem setValidator {index : ValidatorIndex} {old new : Validator}
    (found : getValidator state index = .ok old) (set : state.setValidator index new = .ok after)
    (keeps : old.KeysAt fork → new.KeysAt fork) : ValidatorKeysKept state after :=
  setValidatorAt (by rwa [← getValidator_eq_getValidatorAt])
    (by rwa [← setValidator_eq_setValidatorAt]) keeps

end ValidatorKeysKept

/-! ## The mutators -/

private theorem validatorKeysKept_initiateValidatorExit {state after : BeaconState preset fork}
    {index : ValidatorIndex} (computed : initiateValidatorExit config state index = .ok after) :
    ValidatorKeysKept state after := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨-, queued, _, _, queue, -, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact .refl _
  · have same := (exitQueue_validators queue).1
    exact (ValidatorKeysKept.of_validators same).trans <|
      .setValidator ((getValidator_of_validators_eq same index).trans found) set id

private theorem validatorKeysKept_slashValidator {state after : BeaconState preset fork}
    {slashedIndex : ValidatorIndex} {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    ValidatorKeysKept state after := by
  obtain ⟨run, rfl⟩ := slashValidator_ok computed
  have marked : ValidatorKeysKept run.exited run.marked :=
    .setValidator run.validatorOk run.markedOk id
  have balances : run.result.validators = run.marked.validators := by
    rw [run.validators_result, increaseBalance_validators run.lastOk,
      increaseBalance_validators run.raisedOk, decreaseBalance_validators run.loweredOk]
  exact (validatorKeysKept_initiateValidatorExit run.exitedOk).trans
    (marked.trans (.of_validators balances))

/-! ## The epoch -/

/-- From Izar, a pending deposit to a new key gives a validator in request form.

Its XMSS key is `compute_validator_deposit_pubkey` of the deposit.

Its 48-byte key is the request form of that XMSS key, and its credentials are zero. -/
private theorem keysAt_getValidatorFromDeposit (pq : .izar ≤ fork) (deposit : PendingDeposit)
    (credentials : Bytes32) (amount : Gwei) :
    (getValidatorFromDeposit preset fork
      (validatorDepositRecordPubkey fork deposit.pubkey deposit.withdrawalCredentials) credentials
      amount (depositRecordKeys fork deposit).1
      (depositRecordKeys fork deposit).2).KeysAt fork := by
  simp only [Validator.KeysAt, pq, ↓reduceIte]
  refine ⟨?_, by simp only [getValidatorFromDeposit, pq, ↓reduceIte]⟩
  show validatorDepositRecordPubkey fork deposit.pubkey deposit.withdrawalCredentials =
    requestPubkey (depositRecordKeys fork deposit).1
  simp only [validatorDepositRecordPubkey, depositRecordKeys, pq, ↓reduceIte]

/-- From Izar, a pending deposit keeps each validator in request form. -/
private theorem validatorKeysKept_applyPendingDeposit (pq : .izar ≤ fork)
    {state after : BeaconState preset fork} {deposit : PendingDeposit}
    (run : applyPendingDeposit config checks state deposit = .ok after) :
    ValidatorKeysKept state after := by
  rcases applyPendingDeposit_cases run with rfl | ⟨_, raised⟩ |
    ⟨-, added, add, same | ⟨index, validator, withdrawable, -, position, read, -, written⟩⟩
  · exact .refl _
  · exact .of_validators (increaseBalance_validators raised)
  · -- The new validator holds the keys that the deposit names.
    subst same
    exact fun held => held.push (addValidatorToRegistry_validators_eq_push add)
      (keysAt_getValidatorFromDeposit (preset := preset) pq deposit
        deposit.withdrawalCredentials deposit.amount)
  · -- A legacy deposit also exits its validator at once, which keeps the keys.
    exact fun held => held.push (exitAtOnce_spec add position read written).1
      (keysAt_getValidatorFromDeposit (preset := preset) pq deposit
        deposit.withdrawalCredentials deposit.amount)

/-- From Izar, the registry updates keep each validator in request form.

They write only the epochs of a validator. -/
private theorem validatorKeysKept_processRegistryUpdates (electra : .pectra ≤ fork)
    {state after : BeaconState preset fork}
    (computed : processRegistryUpdates config state = .ok after) :
    ValidatorKeysKept state after := by
  simp only [processRegistryUpdates, electra, ↓reduceIte, bind_ok_iff] at computed
  obtain ⟨_, _, folded⟩ := computed
  refine foldlM_ok_rel ValidatorKeysKept .refl (fun one two => one.trans two)
    (fun _ _ _ step => ?_) folded
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨validator, found, step⟩ := step
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, set⟩ := step
    exact .setValidatorAt found set id
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, exited⟩ := step
    exact validatorKeysKept_initiateValidatorExit exited
  split at step
  · rw [liftAccessor_ok] at step
    exact .setValidatorAt found step id
  · cases step
    exact .refl _

/-- The pending consolidations keep each field of a validator but its effective balance. -/
private theorem validatorKeysKept_processPendingConsolidations {electra : .pectra ≤ fork}
    {state after : BeaconState preset fork}
    (computed : processPendingConsolidations state electra = .ok after) :
    ValidatorKeysKept state after := by
  have kept := (processPendingConsolidations_kept computed).1
  intro held validator member
  obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
  have before : i < state.validators.data.size := kept.size_eq ▸ inside
  obtain ⟨later, read, same⟩ := kept.lookup (Array.getElem?_eq_getElem before)
  rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at read
  subst read
  have old : state.validators.data[i].KeysAt fork := held _ (Array.getElem_mem before)
  change (withoutEffective state.validators.data[i]).KeysAt fork at old
  rw [← same] at old
  exact old

/-- From Izar, each stage of an epoch keeps each validator in request form. -/
private theorem validatorKeysKept_stage (pq : .izar ≤ fork) {k : EpochStage}
    {state after : BeaconState preset fork}
    (action : EpochStage.action config checks k state = .ok after) :
    ValidatorKeysKept state after := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have edge := EpochStage.action_cases.mp action
  by_cases other : k ≠ .registry ∧ k ≠ .pendingDeposits ∧ k ≠ .effectiveBalances ∧
      (.pq ≤ fork → k ≠ .pendingConsolidations)
  · exact .of_validators (edge.validators_eq other)
  cases k <;> simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
  case registry => exact validatorKeysKept_processRegistryUpdates electra edge
  case pendingDeposits =>
    rw [processPendingDepositsAtFork] at edge
    exact processPendingDeposits_of ValidatorKeysKept .refl (fun one two => one.trans two)
      (fun ok => validatorKeysKept_applyPendingDeposit pq ok)
      (fun _ _ _ => .of_validators rfl) edge
  case effectiveBalances =>
    exact fun held => processEffectiveBalanceUpdates_keeps pq (·.KeysAt fork)
      (fun _ _ _ keys => keys) held edge
  case pendingConsolidations => exact validatorKeysKept_processPendingConsolidations edge
  all_goals exact absurd ⟨nofun, nofun, nofun, fun _ => nofun⟩ other

/-- From Izar, an epoch keeps each validator in request form. -/
private theorem validatorKeysKept_processEpoch (pq : .izar ≤ fork)
    {state after : BeaconState preset fork}
    (computed : processEpoch config checks state = .ok after) : ValidatorKeysKept state after :=
  (processEpoch_trace computed).transport ValidatorKeysKept .refl (fun one two => one.trans two)
    fun _ _ _ _ action => validatorKeysKept_stage pq action

/-- From Izar, a slot keeps each validator in request form. -/
private theorem validatorKeysKept_advanceSlot (pq : .izar ≤ fork)
    {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after) : ValidatorKeysKept state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cached⟩ := processSlot_ok run.cachedOk
  have first : ValidatorKeysKept state run.cached := .of_validators (by rw [cached])
  refine first.trans ?_
  change ValidatorKeysKept run.cached run.epoched
  rcases epochIfLast_cases run.epochedOk with ⟨_, crossed⟩ | ⟨_, same⟩
  · exact validatorKeysKept_processEpoch pq crossed
  · rw [same]
    exact .refl _

/-! ## The block -/

/-- A withdrawal request writes at most the exit of a validator. -/
private theorem validatorKeysKept_processWithdrawalRequest {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    ValidatorKeysKept state after := by
  rcases withdrawalRequest_cases computed with
    rfl | ⟨_, _, _, exited⟩ | ⟨_, _, _, _, withdrawn⟩
  · exact .refl _
  · exact validatorKeysKept_initiateValidatorExit exited
  · exact .of_validators (requestPartialWithdrawal_kept withdrawn).1

/-- From Izar, a consolidation request writes at most the exit of its source.

No request is then a valid switch to compounding, which would write credentials. -/
private theorem validatorKeysKept_processConsolidationRequest (pq : .izar ≤ fork)
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    ValidatorKeysKept state after := by
  rcases consolidationRequest_cases computed with rfl | ⟨_, _, accepted, -⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact .refl _
  · have valid := accepted.valid
    simp [isValidSwitchToCompoundingRequest, pq] at valid
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    have written : ValidatorKeysKept state run.written :=
      (ValidatorKeysKept.of_validators (after := run.churn.result.1) rfl).trans <|
        .setValidator (getValidator_eq_ok_iff.mpr accepted.sourceAt) run.writtenOk id
    exact written.trans (.of_validators rfl)

/-- From Izar, the payload of the parent keeps each validator in request form. -/
private theorem validatorKeysKept_processParentExecutionPayload (pq : .izar ≤ fork)
    {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    ValidatorKeysKept state after :=
  processParentExecutionPayload_step_of ValidatorKeysKept .refl (fun one two => one.trans two)
    (fun _ same => .of_validators same)
    (fun ok => validatorKeysKept_processWithdrawalRequest ok)
    (fun ok => validatorKeysKept_processConsolidationRequest pq ok)
    (fun ok => by
      rcases processVoluntaryExitRequest_cases ok with rfl | ⟨_, exited⟩
      · exact .refl _
      · exact validatorKeysKept_initiateValidatorExit exited)
    (fun {state _ _ _} ok => by
      rcases processSetSweepThresholdRequest_frame ok with rfl | ⟨position, -, rfl⟩
      · exact .refl _
      · intro held
        have old : state.validators.data[position].KeysAt fork :=
          held _ (Array.getElem_mem position.isLt)
        exact held.putValidator (by
          simp only [Validator.KeysAt, pq, ↓reduceIte] at old ⊢
          exact old))
    computed

/-- An attestation writes no validator. -/
private theorem validatorKeysKept_processAttestation (altair : .altair ≤ fork)
    {state after : BeaconState preset fork} {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    ValidatorKeysKept state after := by
  rw [processAttestation_of_altair altair] at computed
  obtain ⟨_, _, _, raised, raisedOk, written⟩ := processAttestationAltair_writes computed
  have flagged : ∀ (current : Bool) (participation : EpochParticipation preset fork),
      (setEpochParticipation state current participation).validators = state.validators := by
    intro current participation
    unfold setEpochParticipation
    split <;> rfl
  have last : after.validators = raised.validators := by rw [written]
  exact .of_validators (last.trans ((increaseBalance_validators raisedOk).trans (flagged _ _)))

/-- From Izar, the operations of a block keep each validator in request form.

They are slashings and attestations: the body holds no change of BLS credentials. -/
private theorem validatorKeysKept_processOperations (pq : .izar ≤ fork)
    {state after : BeaconState preset fork} {body : BeaconBlockBody preset fork}
    {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    ValidatorKeysKept state after := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  rw [processOperations, dite_eq_left gloas] at computed
  obtain ⟨run, rfl⟩ := processOperationsGloas_steps computed
  have late : ¬ fork < .izar := Nat.not_lt.mpr pq
  have exits := run.exitedOk
  have changes := run.changedOk
  simp only [BeaconBlockBody.exits, BeaconBlockBody.credentialChanges, late, and_false,
    ↓reduceDIte, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at exits changes
  rw [run.result_eq_changed, ← changes, ← exits]
  have proposed := foldlM_ok_rel ValidatorKeysKept .refl (fun one two => one.trans two)
    (fun _ _ _ ok => validatorKeysKept_slashValidator
      (slashValidator_of_processProposerSlashing ok)) run.proposerSlashedOk
  have slashed := foldlM_ok_rel ValidatorKeysKept .refl (fun one two => one.trans two)
    (fun _ _ _ ok => foldlM_slashIfSlashable_rel ValidatorKeysKept .refl
      (fun one two => one.trans two) (fun _ _ ok => validatorKeysKept_slashValidator ok)
      (foldlM_slashIfSlashable_of_processAttesterSlashing ok)) run.attesterSlashedOk
  have attested := foldlM_ok_rel ValidatorKeysKept .refl (fun one two => one.trans two)
    (fun _ _ _ ok => validatorKeysKept_processAttestation altair ok) run.attestedOk
  exact proposed.trans (slashed.trans attested)

/-- From Izar, a block keeps each validator in request form, and appends none. -/
private theorem validatorKeysKept_processBlock (pq : .izar ≤ fork)
    {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {state after : BeaconState preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ValidatorKeysKept state after := by
  obtain ⟨_, _, -, -, -, first, middle, last⟩ :=
    processBlock_parts_of ValidatorKeysKept ValidatorKeysKept ValidatorKeysKept
      (fun started => BlockInputLaws.walk
        { refl := .refl
          trans := fun one two => one.trans two
          parentPayload := validatorKeysKept_processParentExecutionPayload pq
          header := fun ok => by
            obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
            exact .of_validators rfl
          execution := fun ok => .of_validators (processBlockExecution_validators ok)
          randao := fun ok => by
            obtain ⟨_, rfl⟩ := processRandao_eq ok
            exact .of_validators rfl
          eth1 := fun {_ _ before _} _ => absurd (Nat.lt_trans before (by decide))
            (Nat.not_lt.mpr pq) } started)
      (fun ok => validatorKeysKept_processOperations pq ok) .refl
      (fun {_ _ during _} _ => absurd during.2 (Nat.not_lt.mpr pq)) computed
  exact first.trans (middle.trans last)

/-! ## The builders -/

namespace BuildersKeysAt

variable {state after : BeaconState preset fork}

/-- A state with the same builders holds the keys of its builders. -/
private theorem of_builders (held : BuildersKeysAt state) (same : after.builders = state.builders) :
    BuildersKeysAt after := by
  intro gloas builder member
  rw [same] at member
  exact held gloas builder member

/-- Replacing a builder by one that holds its keys keeps the keys. -/
private theorem putBuilder {gloas : .glamsterdam ≤ fork} {index : Nat}
    {inside : index < (state.builders gloas).data.size} {builder : Builder}
    (held : BuildersKeysAt state) (new : builder.KeysAt fork) :
    BuildersKeysAt (state.putBuilder gloas index inside builder) := by
  intro gloas' other member
  have member : other ∈ (state.builders gloas).data.set index builder inside := member
  rcases Array.mem_or_eq_of_mem_set member with old | rfl
  · exact held gloas other old
  · exact new

/-- Replacing a builder by one with the same keys keeps the keys. -/
private theorem update {gloas : .glamsterdam ≤ fork} {index : Nat}
    {inside : index < (state.builders gloas).data.size} {builder : Builder}
    (held : BuildersKeysAt state)
    (pubkey : builder.pubkey = ((state.builders gloas).data[index]'inside).pubkey)
    (xmss : builder.xmssPubkey = ((state.builders gloas).data[index]'inside).xmssPubkey) :
    BuildersKeysAt (state.putBuilder gloas index inside builder) :=
  held.putBuilder (Builder.KeysAt.of_keyFields pubkey xmss
    (held gloas _ (Array.getElem_mem inside)))

end BuildersKeysAt

/-- A step that keeps each builder in request form. -/
private def BuilderKeysKept (state after : BeaconState preset fork) : Prop :=
  BuildersKeysAt state → BuildersKeysAt after

namespace BuilderKeysKept

variable {state after : BeaconState preset fork}

private theorem refl (state : BeaconState preset fork) : BuilderKeysKept state state :=
  fun held => held

private theorem trans {middle : BeaconState preset fork} (one : BuilderKeysKept state middle)
    (two : BuilderKeysKept middle after) : BuilderKeysKept state after :=
  fun held => two (one held)

/-- A write of other fields keeps the keys of the builders. -/
private theorem of_builders (same : after.builders = state.builders) :
    BuilderKeysKept state after :=
  fun held => held.of_builders same

end BuilderKeysKept

/-- A builder withdrawal keeps each builder in request form. -/
private theorem builderKeysKept_applyWithdrawal {state after : BeaconState preset fork}
    {withdrawal : Withdrawal} (computed : applyWithdrawal state withdrawal = .ok after) :
    BuilderKeysKept state after := by
  obtain ⟨run, ⟨named, inside, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases computed
  · intro held
    have read := getBuilder_eq_ok_iff.mp (run.builderOk named)
    have old : run.builder.KeysAt fork := held named.1 _ (Array.mem_of_getElem? read)
    exact held.putBuilder old
  · exact .of_builders (builderFrame_decreaseBalance lowered).builders

/-- The expected withdrawals keep each builder in request form. -/
private theorem builderKeysKept_processWithdrawals {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) :
    BuilderKeysKept state after :=
  processWithdrawals_of BuilderKeysKept (.refl _) (fun _ applied =>
    applyExpectedWithdrawals_of_setters BuilderKeysKept .refl (fun one two => one.trans two)
      (fun ok => builderKeysKept_applyWithdrawal ok) (fun _ _ => .of_builders rfl)
      (fun _ _ => .of_builders rfl) (fun _ _ => .of_builders rfl) (fun _ _ => .of_builders rfl)
      (fun _ _ => .of_builders rfl) (fun _ _ => .of_builders rfl) applied) computed

/-- A builder added to the registry holds its keys when the key it is given is in request form. -/
private theorem builderKeysKept_addBuilderToRegistry {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {pubkey : BLSPubkey} {version : UInt8}
    {executionAddress : ExecutionAddress} {amount : Gwei} {slot : Slot}
    {xmssPubkey : XMSSPubkey} (pq : .izar ≤ fork) (request : pubkey = requestPubkey xmssPubkey)
    (computed : addBuilderToRegistry state gloas pubkey version executionAddress amount slot
      xmssPubkey = .ok after) :
    BuilderKeysKept state after := by
  intro held
  let builder : Builder := ⟨pubkey, version, executionAddress, amount,
    computeEpochAtSlot preset slot, FAR_FUTURE_EPOCH, xmssPubkey⟩
  have new : builder.KeysAt fork := by
    simp only [Builder.KeysAt, pq, ↓reduceIte]
    exact request
  simp only [addBuilderToRegistry, bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · cases computed
    exact held.putBuilder new
  · cases computed
    intro gloas' other member
    have member : other ∈ (state.builders gloas).data.push builder := member
    rcases Array.mem_push.mp member with old | rfl
    · exact held gloas other old
    · exact new

/-- An exit of a builder keeps each builder holding its keys. -/
private theorem builderKeysKept_initiateBuilderExit
    {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork} {index : BuilderIndex}
    (computed : initiateBuilderExit config state gloas index = .ok after) :
    BuilderKeysKept state after := by
  obtain ⟨inside, _, rfl⟩ := initiateBuilderExit_eq_ok_iff.mp computed
  intro held
  exact held.update rfl rfl

/-- From Izar, a builder deposit request keeps each builder in request form.

A new builder holds the key that the request names through `compute_deposit_pubkey`. -/
private theorem builderKeysKept_processBuilderDepositRequest (pq : .izar ≤ fork)
    {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    BuilderKeysKept state after := by
  unfold processBuilderDepositRequest at computed
  split at computed
  · cases computed
    exact .refl _
  unfold applyBuilderDepositRequest at computed
  dsimp only at computed
  split at computed
  · split at computed
    · obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨added, addedOk, computed⟩ := bind_ok_iff.mp computed
      have grown := builderKeysKept_addBuilderToRegistry pq
        rfl addedOk
      split at computed
      · exact grown.trans (builderKeysKept_initiateBuilderExit (liftAccessor_ok.mp computed))
      · cases computed
        exact grown
    · rename_i notPq
      exact absurd pq notPq
  · simp only [bind, Except.bind, pure, Except.pure] at computed
    repeat' split at computed
    all_goals first
      | (cases computed; exact .refl _)
      | (cases computed; exact fun held => held.update rfl rfl)
      | cases computed

/-- From Izar, a builder exit request keeps each builder in request form. -/
private theorem builderKeysKept_processBuilderExitRequest {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    BuilderKeysKept state after := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, -, -, -, -, exited⟩
  · exact .refl _
  · exact builderKeysKept_initiateBuilderExit exited

/-- From Izar, the payload of the parent keeps each builder in request form. -/
private theorem builderKeysKept_processParentExecutionPayload (pq : .izar ≤ fork)
    {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    BuilderKeysKept state after := by
  rcases processParentExecutionPayload_ok computed with ⟨-, -, rfl⟩ | ⟨-, early, -⟩ |
    ⟨-, -, applied⟩
  · exact .refl _
  · exact absurd pq (Nat.not_le_of_lt early)
  obtain ⟨_, _, _, consolidated, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk,
    consolidationsOk, buildersOk, exitsOk, voluntaryOk, thresholdsOk, -, rfl⟩ :=
    applyParentExecutionPayload_ok_of_pq pq applied
  -- The requests of validators keep the builders.
  have frame := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
  have deposited := foldlM_ok_rel BuilderKeysKept .refl (fun one two => one.trans two)
    (fun _ _ _ ok => builderKeysKept_processBuilderDepositRequest pq ok) buildersOk
  have exited := foldlM_ok_rel BuilderKeysKept .refl (fun one two => one.trans two)
    (fun _ _ _ ok => builderKeysKept_processBuilderExitRequest ok) exitsOk
  have voluntary := foldlM_ok_rel BuilderKeysKept .refl (fun one two => one.trans two)
    (fun _ _ _ ok => .of_builders
      ((writesRegistry_processVoluntaryExitRequest ok).keeps
        (R := fun s t => t.builders = s.builders) fun _ _ => rfl)) voluntaryOk
  have thresholds := foldlM_ok_rel BuilderKeysKept .refl (fun one two => one.trans two)
    (fun _ _ _ ok => by
      rcases processSetSweepThresholdRequest_frame ok with rfl | ⟨_, -, rfl⟩
      · exact .refl _
      · exact .of_builders rfl) thresholdsOk
  exact (BuilderKeysKept.of_builders (settleParentPayment_builders settledOk)).trans <|
    (BuilderKeysKept.of_builders frame.builders).trans <| deposited.trans <| exited.trans <|
    voluntary.trans <| thresholds.trans (.of_builders rfl)

/-- From Izar, a slot keeps each builder in request form. -/
private theorem builderKeysKept_advanceSlot {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after) : BuilderKeysKept state after :=
  fun held gloas builder member =>
    held gloas builder (by rwa [advanceSlot_builders gloas computed] at member)

/-- From Izar, a block keeps each builder in request form.

The parent payload may add a builder, and the withdrawals change builder balances.

Nothing else in a block writes the builders. -/
private theorem builderKeysKept_processBlock (pq : .izar ≤ fork)
    {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {state after : BeaconState preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    BuilderKeysKept state after := by
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨parented, headed, _, _, _, _, _, parentOk, headedOk, withdrawnOk, biddedOk,
    votedFrame, operatedOk, tailFrame, -, -⟩ := processBlock_gloas_steps gloas computed
  have header : BuilderKeysKept parented headed := by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headedOk
    exact .of_builders rfl
  exact (builderKeysKept_processParentExecutionPayload pq parentOk).trans <| header.trans <|
    (builderKeysKept_processWithdrawals withdrawnOk).trans <|
    (BuilderKeysKept.of_builders (processExecutionPayloadBid_builders gloas biddedOk)).trans <|
    (BuilderKeysKept.of_builders votedFrame.builders).trans <|
    (BuilderKeysKept.of_builders (processOperations_builders gloas operatedOk)).trans <|
    .of_builders tailFrame.builders

/-! ## Slots and blocks -/

/-- From Izar, a slot keeps each validator and each builder in request form. -/
theorem advanceSlot_registryKeysAt (pq : .izar ≤ fork) {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after) (held : RegistryKeysAt state) :
    RegistryKeysAt after :=
  ⟨validatorKeysKept_advanceSlot pq computed held.1, builderKeysKept_advanceSlot computed held.2⟩

/-- From Izar, a block keeps each validator and each builder in request form. -/
theorem processBlock_registryKeysAt (pq : .izar ≤ fork) {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {state after : BeaconState preset fork}
    (computed : processBlock config checks engine state block = .ok after)
    (held : RegistryKeysAt state) : RegistryKeysAt after :=
  ⟨validatorKeysKept_processBlock pq computed held.1,
    builderKeysKept_processBlock pq computed held.2⟩

/-! ## The upgrade to Izar -/

/-- **The direct upgrade to Izar gives each validator and each builder its keys in request form.**

The withdrawal credentials of each validator are zero. -/
theorem upgradeToIzar1880_registryKeysAt {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) :
    RegistryKeysAt post := by
  have izar : Fork.izar ≤ Fork.pq := by decide
  refine ⟨?_, fun gloas builder member => ?_⟩
  · simp only [upgradeToIzar1880, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨_, -, vs, -, ⟨builders, _, _⟩, -, first, firstOk, moved, movedOk, _, -, _, -, exited,
      exitedOk, updated, updatedOk, sets, setsOk, _, -, _, -, rfl⟩ := ok
    -- The registry starts as the converted records, which hold their keys.
    have converted : ValidatorsKeysAt first := by
      unfold IzarUpgrade.initial at firstOk
      dsimp only at firstOk
      split at firstOk
      · cases firstOk
        intro v member
        obtain ⟨w, -, rfl⟩ := Array.mem_map.mp (show v ∈ vs.map IzarUpgrade.record from member)
        simp only [Validator.KeysAt, izar, ↓reduceIte]
        exact ⟨rfl, rfl⟩
      · cases firstOk
    -- The consolidations of the upgrade move only balances.
    have held : ValidatorsKeysAt moved := by
      simp only [processConsolidations, processConsolidationsWith, bind_ok_iff] at movedOk
      obtain ⟨_, -, folded⟩ := movedOk
      refine foldlM_ok_invariant ValidatorsKeysAt ?_ converted folded
      rintro s ⟨source, target⟩ t held step
      simp only [bind_ok_iff] at step
      obtain ⟨_, -, _, -, step⟩ := step
      split at step
      · exact held.of_validators (applyConsolidation_validators step)
      · cases step
        exact held
    -- The exits of the validators with no registration write only their epochs.
    have exits : ∀ v ∈ exited, v.KeysAt .pq := by
      simp only [initiateLegacyValidatorExits, bind_ok_iff] at exitedOk
      obtain ⟨_, -, exitedOk⟩ := exitedOk
      obtain ⟨size, each⟩ := legacyValidatorExitsWith_ok_iff.mp exitedOk
      intro v member
      obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
      have before : i < moved.validators.data.size := size ▸ inside
      have old := held _ (Array.getElem_mem before)
      obtain ⟨heze, -, kept, changed⟩ := each i before
      cases legacy : IzarUpgrade.legacy heze moved.validators.data[i] with
      | false => rwa [kept legacy]
      | true =>
        rw [changed legacy]
        unfold legacyValidatorExit
        repeat' split
        all_goals exact old
    have settled : ValidatorsKeysAt updated :=
      processEffectiveBalanceUpdates_keeps izar (·.KeysAt .pq) (fun _ _ _ keys => keys) exits
        updatedOk
    exact settled.of_validators (by rw [upgradeAttestingSets_frame setsOk])
  · have paid := (upgradeToIzar1880_builderFields ok).2.2.1
    simp only [IzarUpgrade.buildersAndPayments, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at paid
    obtain ⟨_, -, _, -, written⟩ := paid
    have same := congrArg Prod.fst written
    dsimp only at same
    rw [← same] at member
    simp only [Array.mem_map] at member
    obtain ⟨old, -, rfl⟩ := member
    simp only [Builder.KeysAt, izar, ↓reduceIte]

/-- An upgrade that reaches Izar gives each record the request form of its XMSS key.

Only the direct upgrade from Heze reaches it, and no upgrade starts there.

The proof does not use `_held`, which stays so that the uses along a run keep their form. -/
theorem upgradeNext_registryKeysAt_of_pq {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) (_held : ForkedKeysAt pre)
    (late : .izar ≤ post.val.fork) :
    RegistryKeysAt post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok <;>
    obtain ⟨_, upgraded, rfl⟩ := ok
  case hegota =>
    exact upgradeToIzar1880_registryKeysAt upgraded
  all_goals exact absurd late (by dsimp; decide)

end EthLib.Consensus
