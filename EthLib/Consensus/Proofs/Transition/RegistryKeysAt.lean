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
import EthLib.Consensus.Proofs.Transition.ParentPayload
import EthLib.Consensus.Proofs.Transition.Withdrawals

/-!
# Proofs: from Izar, every validator and every builder holds its keys in request form

At PQ the record of a validator stores the request form of its XMSS key (`Validator.KeysAt`).

So does the record of a builder (`Builder.KeysAt`).

The upgrade to Izar writes that form for each validator and each builder.

Each later slot and block keeps it.

A slot appends a validator only for a pending deposit.

That deposit names the key through `compute_deposit_pubkey`.

A block appends no validator.

It appends a builder only for a builder deposit request, which names the key in the same way.

Every other write keeps the key fields of the record it changes.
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

From Izar that is the request form of its XMSS key. -/
def RegistryKeysAt (state : BeaconState preset fork) : Prop :=
  ValidatorsKeysAt state ∧ BuildersKeysAt state

/-- A state at PQ or later holds the keys of its registries as they are from Izar. -/
def ForkedKeysAt (forked : ForkedBeaconState preset) : Prop :=
  .izar ≤ forked.fork → RegistryKeysAt forked.state

/-- A validator with the key fields of another validator that holds its keys holds its keys. -/
private theorem Validator.KeysAt.of_keyFields {old validator : Validator}
    (same : validator.keyFields = old.keyFields) (held : old.KeysAt fork) :
    validator.KeysAt fork := by
  simp only [Validator.keyFields, Prod.mk.injEq] at same
  obtain ⟨pubkey, xmss, vrf⟩ := same
  unfold Validator.KeysAt at held ⊢
  rw [pubkey, xmss, vrf]
  exact held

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

/-- A registry that keeps the key fields of its validators and adds none holds its keys. -/
private theorem of_keyFields_prefix (held : ValidatorsKeysAt state)
    (kept : validatorKeyFields state <+: validatorKeyFields after)
    (size : after.validators.data.size ≤ state.validators.data.size) : ValidatorsKeysAt after := by
  intro validator member
  obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
  have before : i < state.validators.data.size := Nat.lt_of_lt_of_le inside size
  obtain ⟨current, found, same⟩ := validators_getElem?_of_validatorKeyFields_prefix kept
    (Array.getElem?_eq_getElem before)
  rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at found
  subst found
  exact Validator.KeysAt.of_keyFields same (held _ (Array.getElem_mem before))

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

end ValidatorKeysKept

/-- A pending deposit to a new key at PQ gives a validator in request form.

Its XMSS key is `compute_validator_deposit_pubkey` of the deposit.

Its 48-byte key is the request form of that XMSS key. -/
private theorem keysAt_getValidatorFromDeposit (pq : .izar ≤ fork) (deposit : PendingDeposit)
    (credentials : Bytes32) (amount : Gwei) :
    (getValidatorFromDeposit preset fork
      (validatorDepositRecordPubkey fork deposit.pubkey deposit.withdrawalCredentials) credentials
      amount (depositRecordKeys fork deposit).1
      (depositRecordKeys fork deposit).2).KeysAt fork := by
  simp only [Validator.KeysAt, pq, ↓reduceIte]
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

/-- The steps of an epoch other than a new validator keep each validator in request form. -/
private theorem keysKeptLaws :
    EpochStepLaws (preset := preset) (fork := fork) ValidatorKeysKept where
  refl := .refl
  trans one two := one.trans two
  setValidatorAt set found key _ _ _ := by
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
    exact fun held => held.putValidator
      (Validator.KeysAt.of_keyFields key (held _ (mem_of_getValidatorAt found)))
  increaseBalance ok := .of_validators (increaseBalance_validators ok)
  decreaseBalance ok := .of_validators (decreaseBalance_validators ok)
  initiateValidatorExit ok := fun held => held.of_keyFields_prefix
    (frame_initiateValidatorExit ok).keyFieldsPrefix
    (Nat.le_of_eq (sameSizes_initiateValidatorExit ok).1)
  bookConsolidation _ _ _ _ _ _ _ _ _ := .of_validators rfl
  coreEntryBalance _ _ := .of_validators rfl
  attestingSets _ _ := .of_validators rfl
  eth1DataVotes _ _ := .of_validators rfl
  inactivityScores _ _ := .of_validators rfl
  slashings _ _ := .of_validators rfl
  historicalRoots _ _ := .of_validators rfl
  historicalSummaries _ _ := .of_validators rfl
  participationRecords _ := .of_validators rfl
  pendingConsolidations _ _ := .of_validators rfl
  syncCommittees _ _ _ := .of_validators rfl
  ptcWindow _ _ := .of_validators rfl
  randaoMixes _ _ := .of_validators rfl
  proposerLookahead _ _ := .of_validators rfl
  preregistrationExpiry _ _ := .of_validators rfl

/-- From Izar, each stage of an epoch keeps each validator in request form. -/
private theorem validatorKeysKept_stage (pq : .izar ≤ fork) {k : EpochStage}
    {state after : BeaconState preset fork}
    (action : EpochStage.action config checks k state = .ok after) :
    ValidatorKeysKept state after := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have edge := EpochStage.action_cases.mp action
  by_cases deposits : k = .pendingDeposits
  · subst deposits
    simp only [EpochStage.Edge, electra, ↓reduceDIte, processPendingDepositsAtFork] at edge
    exact processPendingDeposits_of ValidatorKeysKept .refl (fun one two => one.trans two)
      (fun ok => validatorKeysKept_applyPendingDeposit pq ok)
      (fun _ _ _ => .of_validators rfl) edge
  by_cases ordinary : k ≠ .justification ∧ k ≠ .payments ∧ k ≠ .participation
  · exact keysKeptLaws.epochEdge ⟨ordinary.1, ordinary.2.1, ordinary.2.2, deposits⟩ action
  cases k <;> simp only [EpochStage.Edge, gloas, altair, ↓reduceDIte] at edge
  case justification =>
    exact .of_validators (processJustificationAndFinalization_keeps edge).2.2.2.2.2.1
  case payments =>
    rw [processBuilderPendingPayments_eq edge]
    exact .of_validators rfl
  case participation =>
    subst edge
    exact .of_validators rfl
  all_goals exact absurd ⟨nofun, nofun, nofun⟩ ordinary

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

/-- From Izar, a block keeps each validator in request form.

It keeps the key fields of the validators it has, and appends none. -/
private theorem validatorKeysKept_processBlock (pq : .izar ≤ fork)
    {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {state after : BeaconState preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ValidatorKeysKept state after :=
  fun held => held.of_keyFields_prefix (frame_processBlock computed).keyFieldsPrefix
    (Nat.le_of_eq (processBlock_validators_size_of_izar pq computed))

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
  split at computed
  · rename_i checked matched
    -- Using a preregistration changes only the preregistrations.
    have kept : BuilderKeysKept state checked := by
      unfold useBuilderPreregistration at matched
      simp only [pq, ↓reduceDIte] at matched
      split at matched
      · split at matched
        · cases matched
        · cases matched
          exact .of_builders rfl
      · cases matched
        exact .refl _
    refine kept.trans ?_
    unfold applyBuilderDepositRequest at computed
    split at computed
    · split at computed
      · obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
        obtain ⟨added, addedOk, computed⟩ := bind_ok_iff.mp computed
        have grown := builderKeysKept_addBuilderToRegistry pq
          (by simp only [depositRecordPubkey, pq, ↓reduceIte]) addedOk
        split at computed
        · exact grown.trans (builderKeysKept_initiateBuilderExit (liftAccessor_ok.mp computed))
        · cases computed
          exact grown
      · rename_i notPq
        exact absurd pq notPq
    · simp only [bind, Except.bind, pure, Except.pure] at computed
      repeat' split at computed
      all_goals first
        | (cases computed; exact fun held => held.update rfl rfl)
        | cases computed
  · cases computed
    exact .refl _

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
  obtain ⟨_, _, _, consolidated, _, _, _, _, _, _, settledOk, depositsOk, withdrawalsOk,
    consolidationsOk, buildersOk, exitsOk, preregisteredOk, builderPreregisteredOk, requestedOk,
    -, rfl⟩ := applyParentExecutionPayload_ok_of_pq pq applied
  -- The requests of validators keep the builders.
  have frame := builderFrame_validatorRequests depositsOk withdrawalsOk consolidationsOk
  have deposited := foldlM_ok_rel BuilderKeysKept .refl (fun one two => one.trans two)
    (fun _ _ _ ok => builderKeysKept_processBuilderDepositRequest pq ok) buildersOk
  have exited := foldlM_ok_rel BuilderKeysKept .refl (fun one two => one.trans two)
    (fun _ _ _ ok => builderKeysKept_processBuilderExitRequest ok) exitsOk
  have preregistered := foldlM_ok_rel BuilderKeysKept .refl (fun one two => one.trans two)
    (fun _ _ _ ok => by
      obtain ⟨_, rfl⟩ := processValidatorPreregistrationRequest_eq ok
      exact .of_builders rfl) preregisteredOk
  have builderPreregistered := foldlM_ok_rel BuilderKeysKept .refl (fun one two => one.trans two)
    (fun _ _ _ ok => by
      obtain ⟨_, rfl⟩ := processBuilderPreregistrationRequest_eq ok
      exact .of_builders rfl) builderPreregisteredOk
  have requested := foldlM_ok_rel BuilderKeysKept .refl (fun one two => one.trans two)
    (fun _ _ _ ok => .of_builders
      ((writesRegistry_processVoluntaryExitRequest ok).keeps
        (R := fun s t => t.builders = s.builders) fun _ _ => rfl)) requestedOk
  exact (BuilderKeysKept.of_builders (settleParentPayment_builders settledOk)).trans <|
    (BuilderKeysKept.of_builders frame.builders).trans <| deposited.trans <| exited.trans <|
    preregistered.trans <| builderPreregistered.trans <| requested.trans (.of_builders rfl)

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

/-- The upgrade of a filtered Heze state to PQ gives each record the request form of its key. -/
theorem upgradeToIzarMerged_registryKeysAt {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzarMerged config pre = .ok post) :
    RegistryKeysAt post := by
  refine ⟨fun validator member => ?_, fun gloas builder member => ?_⟩
  · obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
    unfold Validator.KeysAt
    rw [ite_eq_left (show Fork.izar ≤ Fork.izar from Nat.le_refl _)]
    exact upgradeToIzarMerged_pubkey ok inside
  · rw [(upgradeToIzarMerged_builderFields ok).2.2.1] at member
    simp only [computeBuilders, Array.mem_map] at member
    obtain ⟨old, -, rfl⟩ := member
    unfold Builder.KeysAt
    rw [ite_eq_left (show Fork.izar ≤ Fork.izar from Nat.le_refl _)]
    split <;> rfl

/-- The upgrade to Izar gives each validator and each builder the request form of its XMSS key.

The registration filter before it changes neither key. -/
theorem upgradeToIzar_registryKeysAt {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post) :
    RegistryKeysAt post := by
  obtain ⟨_, _, _, upgraded, rfl⟩ := upgradeToIzar_merged ok
  exact upgradeToIzarMerged_registryKeysAt upgraded

/-- An upgrade that reaches Izar gives each record the request form of its XMSS key.

The upgrade to Izar writes that form, and the upgrade to PQ carries the registries. -/
theorem upgradeNext_registryKeysAt_of_pq {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) (held : ForkedKeysAt pre)
    (late : .izar ≤ post.val.fork) :
    RegistryKeysAt post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok <;>
    obtain ⟨_, upgraded, rfl⟩ := ok
  case hegota =>
    exact upgradeToIzar_registryKeysAt upgraded
  case izar =>
    obtain ⟨validators, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, builders, -⟩ :=
      upgradeToPq_carry upgraded
    obtain ⟨vHeld, bHeld⟩ := held (Nat.le_refl _)
    refine ⟨fun v member => ?_, fun _ b member => ?_⟩
    · have := vHeld v (validators ▸ member)
      simpa only [Validator.KeysAt, show Fork.izar ≤ Fork.izar by decide,
        show Fork.izar ≤ Fork.pq by decide, ↓reduceIte] using this
    · have := bHeld (show Fork.glamsterdam ≤ Fork.izar by decide) b (builders ▸ member)
      simpa only [Builder.KeysAt, show Fork.izar ≤ Fork.izar by decide,
        show Fork.izar ≤ Fork.pq by decide, ↓reduceIte] using this
  all_goals exact absurd late (by dsimp; decide)

end EthLib.Consensus
