module

public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.EpochUpdates
public import EthLib.Consensus.Proofs.Transition.EpochPending
public import EthLib.Consensus.Proofs.Transition.IzarCapAtDeposit
public import EthLib.Consensus.Proofs.Transition.IzarCapAtUpgrade
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.IzarEffectiveBalance

/-!
# Proofs: from Izar, the stored maximum of a validator is fixed

A validator already in the registry keeps its stored maximum through a block, an epoch and a slot.

Only a deposit that adds a validator and the upgrade into Izar write a stored maximum.

So every stored maximum stays at most `MAX_EFFECTIVE_BALANCE_IZAR`.

No step from Izar raises an effective balance above the stored maximum of its validator.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

namespace StoredBound

/-- Every stored maximum of the registry is at most `MAX_EFFECTIVE_BALANCE_IZAR`. -/
private abbrev Bounded (state : BeaconState preset fork) : Prop :=
  ∀ v ∈ state.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR

/-- From Izar, every effective balance is at most the stored maximum of its validator.

Before Izar this asks nothing, since no state stores a maximum. -/
private abbrev Within (state : BeaconState preset fork) : Prop :=
  .izar ≤ fork → ∀ v ∈ state.validators.data, v.effectiveBalance ≤ v.maxEffectiveBalance

/-- What each step keeps of the stored maxima. -/
private structure Keeps (state after : BeaconState preset fork) : Prop where
  -- Each validator already in the registry keeps its stored maximum.
  stored : ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
    ∃ w, after.validators.data[i]? = some w ∧ w.maxEffectiveBalance = v.maxEffectiveBalance
  -- Each validator that the step adds has a stored maximum within the bound.
  added : ∀ (i : Nat) (w : Validator), after.validators.data[i]? = some w →
    state.validators.data[i]? = none → w.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR
  -- Each effective balance stays within the stored maximum.
  within : Within state → Within after

/-- Equal validator arrays keep the stored maxima. -/
private theorem Keeps.of_data
    (same : after.validators.data = state.validators.data := by rfl) : Keeps state after where
  stored _ v found := ⟨v, same ▸ found, rfl⟩
  added _ _ found none := by simp [same, none] at found
  within held izar := same ▸ held izar

private theorem Keeps.refl (state : BeaconState preset fork) : Keeps state state := .of_data

private theorem Keeps.trans {first second third : BeaconState preset fork}
    (one : Keeps first second) (two : Keeps second third) : Keeps first third where
  stored i v found := by
    obtain ⟨u, middle, first⟩ := one.stored i v found
    obtain ⟨w, last, second⟩ := two.stored i u middle
    exact ⟨w, last, second.trans first⟩
  added i w found new := by
    cases middle : second.validators.data[i]? with
    | none => exact two.added i w found middle
    | some u =>
      obtain ⟨w', last, same⟩ := two.stored i u middle
      cases Option.some.inj (found.symm.trans last)
      exact same ▸ one.added i u middle new
  within := two.within ∘ one.within

/-- Such a step keeps every stored maximum at most `MAX_EFFECTIVE_BALANCE_IZAR`. -/
private theorem Keeps.bounded (kept : Keeps state after) (held : Bounded state) :
    Bounded after := by
  intro w member
  obtain ⟨i, found⟩ := Array.mem_iff_getElem?.mp member
  cases before : state.validators.data[i]? with
  | none => exact kept.added i w found before
  | some v =>
    obtain ⟨w', last, same⟩ := kept.stored i v before
    cases Option.some.inj (found.symm.trans last)
    exact same ▸ held v (Array.mem_of_getElem? before)

/-- A fold of steps that each keep the stored maxima keeps them. -/
private theorem Keeps.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s x s', step s x = .ok s' → Keeps s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : Keeps state after :=
  foldlM_ok_invariant (Keeps state) (fun _ _ _ before ok => before.trans (keeps _ _ _ ok))
    (Keeps.refl state) computed

/-- A write that keeps the stored maximum and the effective balance keeps the stored maxima. -/
private theorem Keeps.setValidatorAt {index : Nat} {validator old : Validator}
    (found : getValidatorAt state index = .ok old)
    (set : state.setValidatorAt index validator = .ok after)
    (cap : validator.maxEffectiveBalance = old.maxEffectiveBalance)
    (effective : validator.effectiveBalance = old.effectiveBalance) :
    Keeps state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have read := getValidatorAt_eq_ok_iff.mp found
  constructor <;> simp only [Within, BeaconState.putValidator,
    Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set]
  · intro i v before
    split
    · subst i
      cases Option.some.inj (read.symm.trans before)
      exact ⟨_, rfl, cap⟩
    · exact ⟨v, before, rfl⟩
  · intro i w written new
    split at written
    · subst i
      simp [read] at new
    · simp [new] at written
  · intro held izar v member
    rcases Array.mem_or_eq_of_mem_set member with old | rfl
    · exact held izar v old
    · rw [cap, effective]
      exact held izar old (Array.mem_of_getElem? read)

private theorem Keeps.setValidator {index : ValidatorIndex} {validator old : Validator}
    (found : getValidator state index = .ok old)
    (set : state.setValidator index validator = .ok after)
    (cap : validator.maxEffectiveBalance = old.maxEffectiveBalance)
    (effective : validator.effectiveBalance = old.effectiveBalance) :
    Keeps state after :=
  Keeps.setValidatorAt (by rwa [← getValidator_eq_getValidatorAt])
    (by rwa [← setValidator_eq_setValidatorAt]) cap effective

/-- The validator of a deposit stores at most the bound: from Izar by its checks, before as 0. -/
private theorem getValidatorFromDeposit_bounded {pubkey : Cryptography.Bls.BLSPubkey}
    {credentials : Bytes32} {amount : Gwei} {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot} :
    (validatorOfDeposit preset fork pubkey credentials amount xmssPubkey
      vrfRoot).maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR := by
  by_cases izar : Fork.izar ≤ fork
  · exact getValidatorFromDeposit_maxEffectiveBalance_le_izar izar
  · simp only [validatorOfDeposit, validatorOfRounded, izar, ↓reduceIte]
    exact UInt64.zero_le

/-- From Izar, the validator of a deposit has an effective balance within its stored maximum. -/
private theorem getValidatorFromDeposit_within {pubkey : Cryptography.Bls.BLSPubkey}
    {credentials : Bytes32} {amount : Gwei} {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    (izar : .izar ≤ fork) :
    let v := validatorOfDeposit preset fork pubkey credentials amount xmssPubkey vrfRoot
    v.effectiveBalance ≤ v.maxEffectiveBalance := by
  simp only [validatorOfDeposit, validatorOfRounded, maxEffectiveBalanceAtFork, izar, ↓reduceIte]
  exact Std.min_le_right

/-- Appending a validator that meets both bounds keeps the stored maxima. -/
private theorem Keeps.push {validator : Validator}
    (pushed : after.validators.data = state.validators.data.push validator)
    (own : validator.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (effective : .izar ≤ fork → validator.effectiveBalance ≤ validator.maxEffectiveBalance) :
    Keeps state after := by
  constructor <;> simp only [Within, pushed, Array.getElem?_push]
  · intro i v before
    have inside := (Array.getElem?_eq_some_iff.mp before).1
    exact ⟨v, by simp [Nat.ne_of_lt inside, before], rfl⟩
  · intro i w written new
    split at written
    · exact Option.some.inj written ▸ own
    · simp [new] at written
  · intro held izar v member
    rcases Array.mem_push.mp member with old | rfl
    · exact held izar v old
    · exact effective izar

/-! ## The steps of a block -/

private theorem keeps_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : Keeps state after :=
  Keeps.of_data (congrArg (·.data) (increaseBalance_validators computed))

private theorem keeps_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : Keeps state after :=
  Keeps.of_data (congrArg (·.data) (decreaseBalance_validators computed))

private theorem keeps_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) : Keeps state after := by
  obtain ⟨old, read, unchanged | ⟨-, queued, exitEpoch, withdrawable, queue, -, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · rw [unchanged.2]
    exact Keeps.refl _
  · have same := (exitEpochAndUpdateChurnAtFork_validators queue).1
    have found : getValidator queued index = .ok old :=
      (getValidator_of_validators_eq same index).trans read
    exact (Keeps.of_data (congrArg (·.data) same) : Keeps state queued).trans
      (Keeps.setValidator found set rfl rfl)

private theorem keeps_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    Keeps state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  refine (keeps_initiateValidatorExit run.exitedOk).trans <|
    (Keeps.setValidator
      (validator := { run.validator with slashed := true, withdrawableEpoch := _ })
      run.validatorOk run.markedOk rfl rfl).trans <|
    (Keeps.of_data :
      Keeps run.marked { run.marked with slashings := run.slashings }).trans <|
    (keeps_decreaseBalance run.loweredOk).trans <|
    (keeps_increaseBalance run.raisedOk).trans <|
    (keeps_increaseBalance run.whistleblowerPaidOk).trans ?_
  rw [done, run.result_writes]
  exact Keeps.of_data

private theorem keeps_processProposerSlashing {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    Keeps state after :=
  keeps_slashValidator (slashValidator_of_processProposerSlashing computed)

private theorem keeps_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    Keeps state after :=
  foldlM_slashIfSlashable_rel Keeps Keeps.refl .trans
    (fun _ _ slashed => keeps_slashValidator slashed)
    (foldlM_slashIfSlashable_of_processAttesterSlashing computed)

private theorem keeps_requestPartialWithdrawal {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    Keeps state after := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at computed
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := computed
    obtain ⟨-, validators, -⟩ := computeExitEpochAndUpdateChurn_earliest churned
    exact Keeps.of_data (by rw [validators])
  · cases computed
    exact Keeps.refl _

private theorem keeps_liftInitiateValidatorExit {index : ValidatorIndex}
    (computed : liftAccessor (initiateValidatorExit config state index) = .ok after) :
    Keeps state after :=
  keeps_initiateValidatorExit (liftAccessor_ok.mp computed)

/-- A withdrawal request keeps each stored maximum. -/
private theorem keeps_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    Keeps state after := by
  unfold processWithdrawalRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact Keeps.refl _)
    | exact keeps_requestPartialWithdrawal computed
    | exact keeps_liftInitiateValidatorExit computed

private theorem keeps_processDepositRequest {electra : .pectra ≤ fork}
    {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    Keeps state after := by
  obtain ⟨_, _, rfl⟩ := processDepositRequest_fields computed
  exact Keeps.of_data

private theorem keeps_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    Keeps state after := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, source, _, _, accepted, queued⟩
  · exact Keeps.refl _
  · rcases switchToCompoundingValidator_run_or_credentials switched with
        ⟨run, rfl⟩ | ⟨rv, rc, rRead, rWrite⟩
    case inr => exact Keeps.setValidator rRead rWrite rfl rfl
    obtain ⟨_, queued⟩ := queueExcessActiveBalance_writes run.queuedOk
    have queuedStep : Keeps run.switched run.queued := by
      rw [queued]
      exact Keeps.of_data
    exact (Keeps.setValidator run.validatorOk run.switchedOk rfl rfl).trans queuedStep
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    exact (Keeps.of_data : Keeps state run.churn.result.1).trans <|
      (Keeps.setValidator (state := run.churn.result.1) (old := source)
        (getValidator_eq_ok_iff.mpr (by exact accepted.sourceAt)) run.writtenOk
        rfl rfl).trans Keeps.of_data

private theorem keeps_processBuilderDepositRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    Keeps state after := by
  obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders computed
  exact Keeps.of_data

private theorem keeps_processBuilderExitRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    Keeps state after := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, _, _, _, _, exited⟩
  · exact Keeps.refl _
  · simp only [initiateBuilderExit, bind_ok_iff] at exited
    obtain ⟨_, _, _, _, set⟩ := exited
    obtain ⟨_, rfl⟩ := setBuilder_ok set
    exact Keeps.of_data

private theorem keeps_processValidatorPqRegistrationRequest
    {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after) :
    Keeps state after := by
  unfold processValidatorPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact Keeps.of_data)

private theorem keeps_processBuilderPqRegistrationRequest {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : BuilderPQRegistrationRequest}
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after) :
    Keeps state after := by
  unfold processBuilderPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact Keeps.of_data)

private theorem keeps_processParentRequests {gloas : .glamsterdam ≤ fork}
    {requests : ExecutionRequests preset fork}
    (computed : processParentRequests config checks state gloas requests = .ok after) :
    Keeps state after := by
  unfold processParentRequests at computed
  simp only [bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, depositsOk, _, withdrawalsOk, _, consolidationsOk, _, buildersOk, _, exitsOk,
    computed⟩ := computed
  refine (Keeps.foldlM (fun _ _ _ ok => keeps_processDepositRequest ok) depositsOk).trans <|
    (Keeps.foldlM (fun _ _ _ ok => keeps_processWithdrawalRequest ok)
      withdrawalsOk).trans <|
    (Keeps.foldlM (fun _ _ _ ok => keeps_processConsolidationRequest ok)
      consolidationsOk).trans <|
    (Keeps.foldlM (fun _ _ _ ok => keeps_processBuilderDepositRequest ok)
      buildersOk).trans <|
    (Keeps.foldlM (fun _ _ _ ok => keeps_processBuilderExitRequest ok) exitsOk).trans ?_
  unfold processParentPqRegistrations at computed
  split at computed
  · simp only [bind_ok_iff, ← Array.foldlM_toList] at computed
    obtain ⟨_, validatorsOk, buildersOk⟩ := computed
    exact (Keeps.foldlM (fun _ _ _ ok => keeps_processValidatorPqRegistrationRequest ok)
      validatorsOk).trans
      (Keeps.foldlM (fun _ _ _ ok => keeps_processBuilderPqRegistrationRequest ok) buildersOk)
  · cases computed
    exact Keeps.refl _

/-- The parent execution payload keeps each stored maximum. -/
private theorem keeps_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    Keeps state after := by
  rcases processParentExecutionPayload_eq_or_applied computed with rfl | applied
  · exact Keeps.refl _
  obtain ⟨settled, _, _, paid, ran, -, rfl⟩ := applyParentExecutionPayload_writes applied
  have settledStep : Keeps state settled := by
    rw [settleParentPayment_eq paid]
    exact Keeps.of_data
  exact settledStep.trans ((keeps_processParentRequests ran).trans Keeps.of_data)

/-- The block header keeps each stored maximum. -/
private theorem keeps_processBlockHeader {block : BeaconBlock preset fork}
    (computed : processBlockHeader state block = .ok after) : Keeps state after := by
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq computed
  exact Keeps.of_data

/-- The RANDAO mix keeps each stored maximum. -/
private theorem keeps_processRandao {body : BeaconBlockBody preset fork}
    (computed : processRandao config checks state body = .ok after) : Keeps state after := by
  obtain ⟨_, rfl⟩ := processRandao_eq computed
  exact Keeps.of_data

/-- The Eth1 data vote keeps each stored maximum. -/
private theorem keeps_processEth1Data {before : fork < .hegota}
    {body : BeaconBlockBody preset fork}
    (computed : processEth1Data before state body = .ok after) : Keeps state after := by
  obtain ⟨_, _, rest⟩ := processEth1Data_eq computed
  rw [← rest]
  exact Keeps.of_data

private theorem keeps_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    Keeps state after :=
  Keeps.of_data (by
    -- The flags and the proposer reward leave the registry alone, and so does a payment.
    by_cases altair : Fork.altair ≤ fork
    · rw [processAttestation_of_altair altair] at computed
      obtain ⟨_, _, _, raised, raisedOk, written⟩ := processAttestationAltair_writes computed
      obtain ⟨_, set⟩ := increaseBalance_ok raisedOk
      obtain ⟨_, rfl⟩ := setBalance_ok set
      rw [written]
      unfold setEpochParticipation
      split <;> rfl
    · obtain ⟨_, -, -, -, -, recorded, -⟩ :=
        processAttestation_records (Nat.lt_of_not_le altair) computed
      have kept := recordPendingAttestation_ok recorded
      split at kept <;>
      · obtain ⟨_, rest⟩ := kept
        rw [← rest])

/-- A voluntary exit keeps each stored maximum. -/
private theorem keeps_processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    Keeps state after :=
  keeps_initiateValidatorExit (processVoluntaryExit_initiates computed)

/-- A BLS credential change keeps each stored maximum. -/
private theorem keeps_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    Keeps state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok computed
  exact Keeps.setValidator run.validatorOk run.nextOk rfl rfl

private theorem keeps_addValidatorToRegistry {pubkey : Cryptography.Bls.BLSPubkey}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount xmssPubkey vrfRoot
      = .ok after) :
    Keeps state after :=
  Keeps.push (addValidatorToRegistry_validators_eq_push computed) getValidatorFromDeposit_bounded
    getValidatorFromDeposit_within

/-- A deposit keeps each stored maximum. -/
private theorem keeps_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    Keeps state after := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  refine (Keeps.of_data (state := state)
    (after := { state with eth1DepositIndex := fun _ => next })).trans ?_
  unfold applyDeposit at applied
  split at applied
  · unfold applyDepositElectra at applied
    split at applied
    · simp only [bind_ok_iff] at applied
      obtain ⟨_, _, applied⟩ := applied
      split at applied
      · simp only [bind_ok_iff, liftAccessor_ok] at applied
        obtain ⟨_, added, pushed⟩ := applied
        obtain ⟨_, rfl⟩ := addPendingDeposit_eq pushed
        exact (keeps_addValidatorToRegistry added).trans Keeps.of_data
      · cases applied
        exact Keeps.refl _
    · obtain ⟨_, rfl⟩ := addPendingDeposit_eq (liftAccessor_ok.mp applied)
      exact Keeps.of_data
  · rcases applyPendingDeposit_cases applied with rfl | ⟨_, raised⟩ |
      ⟨-, _, added, rfl | ⟨_, _, _, pq, -⟩⟩
    · exact Keeps.refl _
    · exact keeps_increaseBalance raised
    · exact keeps_addValidatorToRegistry added
    -- The exit at once of a legacy deposit's validator is a PQ step; this deposit is Electra's.
    · exact absurd pq (Nat.not_le_of_lt (Nat.lt_trans before (by decide)))

/-- The execution requests of a block keep each stored maximum. -/
private theorem keeps_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    Keeps state after := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, depositsOk, _, withdrawalsOk, consolidationsOk⟩ := computed
  exact (Keeps.foldlM (fun _ _ _ ok => keeps_processDepositRequest ok) depositsOk).trans <|
    (Keeps.foldlM (fun _ _ _ ok => keeps_processWithdrawalRequest ok)
      withdrawalsOk).trans <|
    Keeps.foldlM (fun _ _ _ ok => keeps_processConsolidationRequest ok) consolidationsOk

private theorem keeps_processOperations {body : BeaconBlockBody preset fork}
    {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    Keeps state after := by
  unfold processOperations at computed
  split at computed
  · obtain ⟨run, rfl⟩ := processOperationsGloas_steps computed
    rw [run.result_eq_changed]
    exact (Keeps.foldlM (fun _ _ _ ok => keeps_processProposerSlashing ok)
      run.proposerSlashedOk).trans <|
      (Keeps.foldlM (fun _ _ _ ok => keeps_processAttesterSlashing ok)
        run.attesterSlashedOk).trans <|
      (Keeps.foldlM (fun _ _ _ ok => keeps_processAttestation ok)
        run.attestedOk).trans <|
      (Keeps.foldlM (fun _ _ _ ok => keeps_processVoluntaryExit ok)
        run.exitedOk).trans <|
      Keeps.foldlM (fun _ _ _ ok => keeps_processBlsToExecutionChange ok) run.changedOk
  simp only [bind_ok_iff, ensure_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, _, _, _, _, proposersOk, _, attestersOk, _, attestedOk, _, depositedOk, exited,
    exitsOk, changed, changesOk, requestsOk⟩ := computed
  have changes : Keeps exited changed := by
    unfold processBlsToExecutionChanges at changesOk
    split at changesOk
    · rw [← Array.foldlM_toList] at changesOk
      exact Keeps.foldlM (fun _ _ _ ok => keeps_processBlsToExecutionChange ok) changesOk
    · simp only [pure, Except.pure, Except.ok.injEq] at changesOk
      exact changesOk ▸ Keeps.refl _
  have requests : Keeps changed after := by
    split at requestsOk
    · exact keeps_processExecutionRequests requestsOk
    · simp only [pure, Except.pure, Except.ok.injEq] at requestsOk
      exact requestsOk ▸ Keeps.refl _
  exact (Keeps.foldlM (fun _ _ _ ok => keeps_processProposerSlashing ok)
    proposersOk).trans <|
    (Keeps.foldlM (fun _ _ _ ok => keeps_processAttesterSlashing ok) attestersOk).trans <|
    (Keeps.foldlM (fun _ _ _ ok => keeps_processAttestation ok) attestedOk).trans <|
    (Keeps.foldlM (fun _ _ _ ok => keeps_processDeposit ok) depositedOk).trans <|
    (Keeps.foldlM (fun _ _ _ ok => keeps_processVoluntaryExit ok) exitsOk).trans <|
    changes.trans requests

/-- The execution payload of a block keeps each stored maximum. -/
private theorem keeps_processBlockExecution {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    Keeps state after :=
  processBlockExecution_of_writes Keeps (Keeps.refl _) (fun one two => one.trans two)
    (fun withdrawn => processWithdrawals_of Keeps (Keeps.refl _)
      (fun _ applied => applyExpectedWithdrawals_of Keeps Keeps.refl
        (fun one two => one.trans two)
        (fun ok => by
          obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases ok
          · exact Keeps.of_data
          · exact keeps_decreaseBalance lowered)
        (fun _ validators => Keeps.of_data (congrArg (·.data) validators)) applied) withdrawn)
    (fun _ _ => Keeps.of_data) computed

/-- A block keeps each stored maximum. -/
private theorem keeps_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    Keeps state after := by
  obtain ⟨_, last, started, operatedOk, -, synced⟩ := processBlock_operationsInput computed
  have head := started.step_of Keeps Keeps.refl (fun one two => one.trans two)
    (fun _ ok => keeps_processParentExecutionPayload ok)
    (fun ok => keeps_processBlockHeader ok) (fun _ ok => keeps_processBlockExecution ok)
    (fun ok => keeps_processRandao ok) (fun _ ok => keeps_processEth1Data ok)
  have tail : Keeps last after := by
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact Keeps.of_data
    · cases synced
      exact Keeps.refl _
  exact head.trans <| (keeps_processOperations operatedOk).trans tail

/-! ## The stages of an epoch -/

/-- From Electra, the registry updates write only the epochs of a validator. -/
private theorem keeps_processRegistryUpdates (electra : .pectra ≤ fork)
    (computed : processRegistryUpdates config state = .ok after) : Keeps state after := by
  refine processRegistryUpdates_invariant_of_electra electra (Keeps state) ?_ (.refl _) computed
  intro _ _ current index next held step
  refine held.trans ?_
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨validator, found, step⟩ := step
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, written⟩ := step
    exact Keeps.setValidatorAt found written rfl rfl
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, exited⟩ := step
    exact keeps_initiateValidatorExit exited
  split at step
  · exact Keeps.setValidatorAt found (liftAccessor_ok.mp step) rfl rfl
  · simp only [pure, Except.pure, Except.ok.injEq] at step
    exact step ▸ .refl _

/-- From Electra, the pending deposits keep each stored maximum.

A deposit adds at most one validator, whose stored maximum meets the bound. -/
private theorem keeps_processPendingDeposits {electra : .pectra ≤ fork}
    (computed : processPendingDepositsAtFork config checks state electra = .ok after) :
    Keeps state after := by
  refine processPendingDeposits_of Keeps .refl (fun one two => one.trans two) (fun applied => ?_)
    (fun _ _ _ => .of_data) computed
  rcases applyPendingDeposit_cases applied with rfl | ⟨_, raised⟩ |
    ⟨_, added, addedOk, rfl | ⟨_, _, _, -, -, read, -, written⟩⟩
  · exact .refl _
  · exact keeps_increaseBalance raised
  · exact keeps_addValidatorToRegistry addedOk
  -- An exit at once writes only the exit fields of the validator added.
  · exact (keeps_addValidatorToRegistry addedOk).trans (Keeps.setValidator read written rfl rfl)

/-- The pending consolidations move balances only. -/
private theorem keeps_processPendingConsolidations {electra : .pectra ≤ fork}
    (computed : processPendingConsolidations state electra = .ok after) : Keeps state after := by
  simp only [processPendingConsolidations, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at computed
  obtain ⟨_, -, _, passed, rfl⟩ := computed
  exact (passPendingConsolidations_of Keeps .refl (fun one two => one.trans two) (fun _ => True)
    (fun _ _ _ lowered raised => (keeps_decreaseBalance lowered).trans
      (keeps_increaseBalance raised)) (fun _ _ => trivial) passed).2.trans .of_data

/-- From Izar, each stage of an epoch keeps each stored maximum. -/
private theorem keeps_epochStage (izar : .izar ≤ fork) {k : EpochStage}
    (computed : EpochStage.action config checks k state = .ok after) : Keeps state after := by
  have edge := EpochStage.action_cases.mp computed
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) izar
  by_cases other : k ≠ .registry ∧ k ≠ .pendingDeposits ∧ k ≠ .effectiveBalances ∧
      (.pq ≤ fork → k ≠ .pendingConsolidations)
  · exact .of_data (congrArg (·.data) (edge.validators_eq other))
  cases k
  case registry => exact keeps_processRegistryUpdates electra edge
  case pendingDeposits =>
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact keeps_processPendingDeposits edge
  case effectiveBalances =>
    obtain ⟨_, each⟩ := IzarEffectiveBalance.processEffectiveBalanceUpdates_ok edge
    refine ⟨fun i v found => ?_, fun i w found new => ?_, fun held _ => ?_⟩
    · obtain ⟨_, _, _, _, _, read, -⟩ := each i v found
      exact ⟨_, read, rfl⟩
    · have inside := (Array.getElem?_eq_some_iff.mp found).1
      have size := (sameSizes_processEffectiveBalanceUpdates edge).1
      exact absurd (size ▸ inside) (Nat.not_lt_of_le (Array.getElem?_eq_none_iff.mp new))
    -- The update keeps an effective balance or sets one at most the stored maximum.
    · exact processEffectiveBalanceUpdates_keeps izar
        (fun v => v.effectiveBalance ≤ v.maxEffectiveBalance)
        (fun _ _ choice kept => choice.elim (fun same => same ▸ kept) id) (held izar) edge
  case pendingConsolidations =>
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact keeps_processPendingConsolidations edge
  all_goals exact absurd ⟨nofun, nofun, nofun, fun _ => nofun⟩ other

/-- From Izar, an epoch keeps each stored maximum. -/
private theorem keeps_processEpoch (izar : .izar ≤ fork)
    (computed : processEpoch config checks state = .ok after) : Keeps state after :=
  (processEpoch_trace computed).transport Keeps Keeps.refl (fun one two => one.trans two)
    fun _ _ _ _ step => keeps_epochStage izar step

/-- From Izar, a slot keeps each stored maximum: the caching of the slot keeps the registry. -/
private theorem keeps_advanceSlot (izar : .izar ≤ fork)
    (computed : advanceSlot config checks state = .ok after) : Keeps state after := by
  simp only [advanceSlot, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨next, -, slotted, slottedOk, epoched, epochedOk, rfl⟩ := computed
  -- The caching of the slot writes roots, the header and availability bits, not the registry.
  have cached : slotted.validators = state.validators := by
    obtain ⟨_, rfl⟩ := processSlot_ok slottedOk
    rfl
  refine (Keeps.of_data (congrArg (·.data) cached) : Keeps state slotted).trans ?_
  have epochStep : Keeps slotted epoched := by
    unfold processEpochIfLastSlot at epochedOk
    split at epochedOk
    · exact keeps_processEpoch izar epochedOk
    · simp only [pure, Except.pure, Except.ok.injEq] at epochedOk
      exact epochedOk ▸ Keeps.refl _
  exact epochStep.trans .of_data

/-! ## Upgrades -/

/-- No upgrade starts at Izar or later: the next fork of PQ is not specified. -/
theorem upgradeNext_ne_ok_of_izar {s : ForkedBeaconState preset}
    (izar : .izar ≤ s.fork) {t : {t : ForkedBeaconState preset // s.fork < t.fork}} :
    upgradeNext config checks s ≠ .ok t := by
  obtain ⟨fork, state⟩ := s
  dsimp only at izar
  cases fork <;> first
    | exact absurd izar (by decide)
    | simp [upgradeNext, throw, throwThe, MonadExceptOf.throw]

end StoredBound

open StoredBound

/-- **A block keeps the stored maximum of each validator already in the registry.**

This holds at every fork. A validator that the block adds has no earlier stored maximum. -/
theorem maxEffectiveBalance_eq_processBlock {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    (ok : processBlock config checks engine s block = .ok t)
    {i : Nat} {v : Validator} (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧ w.maxEffectiveBalance = v.maxEffectiveBalance :=
  (keeps_processBlock ok).stored i v found

/-- **From Izar, a slot keeps the stored maximum of each validator already in the registry.**

The slot may end an epoch. -/
theorem maxEffectiveBalance_eq_advanceSlot {f : Fork} {s t : BeaconState preset f}
    (izar : .izar ≤ f) (ok : advanceSlot config checks s = .ok t)
    {i : Nat} {v : Validator} (found : s.validators.data[i]? = some v) :
    ∃ w, t.validators.data[i]? = some w ∧ w.maxEffectiveBalance = v.maxEffectiveBalance :=
  (keeps_advanceSlot izar ok).stored i v found

/-- From Izar, a block keeps every stored maximum at most `MAX_EFFECTIVE_BALANCE_IZAR`. -/
theorem maxEffectiveBalance_le_izar_processBlock {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f} (izar : .izar ≤ f)
    (ok : processBlock config checks engine s block = .ok t)
    (stored : ∀ v ∈ s.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    ∀ v ∈ t.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR :=
  -- Every block keeps each stored maximum, before Izar too.
  have _ := izar
  (keeps_processBlock ok).bounded stored

/-- From Izar, an epoch keeps every stored maximum at most `MAX_EFFECTIVE_BALANCE_IZAR`. -/
theorem maxEffectiveBalance_le_izar_processEpoch {f : Fork} {s t : BeaconState preset f}
    (izar : .izar ≤ f) (ok : processEpoch config checks s = .ok t)
    (stored : ∀ v ∈ s.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    ∀ v ∈ t.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR :=
  (keeps_processEpoch izar ok).bounded stored

/-- From Izar, a slot keeps every stored maximum at most `MAX_EFFECTIVE_BALANCE_IZAR`. -/
theorem maxEffectiveBalance_le_izar_advanceSlot {f : Fork} {s t : BeaconState preset f}
    (izar : .izar ≤ f) (ok : advanceSlot config checks s = .ok t)
    (stored : ∀ v ∈ s.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    ∀ v ∈ t.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR :=
  (keeps_advanceSlot izar ok).bounded stored

/-- From Izar, a slot across forks is a slot: no upgrade comes after Izar. -/
private theorem advanceSlotAcross_of_izar {s t : ForkedBeaconState preset}
    (izar : .izar ≤ s.fork) (ok : advanceSlotAcross config checks s = .ok t) :
    ∃ slotted, advanceSlot config checks s.state = .ok slotted ∧ t = ⟨s.fork, slotted⟩ := by
  simp only [advanceSlotAcross, bind_ok_iff] at ok
  obtain ⟨slotted, slottedOk, upgraded⟩ := ok
  rw [processUpgrades] at upgraded
  split at upgraded
  · obtain ⟨next, nextOk, -⟩ := bind_ok_iff.mp upgraded
    exact absurd nextOk (upgradeNext_ne_ok_of_izar (s := ⟨s.fork, slotted⟩) izar)
  · simp only [pure, Except.pure, Except.ok.injEq] at upgraded
    exact ⟨slotted, slottedOk, upgraded.symm⟩

/-- **From Izar, a run keeps the stored maximum of each validator already in the registry.**

A deposit during the run adds a validator at a new position, so it writes no earlier one.

The run must start at Izar: the upgrade into Izar writes every stored maximum. -/
theorem Run.maxEffectiveBalance_eq {s t : ForkedBeaconState preset}
    (run : Run config checks s t) (izar : .izar ≤ s.fork)
    {i : Nat} {v : Validator} (found : s.state.validators.data[i]? = some v) :
    ∃ w, t.state.validators.data[i]? = some w ∧
      w.maxEffectiveBalance = v.maxEffectiveBalance := by
  suffices kept : .izar ≤ t.fork ∧ ∃ w, t.state.validators.data[i]? = some w ∧
      w.maxEffectiveBalance = v.maxEffectiveBalance from kept.2
  induction run with
  | nil => exact ⟨izar, v, found, rfl⟩
  | snoc _ step ih =>
    obtain ⟨late, u, middle, first⟩ := ih
    cases step with
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      obtain ⟨w, last, second⟩ := maxEffectiveBalance_eq_processBlock blockRun.processedOk middle
      exact ⟨late, w, last, second.trans first⟩
    | slot ok =>
      obtain ⟨_, slottedOk, rfl⟩ := advanceSlotAcross_of_izar late ok
      obtain ⟨w, last, second⟩ := maxEffectiveBalance_eq_advanceSlot late slottedOk middle
      exact ⟨late, w, last, second.trans first⟩

/-- From Izar, a block keeps every effective balance at most its validator's stored maximum. -/
theorem effectiveBalance_le_maxEffectiveBalance_processBlock {f : Fork}
    {s t : BeaconState preset f} {engine : ExecutionEngine preset f} {block : BeaconBlock preset f}
    (izar : .izar ≤ f) (ok : processBlock config checks engine s block = .ok t)
    (within : ∀ v ∈ s.validators.data, v.effectiveBalance ≤ v.maxEffectiveBalance) :
    ∀ v ∈ t.validators.data, v.effectiveBalance ≤ v.maxEffectiveBalance :=
  (keeps_processBlock ok).within (fun _ => within) izar

/-- From Izar, a slot keeps every effective balance at most its validator's stored maximum. -/
theorem effectiveBalance_le_maxEffectiveBalance_advanceSlot {f : Fork}
    {s t : BeaconState preset f} (izar : .izar ≤ f)
    (ok : advanceSlot config checks s = .ok t)
    (within : ∀ v ∈ s.validators.data, v.effectiveBalance ≤ v.maxEffectiveBalance) :
    ∀ v ∈ t.validators.data, v.effectiveBalance ≤ v.maxEffectiveBalance :=
  (keeps_advanceSlot izar ok).within (fun _ => within) izar

/-- From Izar, a slot across forks keeps the fork and the bound on every stored maximum. -/
theorem maxEffectiveBalance_le_izar_advanceSlotAcross {s t : ForkedBeaconState preset}
    (izar : .izar ≤ s.fork) (ok : advanceSlotAcross config checks s = .ok t)
    (stored : ∀ v ∈ s.state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    t.fork = s.fork ∧
      ∀ v ∈ t.state.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR := by
  obtain ⟨_, slottedOk, rfl⟩ := advanceSlotAcross_of_izar izar ok
  exact ⟨rfl, (keeps_advanceSlot izar slottedOk).bounded stored⟩

/-- The upgrade into Izar stores every maximum at most `MAX_EFFECTIVE_BALANCE_IZAR`.

It reads the effective balances at Heze, each at most Electra's cap, which `order` bounds. -/
theorem maxEffectiveBalance_le_izar_upgradeNext {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}} (caps : CapOrder preset)
    (izar : .izar ≤ t.val.fork)
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (capped : EffectiveBalancesCapped s.state) (ok : upgradeNext config checks s = .ok t) :
    ∀ v ∈ t.val.state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR := by
  -- Only the upgrade from Heze reaches Izar, and it reaches PQ.
  have pq : Fork.pq ≤ t.val.fork := by
    by_cases early : s.fork < .izar
    · rw [(upgradeNext_eq_pq_of_crossing ok early izar).2]
      exact Nat.le_refl _
    · exact absurd ok (upgradeNext_ne_ok_of_izar (Nat.le_of_not_lt early))
  obtain ⟨state, upgraded, rfl, reached, upgradedOk⟩ := upgradeNext_toPq ok pq
  rw [reached]
  -- At Heze each effective balance is at most its bound, so at most Electra's cap.
  have heze : capMaxAt preset .hegota = preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
    simp only [capMaxAt, show ¬Fork.izar ≤ Fork.hegota by decide,
      show Fork.pectra ≤ Fork.hegota by decide, ↓reduceIte]
  exact upgradeToIzar1880_capsBounded caps.compounding order (fun v member =>
    UInt64.le_trans (capped v member)
      (UInt64.le_trans (heze ▸ capBoundAt_le_capMaxAt caps .hegota v) order)) upgradedOk

end EthLib.Consensus
