module

public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.EpochUpdates
public import EthLib.Consensus.Proofs.Transition.EpochPending
public import EthLib.Consensus.Proofs.Transition.IzarCapAtDeposit
public import EthLib.Consensus.Proofs.Transition.IzarCapAtSweep
public import EthLib.Consensus.Proofs.Transition.IzarCapAtUpgrade
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Proofs.Transition.ActiveKept
import all EthLib.Consensus.Proofs.Transition.IzarCapAtUpgrade

/-!
# Proofs: from Izar, every stored maximum stays at most `MAX_EFFECTIVE_BALANCE_IZAR`

A block, an epoch, a slot and the upgrade into Izar each keep that bound on every validator.

Only deposits, sweep threshold requests and the upgrade write a stored maximum.

The bound is on the stored maximum alone, not on the effective balance.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

namespace StoredBound

variable {p : Gwei → Prop}

/-- Every stored maximum of the registry has the property `p`, such as a bound. -/
private abbrev Bounded (p : Gwei → Prop) (state : BeaconState preset fork) : Prop :=
  ∀ v ∈ state.validators.data, p v.maxEffectiveBalance

/-- A step that keeps `p` on every stored maximum. -/
private def Keeps (p : Gwei → Prop) (state after : BeaconState preset fork) : Prop :=
  Bounded p state → Bounded p after

private theorem Keeps.refl (state : BeaconState preset fork) : Keeps p state state := id

private theorem Keeps.trans {first second third : BeaconState preset fork}
    (one : Keeps p first second) (two : Keeps p second third) : Keeps p first third :=
  two ∘ one

/-- Equal validator arrays keep the bound. -/
private theorem Keeps.of_data
    (same : after.validators.data = state.validators.data := by rfl) : Keeps p state after :=
  fun held => by
    rw [Bounded, same]
    exact held

/-- A fold of steps that each keep the bound keeps it. -/
private theorem Keeps.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s x s', step s x = .ok s' → Keeps p s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : Keeps p state after :=
  foldlM_ok_invariant (Keeps p state) (fun _ _ _ before ok => before.trans (keeps _ _ _ ok))
    (Keeps.refl state) computed

/-- Putting a validator whose stored maximum meets the bound keeps it. -/
private theorem Keeps.put {index : Nat} (inside : index < state.validators.data.size)
    {validator : Validator}
    (own : p validator.maxEffectiveBalance) :
    Keeps p state (state.putValidator index inside validator) := by
  intro held v member
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set member with old | rfl
  · exact held v old
  · exact own

/-- A write that keeps the stored maximum of the validator it replaces keeps the bound. -/
private theorem Keeps.setValidatorAt {index : Nat} {validator old : Validator}
    (found : getValidatorAt state index = .ok old)
    (set : state.setValidatorAt index validator = .ok after)
    (cap : validator.maxEffectiveBalance = old.maxEffectiveBalance) :
    Keeps p state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro held
  exact Keeps.put inside (cap ▸ held old (mem_of_getValidatorAt found)) held

private theorem Keeps.setValidator {index : ValidatorIndex} {validator old : Validator}
    (found : getValidator state index = .ok old)
    (set : state.setValidator index validator = .ok after)
    (cap : validator.maxEffectiveBalance = old.maxEffectiveBalance) :
    Keeps p state after :=
  Keeps.setValidatorAt (by rwa [← getValidator_eq_getValidatorAt])
    (by rwa [← setValidator_eq_setValidatorAt]) cap

/-- Every validator that a deposit adds at the fork stores a maximum with the property `p`. -/
private def Fresh (preset : Preset) (fork : Base.Fork) (p : Gwei → Prop) : Prop :=
  ∀ (pubkey : Cryptography.Bls.BLSPubkey) (credentials : Bytes32) (amount : Gwei)
    (xmssPubkey : XMSSPubkey) (vrfRoot : VRFRoot),
    p (getValidatorFromDeposit preset fork pubkey credentials amount xmssPubkey
      vrfRoot).maxEffectiveBalance

/-- Every value that a sweep threshold request accepts has the property `p`. -/
private def Accepts (preset : Preset) (p : Gwei → Prop) : Prop :=
  ∀ threshold : Gwei, preset.MIN_ACTIVATION_BALANCE ≤ threshold →
    threshold ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR → p threshold

/-- The validator of a deposit stores at most the cap: from Izar by its checks, before as 0. -/
private theorem fresh_le_izar :
    Fresh preset fork (· ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) := by
  intro _ _ _ _ _
  by_cases izar : Fork.izar ≤ fork
  · exact getValidatorFromDeposit_maxEffectiveBalance_le_izar izar
  · simp only [getValidatorFromDeposit, izar, ↓reduceIte]
    exact UInt64.zero_le

/-- From Izar the validator of a deposit stores at least the minimum.

A request outside the range falls back to the cap, so the cap must be at least the minimum. -/
private theorem fresh_min_le (izar : .izar ≤ fork)
    (low : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    Fresh preset fork (preset.MIN_ACTIVATION_BALANCE ≤ ·) := by
  intro _ credentials _ _ _
  simp only [getValidatorFromDeposit, izar, ↓reduceIte]
  rcases depositCap_cases (preset := preset) (credentials := credentials) with
    ⟨-, fallback⟩ | ⟨atLeast, -, exact⟩
  · rw [fallback]
    exact low
  · exact UInt64.le_iff_toNat_le.mpr (exact ▸ atLeast)

private theorem accepts_le_izar : Accepts preset (· ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :=
  fun _ _ high => high

private theorem accepts_min_le : Accepts preset (preset.MIN_ACTIVATION_BALANCE ≤ ·) :=
  fun _ low _ => low

/-- Appending the validator of a deposit keeps the bound. -/
private theorem Keeps.push (fresh : Fresh preset fork p) {pubkey : Cryptography.Bls.BLSPubkey}
    {credentials : Bytes32} {amount : Gwei} {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    (added : after.validators.data = state.validators.data.push
      (getValidatorFromDeposit preset fork pubkey credentials amount xmssPubkey vrfRoot)) :
    Keeps p state after := by
  intro held v member
  rw [added] at member
  rcases Array.mem_push.mp member with old | rfl
  · exact held v old
  · exact fresh _ _ _ _ _

/-! ## The steps of a block -/

private theorem keeps_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : Keeps p state after :=
  Keeps.of_data (congrArg (·.data) (increaseBalance_validators computed))

private theorem keeps_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : Keeps p state after :=
  Keeps.of_data (congrArg (·.data) (decreaseBalance_validators computed))

private theorem keeps_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) : Keeps p state after := by
  obtain ⟨old, read, unchanged | ⟨-, queued, exitEpoch, withdrawable, queue, -, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · rw [unchanged.2]
    exact Keeps.refl _
  · have same := (exitQueue_validators queue).1
    have found : getValidator queued index = .ok old :=
      (getValidator_of_validators_eq same index).trans read
    exact (Keeps.of_data (congrArg (·.data) same) : Keeps p state queued).trans
      (Keeps.setValidator found set rfl)

private theorem keeps_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    Keeps p state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  refine (keeps_initiateValidatorExit run.exitedOk).trans <|
    (Keeps.setValidator
      (validator := { run.validator with slashed := true, withdrawableEpoch := _ })
      run.validatorOk run.markedOk rfl).trans <|
    (Keeps.of_data :
      Keeps p run.marked { run.marked with slashings := run.slashings }).trans <|
    (keeps_decreaseBalance run.loweredOk).trans <|
    (keeps_increaseBalance run.raisedOk).trans <|
    (keeps_increaseBalance run.lastOk).trans ?_
  rw [done, run.result_writes]
  exact Keeps.refl _

private theorem keeps_processProposerSlashing {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    Keeps p state after :=
  keeps_slashValidator (slashValidator_of_processProposerSlashing computed)

private theorem keeps_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    Keeps p state after :=
  foldlM_slashIfSlashable_rel (Keeps p) Keeps.refl .trans
    (fun _ _ slashed => keeps_slashValidator slashed)
    (foldlM_slashIfSlashable_of_processAttesterSlashing computed)

private theorem keeps_requestPartialWithdrawal {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    Keeps p state after := by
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
    Keeps p state after :=
  keeps_initiateValidatorExit (liftAccessor_ok.mp computed)

/-- A withdrawal request keeps the bound. -/
private theorem keeps_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    Keeps p state after := by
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
    Keeps p state after := by
  obtain ⟨_, _, rfl⟩ := processDepositRequest_fields computed
  exact Keeps.of_data

private theorem keeps_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    Keeps p state after := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, source, _, _, accepted, queued⟩
  · exact Keeps.refl _
  · rcases switchToCompoundingValidator_run_or_credentials switched with
        ⟨run, rfl⟩ | ⟨rv, rc, rRead, rWrite⟩
    case inr => exact Keeps.setValidator rRead rWrite rfl
    obtain ⟨_, queued⟩ := queueExcessActiveBalance_writes run.queuedOk
    have queuedStep : Keeps p run.switched run.queued := by
      rw [queued]
      exact Keeps.of_data
    exact (Keeps.setValidator run.validatorOk run.switchedOk rfl).trans queuedStep
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    exact (Keeps.of_data : Keeps p state run.churn.result.1).trans <|
      (Keeps.setValidator (state := run.churn.result.1) (old := source)
        (getValidator_eq_ok_iff.mpr (by exact accepted.sourceAt)) run.writtenOk
        rfl).trans Keeps.of_data

private theorem keeps_processBuilderDepositRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    Keeps p state after := by
  obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders computed
  exact Keeps.of_data

private theorem keeps_processBuilderExitRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    Keeps p state after := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, _, _, _, _, exited⟩
  · exact Keeps.refl _
  · simp only [initiateBuilderExit, bind_ok_iff] at exited
    obtain ⟨_, _, _, _, set⟩ := exited
    obtain ⟨_, rfl⟩ := setBuilder_ok set
    exact Keeps.of_data

/-- From Izar, a voluntary exit request keeps the bound. -/
private theorem keeps_processVoluntaryExitRequest {pq : .izar ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    Keeps p state after := by
  unfold processVoluntaryExitRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact Keeps.refl _)
    | exact keeps_liftInitiateValidatorExit computed

/-- From Izar, a sweep threshold request keeps the bound.

It writes at most one stored maximum, and its checks bound the value it writes. -/
private theorem keeps_processSetSweepThresholdRequest (accepts : Accepts preset p)
    {pq : .izar ≤ fork} {request : SetSweepThresholdRequest}
    (computed : processSetSweepThresholdRequest state pq request = .ok after) :
    Keeps p state after := by
  rcases IzarCapAtSweep.eq_or_accepted_of_request computed with
    rfl | ⟨position, -, -, -, low, high, rfl⟩
  · exact Keeps.refl _
  · exact Keeps.put position.isLt (accepts _ low high)

private theorem keeps_processValidatorPqRegistrationRequest
    {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after) :
    Keeps p state after := by
  unfold processValidatorPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact Keeps.of_data)

private theorem keeps_processBuilderPqRegistrationRequest {heze : .hegota ≤ fork ∧ fork < .izar}
    {request : BuilderPQRegistrationRequest}
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after) :
    Keeps p state after := by
  unfold processBuilderPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact Keeps.of_data)

private theorem keeps_processParentRequests (accepts : Accepts preset p)
    {gloas : .glamsterdam ≤ fork}
    {requests : ExecutionRequests preset fork}
    (computed : processParentRequests config checks state gloas requests = .ok after) :
    Keeps p state after := by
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
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, exitedOk, thresholdsOk⟩ := computed
    exact (Keeps.foldlM (fun _ _ _ ok => keeps_processVoluntaryExitRequest ok)
      exitedOk).trans
      (Keeps.foldlM (fun _ _ _ ok => keeps_processSetSweepThresholdRequest accepts ok)
        thresholdsOk)
  · unfold processParentPqRegistrations at computed
    split at computed
    · simp only [bind_ok_iff, ← Array.foldlM_toList] at computed
      obtain ⟨_, validatorsOk, buildersOk⟩ := computed
      exact (Keeps.foldlM (fun _ _ _ ok => keeps_processValidatorPqRegistrationRequest ok)
        validatorsOk).trans
        (Keeps.foldlM (fun _ _ _ ok => keeps_processBuilderPqRegistrationRequest ok)
          buildersOk)
    · cases computed
      exact Keeps.refl _

/-- The parent execution payload keeps the bound. -/
private theorem keeps_processParentExecutionPayload (accepts : Accepts preset p)
    {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    Keeps p state after := by
  rcases processParentExecutionPayload_cases computed with rfl | applied
  · exact Keeps.refl _
  obtain ⟨settled, _, _, paid, ran, -, rfl⟩ := applyParentExecutionPayload_writes applied
  have settledStep : Keeps p state settled := by
    rw [settleParentPayment_eq paid]
    exact Keeps.of_data
  exact settledStep.trans ((keeps_processParentRequests accepts ran).trans Keeps.of_data)

/-- The block header keeps the bound. -/
private theorem keeps_processBlockHeader {block : BeaconBlock preset fork}
    (computed : processBlockHeader state block = .ok after) : Keeps p state after := by
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq computed
  exact Keeps.of_data

/-- The RANDAO mix keeps the bound. -/
private theorem keeps_processRandao {body : BeaconBlockBody preset fork}
    (computed : processRandao config checks state body = .ok after) : Keeps p state after := by
  obtain ⟨_, rfl⟩ := processRandao_eq computed
  exact Keeps.of_data

/-- The Eth1 data vote keeps the bound. -/
private theorem keeps_processEth1Data {before : fork < .hegota}
    {body : BeaconBlockBody preset fork}
    (computed : processEth1Data before state body = .ok after) : Keeps p state after := by
  obtain ⟨_, _, rest⟩ := processEth1Data_eq computed
  rw [← rest]
  exact Keeps.of_data

private theorem keeps_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    Keeps p state after :=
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

/-- A voluntary exit keeps the bound. -/
private theorem keeps_processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    Keeps p state after :=
  keeps_initiateValidatorExit (processVoluntaryExit_initiates computed)

/-- A BLS credential change keeps the bound. -/
private theorem keeps_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    Keeps p state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok computed
  exact Keeps.setValidator run.validatorOk run.nextOk rfl

private theorem keeps_addValidatorToRegistry (fresh : Fresh preset fork p)
    {pubkey : Cryptography.Bls.BLSPubkey}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount xmssPubkey vrfRoot
      = .ok after) :
    Keeps p state after :=
  Keeps.push fresh (addValidatorToRegistry_validators_eq_push computed)

/-- A deposit keeps the bound. -/
private theorem keeps_processDeposit (fresh : fork < .hegota → Fresh preset fork p)
    {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    Keeps p state after := by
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
        exact (keeps_addValidatorToRegistry (fresh before) added).trans Keeps.of_data
      · cases applied
        exact Keeps.refl _
    · obtain ⟨_, rfl⟩ := addPendingDeposit_eq (liftAccessor_ok.mp applied)
      exact Keeps.of_data
  · rcases applyPendingDeposit_cases applied with rfl | ⟨_, raised⟩ |
      ⟨-, _, added, rfl | ⟨_, _, _, pq, -⟩⟩
    · exact Keeps.refl _
    · exact keeps_increaseBalance raised
    · exact keeps_addValidatorToRegistry (fresh before) added
    -- The exit at once of a legacy deposit's validator is a PQ step; this deposit is Electra's.
    · exact absurd pq (Nat.not_le_of_lt (Nat.lt_trans before (by decide)))

/-- The execution requests of a block keep the bound. -/
private theorem keeps_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    Keeps p state after := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, depositsOk, _, withdrawalsOk, consolidationsOk⟩ := computed
  exact (Keeps.foldlM (fun _ _ _ ok => keeps_processDepositRequest ok) depositsOk).trans <|
    (Keeps.foldlM (fun _ _ _ ok => keeps_processWithdrawalRequest ok)
      withdrawalsOk).trans <|
    Keeps.foldlM (fun _ _ _ ok => keeps_processConsolidationRequest ok) consolidationsOk

private theorem keeps_processOperations (fresh : fork < .hegota → Fresh preset fork p)
    {body : BeaconBlockBody preset fork}
    {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    Keeps p state after := by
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
  have changes : Keeps p exited changed := by
    unfold processBlsToExecutionChanges at changesOk
    split at changesOk
    · rw [← Array.foldlM_toList] at changesOk
      exact Keeps.foldlM (fun _ _ _ ok => keeps_processBlsToExecutionChange ok) changesOk
    · simp only [pure, Except.pure, Except.ok.injEq] at changesOk
      exact changesOk ▸ Keeps.refl _
  have requests : Keeps p changed after := by
    split at requestsOk
    · exact keeps_processExecutionRequests requestsOk
    · simp only [pure, Except.pure, Except.ok.injEq] at requestsOk
      exact requestsOk ▸ Keeps.refl _
  exact (Keeps.foldlM (fun _ _ _ ok => keeps_processProposerSlashing ok)
    proposersOk).trans <|
    (Keeps.foldlM (fun _ _ _ ok => keeps_processAttesterSlashing ok) attestersOk).trans <|
    (Keeps.foldlM (fun _ _ _ ok => keeps_processAttestation ok) attestedOk).trans <|
    (Keeps.foldlM (fun _ _ _ ok => keeps_processDeposit fresh ok) depositedOk).trans <|
    (Keeps.foldlM (fun _ _ _ ok => keeps_processVoluntaryExit ok) exitsOk).trans <|
    changes.trans requests

/-- The execution payload of a block keeps the bound. -/
private theorem keeps_processBlockExecution {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    Keeps p state after :=
  processBlockExecution_of_writes (Keeps p) (Keeps.refl _) (fun one two => one.trans two)
    (fun withdrawn => processWithdrawals_of (Keeps p) (Keeps.refl _)
      (fun _ applied => applyExpectedWithdrawals_of (Keeps p) Keeps.refl
        (fun one two => one.trans two)
        (fun ok => by
          obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases ok
          · exact Keeps.of_data
          · exact keeps_decreaseBalance lowered)
        (fun _ validators => Keeps.of_data (congrArg (·.data) validators)) applied) withdrawn)
    (fun _ _ => Keeps.of_data) computed

/-- A block keeps the bound. -/
private theorem keeps_processBlock (accepts : Accepts preset p)
    (fresh : fork < .hegota → Fresh preset fork p) {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    Keeps p state after := by
  obtain ⟨_, last, started, operatedOk, -, synced⟩ := processBlock_operationsInput computed
  have head := started.step_of (Keeps p) Keeps.refl (fun one two => one.trans two)
    (fun _ ok => keeps_processParentExecutionPayload accepts ok)
    (fun ok => keeps_processBlockHeader ok) (fun _ ok => keeps_processBlockExecution ok)
    (fun ok => keeps_processRandao ok) (fun _ ok => keeps_processEth1Data ok)
  have tail : Keeps p last after := by
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact Keeps.of_data
    · cases synced
      exact Keeps.refl _
  exact head.trans <| (keeps_processOperations fresh operatedOk).trans tail

/-! ## The stages of an epoch -/

/-- From Electra, the registry updates keep the bound: they write only the epochs of a validator.
-/
private theorem keeps_processRegistryUpdates (electra : .pectra ≤ fork)
    (computed : processRegistryUpdates config state = .ok after) : Keeps p state after := by
  intro stored
  refine processRegistryUpdates_invariant_of_electra electra (Bounded p) ?_ stored computed
  intro _ _ current index next held step
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨validator, found, step⟩ := step
  have own := held validator (Array.mem_of_getElem? (getValidatorAt_eq_ok_iff.mp found))
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, written⟩ := step
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok written
    exact Keeps.put inside own held
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, exited⟩ := step
    exact keeps_initiateValidatorExit exited held
  split at step
  · rw [liftAccessor_ok] at step
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok step
    exact Keeps.put inside own held
  · simp only [pure, Except.pure, Except.ok.injEq] at step
    exact step ▸ held

/-- From Electra, the pending deposits keep the bound.

A deposit adds at most one validator, whose stored maximum meets the bound. -/
private theorem keeps_processPendingDeposits (fresh : Fresh preset fork p)
    {electra : .pectra ≤ fork}
    (computed : processPendingDepositsAtFork config checks state electra = .ok after) :
    Keeps p state after := by
  intro stored
  unfold processPendingDepositsAtFork at computed
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  exact (foldlM_ok_invariant (Bounded p)
    (fun _ deposit _ held applied => by
      rcases applyPendingDeposit_cases applied with rfl | ⟨_, raised⟩ |
        ⟨_, added, addedOk, rfl | ⟨_, _, _, -, position, read, -, written⟩⟩
      · exact held
      · exact Keeps.of_data (congrArg (·.data) (increaseBalance_validators raised)) held
      · exact Keeps.push fresh (addValidatorToRegistry_validators_eq_push addedOk) held
      -- An exit at once writes only the exit fields of the validator added.
      · rw [Bounded, (exitAtOnce_spec addedOk position read written).1]
        intro v member
        rcases Array.mem_push.mp member with old | rfl
        · exact held v old
        · exact fresh (validatorDepositRecordPubkey fork deposit.pubkey
            deposit.withdrawalCredentials) deposit.withdrawalCredentials deposit.amount
            (depositRecordKeys fork deposit).1 (depositRecordKeys fork deposit).2)
    stored run.applies :)

/-- From PQ, the pending consolidations keep each record but its effective balance. -/
private theorem keeps_processPendingConsolidations {electra : .pectra ≤ fork}
    (computed : processPendingConsolidations state electra = .ok after) : Keeps p state after := by
  have kept := (processPendingConsolidations_kept computed).1
  intro held w member
  obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
  obtain ⟨v, read⟩ : ∃ v, state.validators.data[i]? = some v :=
    ⟨_, Array.getElem?_eq_getElem (kept.size_eq ▸ inside)⟩
  obtain ⟨w, found, same⟩ := kept.lookup read
  rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at found
  subst found
  have cap := congrArg Validator.maxEffectiveBalance same
  exact cap ▸ held v (Array.mem_of_getElem? read)

/-- From Izar, each stage of an epoch keeps the bound. -/
private theorem keeps_epochStage (izar : .izar ≤ fork) (fresh : Fresh preset fork p)
    {k : EpochStage}
    (computed : EpochStage.action config checks k state = .ok after) : Keeps p state after := by
  have edge := EpochStage.action_cases.mp computed
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) izar
  by_cases other : k ≠ .registry ∧ k ≠ .pendingDeposits ∧ k ≠ .effectiveBalances ∧
      (.pq ≤ fork → k ≠ .pendingConsolidations)
  · intro held
    rw [Bounded, edge.validators_eq other]
    exact held
  cases k
  case registry => exact keeps_processRegistryUpdates electra edge
  case pendingDeposits =>
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact keeps_processPendingDeposits fresh edge
  case effectiveBalances =>
    exact fun held => processEffectiveBalanceUpdates_keeps izar
      (fun v => p v.maxEffectiveBalance) (fun _ _ _ held => held) held edge
  case pendingConsolidations =>
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact keeps_processPendingConsolidations edge
  all_goals exact absurd ⟨nofun, nofun, nofun, fun _ => nofun⟩ other

/-- From Izar, an epoch keeps the bound. -/
private theorem keeps_processEpoch (izar : .izar ≤ fork) (fresh : Fresh preset fork p)
    (computed : processEpoch config checks state = .ok after) : Keeps p state after :=
  (processEpoch_trace computed).transport (Keeps p) Keeps.refl (fun one two => one.trans two)
    fun _ _ _ _ step => keeps_epochStage izar fresh step

/-- From Izar, a slot keeps the bound: the caching of the slot keeps the registry. -/
private theorem keeps_advanceSlot (izar : .izar ≤ fork) (fresh : Fresh preset fork p)
    (computed : advanceSlot config checks state = .ok after) : Keeps p state after := by
  simp only [advanceSlot, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨next, -, slotted, slottedOk, epoched, epochedOk, rfl⟩ := computed
  -- The caching of the slot writes roots, the header and availability bits, not the registry.
  have cached : slotted.validators = state.validators := by
    obtain ⟨_, rfl⟩ := processSlot_ok slottedOk
    rfl
  have epochStep : Keeps p slotted epoched := by
    unfold epochIfLast at epochedOk
    split at epochedOk
    · exact keeps_processEpoch izar fresh epochedOk
    · simp only [pure, Except.pure, Except.ok.injEq] at epochedOk
      exact epochedOk ▸ Keeps.refl _
  intro held
  have heldSlotted : Bounded p slotted := by
    rw [Bounded, cached]
    exact held
  exact epochStep heldSlotted

/-! ## Upgrades -/

/-- No upgrade starts at Izar or later: the next fork of PQ is not specified. -/
private theorem upgradeNext_ne_ok_of_izar {s : ForkedBeaconState preset}
    (izar : .izar ≤ s.fork) {t : {t : ForkedBeaconState preset // s.fork < t.fork}} :
    upgradeNext config checks s ≠ .ok t := by
  obtain ⟨fork, state⟩ := s
  dsimp only at izar
  cases fork <;> first
    | exact absurd izar (by decide)
    | simp [upgradeNext, throw, throwThe, MonadExceptOf.throw]

/-- An upgrade into Izar or later starts at Heze and reaches PQ, through `upgradeToIzar1880`. -/
private theorem upgradeNext_into_izar {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}}
    (izar : .izar ≤ t.val.fork) (ok : upgradeNext config checks s = .ok t) :
    ∃ (state : BeaconState preset .hegota) (upgraded : BeaconState preset .pq),
      s = ⟨.hegota, state⟩ ∧ t.val = ⟨.pq, upgraded⟩ ∧
        upgradeToIzar1880 config state = .ok upgraded := by
  apply upgradeNext_toPq ok
  by_cases early : s.fork < .izar
  · rw [(upgradeNext_eq_pq_of_crossing ok early izar).2]
    exact Nat.le_refl _
  · exact absurd ok (upgradeNext_ne_ok_of_izar (Nat.le_of_not_lt early))

end StoredBound

open StoredBound

/-- From Izar, a block keeps every stored maximum at most `MAX_EFFECTIVE_BALANCE_IZAR`. -/
theorem maxEffectiveBalance_le_izar_processBlock {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f} (izar : .izar ≤ f)
    (ok : processBlock config checks engine s block = .ok t)
    (stored : ∀ v ∈ s.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    ∀ v ∈ t.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR :=
  -- Every block keeps the bound; before Izar no stored maximum is above it either.
  have _ := izar
  keeps_processBlock accepts_le_izar (fun _ => fresh_le_izar) ok stored

/-- From Izar, an epoch keeps every stored maximum at most `MAX_EFFECTIVE_BALANCE_IZAR`. -/
theorem maxEffectiveBalance_le_izar_processEpoch {f : Fork} {s t : BeaconState preset f}
    (izar : .izar ≤ f) (ok : processEpoch config checks s = .ok t)
    (stored : ∀ v ∈ s.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    ∀ v ∈ t.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR :=
  keeps_processEpoch izar fresh_le_izar ok stored

/-- From Izar, a slot keeps every stored maximum at most `MAX_EFFECTIVE_BALANCE_IZAR`. -/
theorem maxEffectiveBalance_le_izar_advanceSlot {f : Fork} {s t : BeaconState preset f}
    (izar : .izar ≤ f) (ok : advanceSlot config checks s = .ok t)
    (stored : ∀ v ∈ s.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    ∀ v ∈ t.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR :=
  keeps_advanceSlot izar fresh_le_izar ok stored

/-- From Izar, a slot across forks is a slot: no upgrade comes after Izar. -/
theorem maxEffectiveBalance_le_izar_advanceSlotAcross {s t : ForkedBeaconState preset}
    (izar : .izar ≤ s.fork) (ok : advanceSlotAcross config checks s = .ok t)
    (stored : ∀ v ∈ s.state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
    t.fork = s.fork ∧
      ∀ v ∈ t.state.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR := by
  simp only [advanceSlotAcross, bind_ok_iff] at ok
  obtain ⟨slotted, slottedOk, upgraded⟩ := ok
  rw [processUpgrades] at upgraded
  split at upgraded
  · obtain ⟨next, nextOk, -⟩ := bind_ok_iff.mp upgraded
    exact absurd nextOk (upgradeNext_ne_ok_of_izar (s := ⟨s.fork, slotted⟩) izar)
  · simp only [pure, Except.pure, Except.ok.injEq] at upgraded
    subst upgraded
    exact ⟨rfl, keeps_advanceSlot izar fresh_le_izar slottedOk stored⟩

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
  obtain ⟨state, upgraded, rfl, reached, upgradedOk⟩ := upgradeNext_into_izar izar ok
  rw [reached]
  -- At Heze each effective balance is at most its bound, so at most Electra's cap.
  have heze : capMaxAt preset .hegota = preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
    simp only [capMaxAt, show ¬Fork.izar ≤ Fork.hegota by decide,
      show Fork.pectra ≤ Fork.hegota by decide, ↓reduceIte]
  exact upgradeToIzar1880_capsBounded caps.compounding order (fun v member =>
    UInt64.le_trans (capped v member)
      (UInt64.le_trans (heze ▸ capBoundAt_le_capMaxAt caps .hegota v) order)) upgradedOk

/-! ## The minimum

From Izar every stored maximum is also at least `MIN_ACTIVATION_BALANCE`. -/

/-- From Izar, a block keeps every stored maximum at least `MIN_ACTIVATION_BALANCE`.

Its sweep threshold requests reject smaller values, and it adds no validator from Izar. -/
theorem min_le_maxEffectiveBalance_processBlock {f : Fork} {s t : BeaconState preset f}
    {engine : ExecutionEngine preset f} {block : BeaconBlock preset f} (izar : .izar ≤ f)
    (ok : processBlock config checks engine s block = .ok t)
    (stored : ∀ v ∈ s.validators.data, preset.MIN_ACTIVATION_BALANCE ≤ v.maxEffectiveBalance) :
    ∀ v ∈ t.validators.data, preset.MIN_ACTIVATION_BALANCE ≤ v.maxEffectiveBalance :=
  -- A deposit of the block body runs only before Heze.
  keeps_processBlock accepts_min_le
    (fun early => absurd (Nat.lt_of_lt_of_le early (by decide)) (Nat.not_lt_of_ge izar)) ok
    stored

/-- From Izar, an epoch keeps every stored maximum at least `MIN_ACTIVATION_BALANCE`.

A deposit request outside the range falls back to the cap.

So the cap must be at least the minimum (`low`). -/
theorem min_le_maxEffectiveBalance_processEpoch {f : Fork} {s t : BeaconState preset f}
    (izar : .izar ≤ f)
    (low : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (ok : processEpoch config checks s = .ok t)
    (stored : ∀ v ∈ s.validators.data, preset.MIN_ACTIVATION_BALANCE ≤ v.maxEffectiveBalance) :
    ∀ v ∈ t.validators.data, preset.MIN_ACTIVATION_BALANCE ≤ v.maxEffectiveBalance :=
  keeps_processEpoch izar (fresh_min_le izar low) ok stored

/-- From Izar, a slot keeps every stored maximum at least `MIN_ACTIVATION_BALANCE`. -/
theorem min_le_maxEffectiveBalance_advanceSlot {f : Fork} {s t : BeaconState preset f}
    (izar : .izar ≤ f)
    (low : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (ok : advanceSlot config checks s = .ok t)
    (stored : ∀ v ∈ s.validators.data, preset.MIN_ACTIVATION_BALANCE ≤ v.maxEffectiveBalance) :
    ∀ v ∈ t.validators.data, preset.MIN_ACTIVATION_BALANCE ≤ v.maxEffectiveBalance :=
  keeps_advanceSlot izar (fresh_min_le izar low) ok stored

/-- From Izar, a slot across forks keeps every stored maximum at least `MIN_ACTIVATION_BALANCE`.

No upgrade comes after Izar, so the fork stays. -/
theorem min_le_maxEffectiveBalance_advanceSlotAcross {s t : ForkedBeaconState preset}
    (izar : .izar ≤ s.fork)
    (low : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (ok : advanceSlotAcross config checks s = .ok t)
    (stored : ∀ v ∈ s.state.validators.data,
      preset.MIN_ACTIVATION_BALANCE ≤ v.maxEffectiveBalance) :
    t.fork = s.fork ∧
      ∀ v ∈ t.state.validators.data, preset.MIN_ACTIVATION_BALANCE ≤ v.maxEffectiveBalance := by
  simp only [advanceSlotAcross, bind_ok_iff] at ok
  obtain ⟨slotted, slottedOk, upgraded⟩ := ok
  rw [processUpgrades] at upgraded
  split at upgraded
  · obtain ⟨next, nextOk, -⟩ := bind_ok_iff.mp upgraded
    exact absurd nextOk (upgradeNext_ne_ok_of_izar (s := ⟨s.fork, slotted⟩) izar)
  · simp only [pure, Except.pure, Except.ok.injEq] at upgraded
    subst upgraded
    exact ⟨rfl, keeps_advanceSlot izar (fresh_min_le izar low) slottedOk stored⟩

/-- The upgrade into Izar stores every maximum at least `MIN_ACTIVATION_BALANCE`.

A validator keeps its Heze maximum, the minimum or Electra's cap.

Or it takes a registered threshold raised to at least the minimum.

The caps must be ordered (`caps`). -/
theorem min_le_maxEffectiveBalance_upgradeNext {s : ForkedBeaconState preset}
    {t : {t : ForkedBeaconState preset // s.fork < t.fork}} (caps : CapOrder preset)
    (izar : .izar ≤ t.val.fork) (ok : upgradeNext config checks s = .ok t) :
    ∀ v ∈ t.val.state.validators.data, preset.MIN_ACTIVATION_BALANCE ≤ v.maxEffectiveBalance := by
  obtain ⟨state, upgraded, rfl, reached, upgradedOk⟩ := upgradeNext_into_izar izar ok
  rw [reached]
  exact upgradeToIzar1880_of_records (preset.MIN_ACTIVATION_BALANCE ≤ ·.maxEffectiveBalance)
    (fun _ _ _ _ same held => same ▸ held) (fun _ _ _ held => held) upgradedOk
    fun _ converted v member => by
      obtain ⟨w, hw, rfl⟩ := Array.mem_map.mp member
      exact upgradeValidatorsToIzar_thresholdsFloored caps.compounding converted w hw

end EthLib.Consensus
