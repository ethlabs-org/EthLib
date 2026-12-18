module

public import EthLib.Consensus.Proofs.Transition.Chain
public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.PayloadInputs
public import EthLib.Consensus.Proofs.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Transition.PqUnqueuedExit
import EthLib.Consensus.Proofs.AttestingSetUpdate
import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts
import EthLib.Consensus.Proofs.Transition.SetsKeptBlock

/-!
# Proofs: activity up to the current epoch plus `MAX_SEED_LOOKAHEAD` stays fixed along a chain

The state transition sets an activation or an exit epoch only after a bound.

That bound is the current epoch plus `MAX_SEED_LOOKAHEAD`.

So each step of a chain keeps which validators are active in each epoch up to that bound.

That holds at every fork, for slots, epochs, blocks and upgrades.

So along a run of steps, the active sets stay fixed in each epoch up to the bound of its start.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-! ## Steps that keep activity

A validator is active in an epoch from its activation epoch, up to its exit epoch. -/

/-- A step that never shrinks the registry.

It keeps the slot and activity. -/
def StepKeeps (state after : BeaconState preset fork) : Prop :=
  state.validators.data.size ≤ after.validators.data.size ∧
    ActiveStep state after

theorem StepKeeps.refl (state : BeaconState preset fork) : StepKeeps state state :=
  ⟨Nat.le_refl _, ActiveStep.refl state⟩

theorem StepKeeps.trans {first second third : BeaconState preset fork}
    (one : StepKeeps first second) (two : StepKeeps second third) : StepKeeps first third :=
  ⟨Nat.le_trans one.1 two.1, one.2.trans two.2⟩

private theorem StepKeeps.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s x s', step s x = .ok s' → StepKeeps s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : StepKeeps state after :=
  foldlM_ok_invariant (StepKeeps state) (fun _ _ _ before ok => before.trans (keeps _ _ _ ok))
    (StepKeeps.refl state) computed

private theorem StepKeeps.of_step (grows : state.validators.data.size ≤ after.validators.data.size)
    (step : ActiveStep state after) : StepKeeps state after :=
  ⟨grows, step⟩

/-- A pass over pending consolidations keeps the size of the registry and activity. -/
private theorem StepKeeps.of_pass {consolidations : List PendingConsolidation}
    (kept : PassRegistry consolidations state after) (slot : after.slot = state.slot) :
    StepKeeps state after :=
  ⟨Nat.le_of_eq kept.size_eq.symm, slot,
    fun epoch _ position => kept.isActiveAt_eq epoch position⟩

theorem StepKeeps.of_validators
    (validators : after.validators.data = state.validators.data := by rfl)
    (slot : after.slot = state.slot := by rfl) : StepKeeps state after :=
  ⟨Nat.le_of_eq (congrArg Array.size validators).symm,
    ActiveStep.of_validators validators slot⟩

/-! ## Exits start from activity

From Electra, a step also assigns an exit only to a validator that is already activated. -/

/-- Each exit that a step assigns is of a validator whose activation epoch has come at its start. -/
private def ExitsStart {f g : Fork} (state : BeaconState preset f) (after : BeaconState preset g) :
    Prop :=
  ∀ (i : Nat) (v w : Validator), state.validators.data[i]? = some v →
    after.validators.data[i]? = some w → v.exitEpoch = FAR_FUTURE_EPOCH →
      w.exitEpoch ≠ FAR_FUTURE_EPOCH → v.activationEpoch ≤ getCurrentEpoch state

private theorem ExitsStart.of_data {f g : Fork} {state : BeaconState preset f}
    {after : BeaconState preset g}
    (same : after.validators.data = state.validators.data := by rfl) : ExitsStart state after := by
  intro i v w found read far assigned
  rw [same] at read
  obtain rfl := Option.some.inj (found.symm.trans read)
  exact absurd far assigned

/-- A step that keeps the slot, and activity up to the fixed epoch.

From Electra it also starts exits only of activated validators. -/
private def BlockKeeps (state after : BeaconState preset fork) : Prop :=
  StepKeeps state after ∧ (Fork.pectra ≤ fork → ExitsStart state after)

private theorem BlockKeeps.refl (state : BeaconState preset fork) : BlockKeeps state state :=
  ⟨StepKeeps.refl state, fun _ => ExitsStart.of_data⟩

private theorem BlockKeeps.trans {first second third : BeaconState preset fork}
    (one : BlockKeeps first second) (two : BlockKeeps second third) : BlockKeeps first third := by
  refine ⟨one.1.trans two.1, fun electra i v w found read far assigned => ?_⟩
  have inside : i < second.validators.data.size :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp found).1 one.1.1
  obtain ⟨z, middle⟩ : ∃ z, second.validators.data[i]? = some z :=
    ⟨_, Array.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩⟩
  by_cases still : z.exitEpoch = FAR_FUTURE_EPOCH
  · have activated := two.2 electra i z w middle read still assigned
    have epoch : getCurrentEpoch second = getCurrentEpoch first := by
      simp only [getCurrentEpoch, one.1.2.1]
    rw [epoch] at activated
    by_cases late : getCurrentEpoch first = FAR_FUTURE_EPOCH
    · rw [late]
      exact UInt64.le_iff_toNat_le.mpr (by
        have := v.activationEpoch.toNat_lt
        change _ ≤ 18446744073709551615
        omega)
    · have bound := one.1.2.2 (getCurrentEpoch first) (getCurrentEpoch_le_activityFixedEpoch first)
        i
      have secondActive : isActiveAt second (getCurrentEpoch first) i = true := by
        refine isActiveAt_eq_true_iff.mpr ⟨z, middle, ?_⟩
        simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨activated, ?_⟩
        rw [still, UInt64.lt_iff_toNat_lt]
        have := UInt64.toNat_lt (getCurrentEpoch first)
        have ne : (getCurrentEpoch first).toNat ≠ FAR_FUTURE_EPOCH.toNat := fun eq =>
          late (UInt64.toNat_inj.mp eq)
        change _ < 18446744073709551615
        change _ ≠ 18446744073709551615 at ne
        omega
      rw [bound] at secondActive
      obtain ⟨u, found', active⟩ := isActiveAt_eq_true_iff.mp secondActive
      obtain rfl := Option.some.inj (found.symm.trans found')
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
      exact active.1
  · exact one.2 electra i v z found middle far still

/-- An active validator was activated at or before the epoch. -/
theorem activationLe_of_active {v : Validator} {e : Epoch}
    (active : isActiveValidator v e = true) : v.activationEpoch ≤ e := by
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
  exact active.1

namespace Internal

/-- An active validator's activation is before the far-future epoch. -/
theorem assigned_of_active {v : Validator} {epoch : Epoch}
    (active : isActiveValidator v epoch = true) : v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
  intro far
  have less := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_le_of_lt active.1 active.2)
  rw [far] at less
  have bound := v.exitEpoch.toNat_lt
  change (2 ^ 64 - 1 : Nat) < v.exitEpoch.toNat at less
  omega

end Internal

/-- A slashable validator was activated at or before the epoch. -/
theorem activationLe_of_slashable {v : Validator} {e : Epoch}
    (slashable : isSlashableValidator v e = true) : v.activationEpoch ≤ e := by
  simp only [isSlashableValidator, Bool.and_eq_true, decide_eq_true_eq] at slashable
  exact slashable.1.2

private theorem BlockKeeps.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s x s', step s x = .ok s' → BlockKeeps s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : BlockKeeps state after :=
  foldlM_ok_invariant (BlockKeeps state) (fun _ _ _ before ok => before.trans (keeps _ _ _ ok))
    (BlockKeeps.refl state) computed

private theorem BlockKeeps.of_step (grows : state.validators.data.size ≤ after.validators.data.size)
    (step : ActiveStep state after) (validators : after.validators.data = state.validators.data) :
    BlockKeeps state after :=
  ⟨StepKeeps.of_step grows step, fun _ => ExitsStart.of_data validators⟩

private theorem BlockKeeps.of_validators
    (validators : after.validators.data = state.validators.data := by rfl)
    (slot : after.slot = state.slot := by rfl) : BlockKeeps state after :=
  ⟨StepKeeps.of_validators validators slot, fun _ => ExitsStart.of_data validators⟩

/-! ## Mutators -/

private theorem stepKeeps_setValidatorAt {index : Nat} {validator old : Validator}
    (found : getValidatorAt state index = .ok old)
    (same : ∀ epoch ≤ activityFixedEpoch state,
      isActiveValidator validator epoch = isActiveValidator old epoch)
    (set : state.setValidatorAt index validator = .ok after) : StepKeeps state after :=
  StepKeeps.of_step (Nat.le_of_eq (sameSizes_setValidatorAt set).1.symm)
    (activeStep_setValidatorAt found same set)

theorem stepKeeps_setValidator {index : ValidatorIndex} {validator old : Validator}
    (found : getValidator state index = .ok old)
    (same : ∀ epoch ≤ activityFixedEpoch state,
      isActiveValidator validator epoch = isActiveValidator old epoch)
    (set : state.setValidator index validator = .ok after) : StepKeeps state after :=
  stepKeeps_setValidatorAt (by rwa [← getValidator_eq_getValidatorAt]) same
    (by rwa [← setValidator_eq_setValidatorAt])

private theorem stepKeeps_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : StepKeeps state after :=
  StepKeeps.of_step (frame_increaseBalance computed).registryGrows
    (activeStep_increaseBalance computed)

theorem stepKeeps_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : StepKeeps state after :=
  StepKeeps.of_step (frame_decreaseBalance computed).registryGrows
    (activeStep_decreaseBalance computed)

theorem stepKeeps_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) : StepKeeps state after :=
  -- An exit lands at the first epoch an activation may take or later, by the exit queue.
  --
  -- From Electra, the exit queue of [EIP-7251] gives no epoch before that one.
  --
  -- [EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#specification
  StepKeeps.of_step (frame_initiateValidatorExit computed).registryGrows
    (activeStep_initiateValidatorExit computed)

theorem stepKeeps_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    StepKeeps state after :=
  StepKeeps.of_step (frame_slashValidator computed).registryGrows
    (activeStep_slashValidator computed)

private theorem stepKeeps_addValidatorToRegistry {pubkey : Cryptography.Bls.BLSPubkey}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount xmssPubkey vrfRoot
      = .ok after) :
    StepKeeps state after :=
  -- A new validator has no activation epoch yet, so it is active in no epoch.
  StepKeeps.of_step (by rw [addValidatorToRegistry_validators_eq_push computed]; simp)
    (activeStep_addValidatorToRegistry computed)

/-! ## PQ activation epochs and exits at once

From PQ the registry pass assigns an activation epoch, and only to a validator without one.

From PQ that activation epoch is after the fixed epoch.

A new validator that was never activated may exit at once.

Neither changes activity up to the fixed epoch. -/

/-- A validator with no activation epoch is active in no epoch. -/
private theorem isActiveValidator_of_far {v : Validator}
    (far : v.activationEpoch = FAR_FUTURE_EPOCH) (epoch : Epoch) :
    isActiveValidator v epoch = false := by
  have high := v.exitEpoch.toNat_lt
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  simp only [isActiveValidator, far, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  omega

/-- From PQ, the new validator of a legacy deposit exits at once.

Its exit moves from the far future, but it was never activated, so activity stays. -/
private theorem stepKeeps_exitAtOnce {s a : BeaconState preset fork}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {index : ValidatorIndex} {validator : Validator} {exit withdrawable : Epoch}
    (addedOk : addValidatorToRegistry s pubkey credentials amount xmssPubkey vrfRoot = .ok a)
    (position : index.toNat = s.validators.data.size) (read : getValidator a index = .ok validator)
    (written : a.setValidator index
      { validator with exitEpoch := exit, withdrawableEpoch := withdrawable } = .ok after) :
    StepKeeps a after := by
  have found := getValidator_eq_ok_iff.mp read
  rw [addValidatorToRegistry_validators_eq_push addedOk, position,
    Array.getElem?_push_size, Option.some.injEq] at found
  have far : validator.activationEpoch = FAR_FUTURE_EPOCH := by
    rw [← found]; rfl
  rw [setValidator_eq_setValidatorAt] at written
  rw [getValidator_eq_getValidatorAt] at read
  exact stepKeeps_setValidatorAt read
    (fun epoch _ => by
      have far' : ({ validator with exitEpoch := exit, withdrawableEpoch := withdrawable } :
        Validator).activationEpoch = FAR_FUTURE_EPOCH := far
      rw [isActiveValidator_of_far far', isActiveValidator_of_far far]) written

/-- A pending deposit keeps the slot and activity.

A new validator has no activation epoch, so it is not active. -/
private theorem stepKeeps_applyPendingDeposit {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    StepKeeps state after :=
  applyPendingDeposit_of StepKeeps StepKeeps.refl (fun a b => a.trans b)
    (fun h => stepKeeps_increaseBalance h) (fun h => stepKeeps_addValidatorToRegistry h)
    (fun _ addedOk position read _ written =>
      stepKeeps_exitAtOnce addedOk position read written) computed

private theorem ExitsStart.setValidatorAt {index : Nat} {validator old : Validator}
    (found : getValidatorAt state index = .ok old)
    (starts : old.exitEpoch = FAR_FUTURE_EPOCH → validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      old.activationEpoch ≤ getCurrentEpoch state)
    (set : state.setValidatorAt index validator = .ok after) : ExitsStart state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : state.validators.data[index] = old := by simpa [getValidatorAt, inside] using found
  intro j v w read later far assigned
  by_cases same : j = index
  · subst same
    obtain rfl : v = old := by simpa [Array.getElem?_eq_getElem inside, oldEq] using read.symm
    obtain rfl : w = validator := by
      simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside] using
        later.symm
    exact starts far assigned
  · simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, Ne.symm same, ↓reduceIte] at later
    obtain rfl := Option.some.inj (read.symm.trans later)
    exact absurd far assigned

private theorem blockKeeps_setValidatorAt {index : Nat} {validator old : Validator}
    (found : getValidatorAt state index = .ok old)
    (set : state.setValidatorAt index validator = .ok after)
    (same : ∀ epoch ≤ activityFixedEpoch state,
      isActiveValidator validator epoch = isActiveValidator old epoch)
    (starts : old.exitEpoch = FAR_FUTURE_EPOCH → validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      old.activationEpoch ≤ getCurrentEpoch state) : BlockKeeps state after :=
  ⟨stepKeeps_setValidatorAt found same set, fun _ => ExitsStart.setValidatorAt found starts set⟩

private theorem blockKeeps_setValidator {index : ValidatorIndex} {validator old : Validator}
    (found : getValidator state index = .ok old)
    (set : state.setValidator index validator = .ok after)
    (same : ∀ epoch ≤ activityFixedEpoch state,
      isActiveValidator validator epoch = isActiveValidator old epoch)
    (starts : old.exitEpoch = FAR_FUTURE_EPOCH → validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      old.activationEpoch ≤ getCurrentEpoch state) : BlockKeeps state after :=
  blockKeeps_setValidatorAt (by rwa [← getValidator_eq_getValidatorAt])
    (by rwa [← setValidator_eq_setValidatorAt]) same starts

private theorem blockKeeps_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : BlockKeeps state after :=
  ⟨stepKeeps_increaseBalance computed,
    fun _ => ExitsStart.of_data (congrArg (·.data) (increaseBalance_validators computed))⟩

private theorem blockKeeps_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : BlockKeeps state after :=
  ⟨stepKeeps_decreaseBalance computed,
    fun _ => ExitsStart.of_data (congrArg (·.data) (decreaseBalance_validators computed))⟩

/-- The exit of a validator that has not started to exit starts at an activated validator. -/
private theorem blockKeeps_initiateValidatorExit {index : ValidatorIndex}
    (active : ∀ v, getValidator state index = .ok v → v.exitEpoch = FAR_FUTURE_EPOCH →
      v.activationEpoch ≤ getCurrentEpoch state)
    (computed : initiateValidatorExit config state index = .ok after) : BlockKeeps state after := by
  refine ⟨stepKeeps_initiateValidatorExit computed, fun _ => ?_⟩
  obtain ⟨old, read, unchanged | ⟨far, queued, exitEpoch, withdrawable, queue, summed, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · rw [unchanged.2]
    exact ExitsStart.of_data
  · have same := (exitQueue_validators_removed queue).1
    have found : getValidatorAt queued index.toNat = .ok old := by
      rw [← getValidator_eq_getValidatorAt]
      exact (getValidator_of_validators_eq same index).trans read
    rw [setValidator_eq_setValidatorAt] at set
    have epoch : getCurrentEpoch queued = getCurrentEpoch state := by
      simp only [getCurrentEpoch, (frame_exitQueue queue).slot]
    have starts := ExitsStart.setValidatorAt (state := queued) found
      (fun _ _ => epoch ▸ active old read far) set
    intro j v w before after far' assigned
    have moved : queued.validators.data[j]? = some v := by rw [same]; exact before
    rw [← epoch]
    exact starts j v w moved after far' assigned

private theorem ExitsStart.append {validator : Validator}
    (added : after.validators.data = state.validators.data.push validator) :
    ExitsStart state after := by
  intro j a b before later far assigned
  rw [added] at later
  have inside := (Array.getElem?_eq_some_iff.mp before).1
  rw [Array.getElem?_push_lt inside, ← Array.getElem?_eq_getElem inside] at later
  obtain rfl := Option.some.inj (before.symm.trans later)
  exact absurd far assigned

private theorem blockKeeps_addValidatorToRegistry {pubkey : Cryptography.Bls.BLSPubkey}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount xmssPubkey vrfRoot
      = .ok after) :
    BlockKeeps state after :=
  ⟨stepKeeps_addValidatorToRegistry computed,
    fun _ => ExitsStart.append (addValidatorToRegistry_validators_eq_push computed)⟩

/-- Slashing a validator that has not started to exit starts its exit at an activated validator. -/
private theorem blockKeeps_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (active : ∀ v, getValidator state slashedIndex = .ok v → v.exitEpoch = FAR_FUTURE_EPOCH →
      v.activationEpoch ≤ getCurrentEpoch state)
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    BlockKeeps state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  -- Marking the validator slashed keeps its activation and exit epochs.
  refine (blockKeeps_initiateValidatorExit active run.exitedOk).trans <|
    (blockKeeps_setValidator
      (validator := { run.validator with slashed := true, withdrawableEpoch := _ })
      run.validatorOk run.markedOk (fun _ _ => rfl)
      (fun far assigned => absurd far assigned)).trans <|
    (BlockKeeps.of_validators :
      BlockKeeps run.marked { run.marked with slashings := run.slashings }).trans <|
    (blockKeeps_decreaseBalance run.loweredOk).trans <|
    (blockKeeps_increaseBalance run.raisedOk).trans <|
    (blockKeeps_increaseBalance run.lastOk).trans ?_
  rw [done, run.result_writes]
  exact BlockKeeps.refl _

/-! ## Deposits -/

private theorem blockKeeps_applyPendingDeposit {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    BlockKeeps state after := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ |
    ⟨-, added, addedOk, rfl |
      ⟨_, _, _, -, position, read, -, written⟩⟩
  · exact BlockKeeps.refl _
  · exact blockKeeps_increaseBalance raised
  · exact blockKeeps_addValidatorToRegistry addedOk
  -- An exit at once starts no exit of a validator of the state before the deposit.
  --
  -- The validator it writes is the new one.
  · obtain ⟨pushed, -⟩ := exitAtOnce_spec addedOk position read written
    exact ⟨(stepKeeps_addValidatorToRegistry addedOk).trans
      (stepKeeps_exitAtOnce addedOk position read written), fun _ => ExitsStart.append pushed⟩

private theorem blockKeeps_applyDepositElectra {electra : .pectra ≤ fork}
    {pubkey : Cryptography.Bls.BLSPubkey} {withdrawalCredentials : Bytes32} {amount : Gwei}
    {signature : Cryptography.Bls.BLSSignature}
    (computed : applyDepositElectra config checks state electra pubkey withdrawalCredentials
      amount signature = .ok after) :
    BlockKeeps state after := by
  unfold applyDepositElectra at computed
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨_, added, pushed⟩ := computed
      obtain ⟨_, rfl⟩ := addPendingDeposit_eq pushed
      exact (blockKeeps_addValidatorToRegistry added).trans BlockKeeps.of_validators
    · cases computed
      exact BlockKeeps.refl _
  · obtain ⟨_, rfl⟩ := addPendingDeposit_eq (liftAccessor_ok.mp computed)
    exact BlockKeeps.of_validators

private theorem blockKeeps_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    BlockKeeps state after := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  refine (BlockKeeps.of_validators (state := state)
    (after := { state with eth1DepositIndex := fun _ => next })).trans ?_
  unfold applyDeposit at applied
  split at applied
  · exact blockKeeps_applyDepositElectra applied
  · exact blockKeeps_applyPendingDeposit applied

theorem stepKeeps_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    StepKeeps state after :=
  (blockKeeps_processDeposit computed).1

/-! ## Requests of the execution layer -/

private theorem blockKeeps_processDepositRequest {electra : .pectra ≤ fork}
    {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    BlockKeeps state after := by
  obtain ⟨_, _, _, rfl⟩ := processDepositRequest_fields computed
  exact BlockKeeps.of_validators

private theorem blockKeeps_requestPartialWithdrawal {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    BlockKeeps state after := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at computed
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := computed
    obtain ⟨-, validators, -⟩ := computeExitEpochAndUpdateChurn_earliest churned
    exact BlockKeeps.of_validators (by rw [validators])
      (frame_computeExitEpochAndUpdateChurn churned).slot
  · cases computed
    exact BlockKeeps.refl _

/-- A validator that may make a request was activated by the current epoch.

The check needs `SHARD_COMMITTEE_PERIOD` epochs since activation, at every fork. -/
private theorem activationLe_of_canRequest {validator : Validator}
    (allowed : canRequest config state validator = .ok true) :
    validator.activationEpoch ≤ getCurrentEpoch state := by
  unfold canRequest at allowed
  simp only [bind, Except.bind, pure, Except.pure] at allowed
  split at allowed
  · cases allowed
  · split at allowed
    · cases allowed
    · rename_i eligible checked
      have sum := addChecked_ok_iff.mp (mapError_ok_iff.mp (liftAccessor_ok.mp checked))
      have le := UInt64.le_iff_toNat_le.mp (by simpa using allowed)
      exact UInt64.le_iff_toNat_le.mpr (by omega)

/-- A withdrawal request keeps activity, at every fork. -/
private theorem stepKeeps_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    StepKeeps state after := by
  rcases withdrawalRequest_cases computed with rfl | ⟨_, _, _, exited⟩ |
    ⟨_, _, _, _, withdrawn⟩
  · exact StepKeeps.refl _
  · exact stepKeeps_initiateValidatorExit exited
  · exact (blockKeeps_requestPartialWithdrawal withdrawn).1

private theorem blockKeeps_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    BlockKeeps state after := by
  rcases withdrawalRequest_cases computed with rfl | ⟨_, _, accepted, exited⟩ |
    ⟨_, _, _, _, withdrawn⟩
  · exact BlockKeeps.refl _
  · refine blockKeeps_initiateValidatorExit (fun v read _ => ?_) exited
    rw [getValidator_eq_ok_iff.mpr accepted.found] at read
    obtain rfl := Except.ok.inj read
    -- The request is accepted only for a validator activated `SHARD_COMMITTEE_PERIOD` ago.
    exact activationLe_of_canRequest accepted.allowed
  · exact blockKeeps_requestPartialWithdrawal withdrawn

private theorem blockKeeps_queueExcessActiveBalance {electra : .pectra ≤ fork}
    {index : ValidatorIndex}
    (computed : queueExcessActiveBalance state electra index = .ok after) :
    BlockKeeps state after := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes computed
  exact BlockKeeps.of_validators

/-- Compounding credentials keep the activation and the exit epoch. -/
private theorem blockKeeps_switchToCompoundingValidator {electra : .pectra ≤ fork}
    {index : ValidatorIndex}
    (computed : switchToCompoundingValidator state electra index = .ok after) :
    BlockKeeps state after := by
  rcases switchToCompoundingValidator_run_or_credentials computed with
      ⟨run, rfl⟩ | ⟨rv, rc, rRead, rWrite⟩
  case inr =>
    exact blockKeeps_setValidator rRead rWrite (fun _ _ => by rfl)
      (fun far assigned => absurd far assigned)
  exact (blockKeeps_setValidator run.validatorOk run.switchedOk (fun _ _ => by rfl)
    (fun far assigned => absurd far assigned)).trans
    (blockKeeps_queueExcessActiveBalance run.queuedOk)

/-- A consolidation from Electra takes effect after the current epoch plus `MAX_SEED_LOOKAHEAD`. -/
private theorem consolidationEpoch_lt {electra : .pectra ≤ fork} {balance : Gwei}
    {churned : BeaconState preset fork} {epoch : Epoch}
    (computed :
      computeConsolidationEpochAndUpdateChurn config state electra balance = .ok (churned, epoch)) :
    (getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < epoch.toNat := by
  -- The consolidation queue of [EIP-7251] gives no epoch before the first one of an activation.
  --
  -- [EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#specification
  have early := (computeConsolidationEpochAndUpdateChurn_first computed).1
  omega

/-- The source of a consolidation had not started to exit, and exits after the fixed epoch.

It must be the validator at its index. -/
private theorem blockKeeps_queueConsolidation {electra : .pectra ≤ fork}
    {sourceIndex : ValidatorIndex} {source : Validator} {targetIndex : ValidatorIndex}
    (found : state.validators.data[sourceIndex.toNat]? = some source)
    (far : source.exitEpoch = FAR_FUTURE_EPOCH)
    (active : isActiveValidator source (getCurrentEpoch state) = true)
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    BlockKeeps state after := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  have later := consolidationEpoch_lt run.churned
  refine BlockKeeps.trans BlockKeeps.of_validators ((blockKeeps_setValidator
    (by exact getValidator_eq_ok_iff.mpr found) run.writtenOk (fun _ le => ?_)
    (fun _ _ => activationLe_of_active active)).trans BlockKeeps.of_validators)
  exact isActiveValidator_eq_of_exit rfl far (activityFixedEpoch_lt_of_toNat_lt later) le

private theorem blockKeeps_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    BlockKeeps state after := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, accepted, queued⟩
  · exact BlockKeeps.refl _
  · exact blockKeeps_switchToCompoundingValidator switched
  -- The source had not started to exit.
  · exact blockKeeps_queueConsolidation accepted.sourceAt accepted.sourceStays
      accepted.sourceActiveAtFork queued

private theorem blockKeeps_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    BlockKeeps state after := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, depositsOk, _, withdrawalsOk, consolidationsOk⟩ := computed
  exact (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processDepositRequest ok)
    depositsOk).trans <|
    (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processWithdrawalRequest ok)
      withdrawalsOk).trans <|
    BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processConsolidationRequest ok) consolidationsOk

theorem stepKeeps_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    StepKeeps state after :=
  (blockKeeps_processExecutionRequests computed).1

/-! ## Withdrawals and the execution part of a block -/

private theorem blockKeeps_applyWithdrawal {withdrawal : Withdrawal}
    (computed : applyWithdrawal state withdrawal = .ok after) : BlockKeeps state after := by
  obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases computed
  · exact BlockKeeps.of_validators
  · exact blockKeeps_decreaseBalance lowered

private theorem blockKeeps_applyExpectedWithdrawals {capella : .shapella ≤ fork}
    {expected : ExpectedWithdrawals}
    (computed : applyExpectedWithdrawals state capella expected = .ok after) :
    BlockKeeps state after := by
  exact applyExpectedWithdrawals_of BlockKeeps BlockKeeps.refl (fun one two => one.trans two)
    (fun ok => blockKeeps_applyWithdrawal ok)
    (fun frame validators => BlockKeeps.of_validators (congrArg (·.data) validators) frame.slot)
    computed

private theorem blockKeeps_processWithdrawals {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) : BlockKeeps state after :=
  processWithdrawals_of BlockKeeps (BlockKeeps.refl _)
    (fun _ => blockKeeps_applyExpectedWithdrawals) computed

private theorem blockKeeps_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    BlockKeeps state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok computed
  have found := run.validatorOk
  have set := run.nextOk
  exact blockKeeps_setValidator found set (fun _ _ => by simp only [isActiveValidator])
    (fun far assigned => absurd far assigned)

theorem stepKeeps_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    StepKeeps state after :=
  (blockKeeps_processBlsToExecutionChange computed).1

private theorem blockKeeps_processBuilderDepositRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    BlockKeeps state after := by
  obtain ⟨_, _, _, rfl⟩ := processBuilderDepositRequest_builders computed
  exact BlockKeeps.of_validators

private theorem blockKeeps_processBuilderExitRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    BlockKeeps state after := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, _, _, _, _, exited⟩
  · exact BlockKeeps.refl _
  · simp only [initiateBuilderExit, bind_ok_iff] at exited
    obtain ⟨_, _, _, _, set⟩ := exited
    obtain ⟨_, rfl⟩ := setBuilder_ok set
    exact BlockKeeps.of_validators

/-- From Izar, an exit request keeps the state or exits a validator that may make a request. -/
private theorem voluntaryExitRequest_cases_atFork {pq : .izar ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    after = state ∨
      ∃ i v, getValidator state i = .ok v ∧ canRequest config state v = .ok true ∧
        initiateValidatorExit config state i = .ok after := by
  exact processVoluntaryExitRequest_exits computed

/-- A step of the payload of a parent keeps activity, at every fork. -/
private theorem stepKeeps_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    StepKeeps state after :=
  processParentExecutionPayload_step_of StepKeeps StepKeeps.refl (fun one two => one.trans two)
    (fun frame same => StepKeeps.of_validators (by rw [same]) frame.slot)
    (fun ok => stepKeeps_processWithdrawalRequest ok)
    (fun ok => (blockKeeps_processConsolidationRequest ok).1)
    (fun ok => by
      rcases voluntaryExitRequest_cases_atFork ok with rfl | ⟨_, _, _, _, exited⟩
      · exact StepKeeps.refl _
      · exact stepKeeps_initiateValidatorExit exited) computed

private theorem blockKeeps_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    BlockKeeps state after :=
  processParentExecutionPayload_step_of BlockKeeps BlockKeeps.refl (fun one two => one.trans two)
    (fun frame same => BlockKeeps.of_validators (by rw [same]) frame.slot)
    (fun ok => blockKeeps_processWithdrawalRequest ok)
    (fun ok => blockKeeps_processConsolidationRequest ok)
    (fun ok => by
      rcases voluntaryExitRequest_cases_atFork ok with rfl | ⟨_, _, read, allowed, exited⟩
      · exact BlockKeeps.refl _
      · refine blockKeeps_initiateValidatorExit (fun v found _ => ?_) exited
        obtain rfl := Except.ok.inj (found.symm.trans read)
        -- An ordinary exit needs a request, so `SHARD_COMMITTEE_PERIOD` epochs of activation.
        exact activationLe_of_canRequest allowed) computed

private theorem blockKeeps_processBlockExecution {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    BlockKeeps state after :=
  processBlockExecution_of_writes BlockKeeps (BlockKeeps.refl _) (fun one two => one.trans two)
    blockKeeps_processWithdrawals (fun _ _ => BlockKeeps.of_validators) computed

theorem stepKeeps_processBlockExecution {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    StepKeeps state after :=
  (blockKeeps_processBlockExecution computed).1

private theorem blockKeeps_processSyncAggregate {during : .altair ≤ fork ∧ fork < .izar}
    {aggregate : SyncAggregate preset}
    (computed : processSyncAggregate config checks state during aggregate = .ok after) :
    BlockKeeps state after := by
  obtain ⟨_, rfl⟩ := processSyncAggregate_eq computed
  exact BlockKeeps.of_validators

theorem stepKeeps_processSyncAggregate {during : .altair ≤ fork ∧ fork < .izar}
    {aggregate : SyncAggregate preset}
    (computed : processSyncAggregate config checks state during aggregate = .ok after) :
    StepKeeps state after :=
  (blockKeeps_processSyncAggregate computed).1

/-! ## The other steps of a block -/

private theorem blockKeeps_processBlockHeader {block : BeaconBlock preset fork}
    (computed : processBlockHeader state block = .ok after) : BlockKeeps state after := by
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq computed
  exact BlockKeeps.of_validators

private theorem blockKeeps_processRandao {body : BeaconBlockBody preset fork}
    (computed : processRandao config checks state body = .ok after) : BlockKeeps state after := by
  obtain ⟨_, rfl⟩ := processRandao_eq computed
  exact BlockKeeps.of_validators

private theorem blockKeeps_processEth1Data {before : fork < .hegota}
    {body : BeaconBlockBody preset fork}
    (computed : processEth1Data before state body = .ok after) : BlockKeeps state after := by
  obtain ⟨_, _, rest⟩ := processEth1Data_eq computed
  rw [← rest]
  exact BlockKeeps.of_validators

theorem stepKeeps_processEth1Data {before : fork < .hegota}
    {body : BeaconBlockBody preset fork}
    (computed : processEth1Data before state body = .ok after) : StepKeeps state after :=
  (blockKeeps_processEth1Data computed).1

private theorem blockKeeps_processProposerSlashing {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    BlockKeeps state after := by
  obtain ⟨run, -⟩ := processProposerSlashing_steps computed
  have slashed := slashValidator_of_processProposerSlashing computed
  exact blockKeeps_slashValidator (fun _ read _ => by
    obtain rfl := Except.ok.inj (run.proposerOk.symm.trans read)
    exact activationLe_of_slashable run.slashable) slashed

theorem stepKeeps_processProposerSlashing {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    StepKeeps state after :=
  (blockKeeps_processProposerSlashing computed).1

private theorem blockKeeps_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    BlockKeeps state after := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing computed
  exact foldlM_slashIfSlashable_rel BlockKeeps BlockKeeps.refl .trans
    (fun found slashable slashed => blockKeeps_slashValidator (fun _ read _ => by
      obtain rfl := Except.ok.inj (found.symm.trans read)
      exact activationLe_of_slashable slashable) slashed) folded

theorem stepKeeps_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    StepKeeps state after :=
  (blockKeeps_processAttesterSlashing computed).1

private theorem blockKeeps_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    BlockKeeps state after :=
  BlockKeeps.of_validators (by rw [(processAttestation_registry computed).1])
    (frame_processAttestation computed).slot

theorem stepKeeps_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    StepKeeps state after :=
  (blockKeeps_processAttestation computed).1

private theorem blockKeeps_processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    BlockKeeps state after := by
  obtain ⟨v, found, active, _⟩ := processVoluntaryExit_checks computed
  exact blockKeeps_initiateValidatorExit (fun _ read _ => by
    obtain rfl := Except.ok.inj (found.symm.trans read)
    exact activationLe_of_active active) (processVoluntaryExit_initiates computed)

theorem stepKeeps_processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    StepKeeps state after :=
  (blockKeeps_processVoluntaryExit computed).1

/-! ## Blocks -/

private theorem blockKeeps_processOperations {body : BeaconBlockBody preset fork}
    {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    BlockKeeps state after := by
  unfold processOperations at computed
  split at computed
  · obtain ⟨run, rfl⟩ := processOperationsGloas_steps computed
    rw [run.result_eq_changed]
    exact (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processProposerSlashing ok)
      run.proposerSlashedOk).trans <|
      (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processAttesterSlashing ok)
        run.attesterSlashedOk).trans <|
      (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processAttestation ok)
        run.attestedOk).trans <|
      (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processVoluntaryExit ok)
        run.exitedOk).trans <|
      BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processBlsToExecutionChange ok) run.changedOk
  simp only [bind_ok_iff, ensure_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, _, _, _, _, proposersOk, _, attestersOk, _, attestedOk, _, depositedOk, exited,
    exitsOk, changed, changesOk, requestsOk⟩ := computed
  have changes : BlockKeeps exited changed := by
    unfold processBlsToExecutionChanges at changesOk
    split at changesOk
    · rw [← Array.foldlM_toList] at changesOk
      exact BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processBlsToExecutionChange ok) changesOk
    · simp only [pure, Except.pure, Except.ok.injEq] at changesOk
      exact changesOk ▸ BlockKeeps.refl _
  have requests : BlockKeeps changed after := by
    split at requestsOk
    · exact blockKeeps_processExecutionRequests requestsOk
    · simp only [pure, Except.pure, Except.ok.injEq] at requestsOk
      exact requestsOk ▸ BlockKeeps.refl _
  exact (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processProposerSlashing ok)
    proposersOk).trans <|
    (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processAttesterSlashing ok) attestersOk).trans <|
    (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processAttestation ok) attestedOk).trans <|
    (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processDeposit ok) depositedOk).trans <|
    (BlockKeeps.foldlM (fun _ _ _ ok => blockKeeps_processVoluntaryExit ok) exitsOk).trans <|
    changes.trans requests

private theorem blockKeeps_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    BlockKeeps state after := by
  obtain ⟨_, last, started, operatedOk, -, synced⟩ := processBlock_operationsInput computed
  -- The steps before the operations, each of which keeps the relation.
  have head := started.step_of BlockKeeps BlockKeeps.refl (fun one two => one.trans two)
    (fun _ ok => blockKeeps_processParentExecutionPayload ok)
    (fun ok => blockKeeps_processBlockHeader ok) (fun _ ok => blockKeeps_processBlockExecution ok)
    (fun ok => blockKeeps_processRandao ok) (fun _ ok => blockKeeps_processEth1Data ok)
  -- From Altair and before PQ the sync aggregate comes last.
  have tail : BlockKeeps last after := by
    split at synced
    · exact blockKeeps_processSyncAggregate synced
    · cases synced
      exact BlockKeeps.refl _
  exact head.trans <| (blockKeeps_processOperations operatedOk).trans tail



theorem stepKeeps_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    StepKeeps state after := by
  obtain ⟨_, last, started, operatedOk, -, synced⟩ := processBlock_operationsInput computed
  have head := started.step_of StepKeeps StepKeeps.refl (fun one two => one.trans two)
    (fun _ ok => stepKeeps_processParentExecutionPayload ok)
    (fun ok => (blockKeeps_processBlockHeader ok).1)
    (fun _ ok => (blockKeeps_processBlockExecution ok).1)
    (fun ok => (blockKeeps_processRandao ok).1) (fun _ ok => (blockKeeps_processEth1Data ok).1)
  have tail : StepKeeps last after := by
    split at synced
    · exact (blockKeeps_processSyncAggregate synced).1
    · cases synced
      exact StepKeeps.refl _
  exact head.trans <| (blockKeeps_processOperations operatedOk).1.trans tail

/-! ## The steps of an epoch -/

private theorem blockKeeps_processJustificationAndFinalization
    (computed : processJustificationAndFinalization state = .ok after) :
    BlockKeeps state after :=
  BlockKeeps.of_step
    (by rw [(processJustificationAndFinalization_keeps computed).2.2.2.2.2.1]; exact Nat.le_refl _)
    (activeStep_processJustificationAndFinalization computed)
    (congrArg (·.data) (processJustificationAndFinalization_keeps computed).2.2.2.2.2.1)

private theorem blockKeeps_processInactivityUpdates {altair : .altair ≤ fork}
    (computed : processInactivityUpdates config state altair = .ok after) :
    BlockKeeps state after := by
  unfold processInactivityUpdates at computed
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ BlockKeeps.refl _
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, _, _, rfl⟩ := computed
    exact BlockKeeps.of_validators

/-- From Electra, the registry updates of one validator keep activity up to the fixed epoch.

An activation goes to an epoch after the fixed epoch, and only from the far future. -/
private theorem blockKeeps_updateRegistryEntryElectra {activationEpoch : Epoch} {index : Nat}
    (later :
      (getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < activationEpoch.toNat)
    (computed : updateRegistryEntryElectra config activationEpoch state index = .ok after) :
    BlockKeeps state after := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, set⟩ := computed
    exact blockKeeps_setValidatorAt found set (fun _ _ => by simp only [isActiveValidator])
      (fun far assigned => absurd far assigned)
  split at computed
  · rename_i active
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨i, converted, exited⟩ := computed
    have indexEq : i.toNat = index := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp converted)).2
    refine blockKeeps_initiateValidatorExit (fun v read _ => ?_) exited
    have same : getValidator state i = .ok validator := by
      simpa [getValidator_eq_getValidatorAt, indexEq] using found
    obtain rfl := Except.ok.inj (read.symm.trans same)
    simp only [Bool.and_eq_true] at active
    exact activationLe_of_active active.1
  split at computed
  · rename_i eligible
    simp only [isEligibleForActivation, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at eligible
    -- Neither the far-future epoch nor the new one is at or before the fixed epoch.
    exact blockKeeps_setValidatorAt found (liftAccessor_ok.mp computed)
      (fun _ le => isActiveValidator_eq_of_activation
        (.inl eligible.2) (activityFixedEpoch_lt_of_toNat_lt later) le)
      (fun far assigned => absurd far assigned)
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ BlockKeeps.refl _

/-- Registry updates keep the slot, activity through the fixed epoch, and exit starts.

From Electra, PQ included, an activation lands after the fixed epoch.

From Electra, PQ included, an ejection starts the exit of an active validator. -/
private theorem blockKeeps_processRegistryUpdates
    (computed : processRegistryUpdates config state = .ok after) : BlockKeeps state after := by
  have grows := (frame_processRegistryUpdates computed).registryGrows
  by_cases electra : Fork.pectra ≤ fork
  · -- Each step keeps the slot, so the activation epoch stays after the fixed epoch.
    refine (processRegistryUpdates_invariant_of_electra electra
      (fun middle => BlockKeeps state middle ∧ middle.slot = state.slot)
      (fun _ activationOk middle _ next before ok => ⟨before.1.trans
        (blockKeeps_updateRegistryEntryElectra ?_ ok),
        (frame_updateRegistryEntryElectra ok).slot.trans before.2⟩)
      ⟨BlockKeeps.refl state, rfl⟩ computed).1
    -- An activation lands at the first epoch it may take, `MAX_SEED_LOOKAHEAD + 1` epochs on.
    have activationEq := (computeActivationExitEpoch_ok_iff.mp activationOk).2
    have epoch : getCurrentEpoch middle = getCurrentEpoch state := by
      simp only [getCurrentEpoch, before.2]
    rw [epoch, activationEq]
    omega
  · exact ⟨StepKeeps.of_step grows
      (activeStep_processRegistryUpdates (Nat.lt_of_not_le electra) computed),
      fun h => absurd h electra⟩

/-- Before PQ, registry updates keep the slot and activity through the fixed epoch.

They do not shrink the registry. -/
theorem stepKeeps_processRegistryUpdates_of_beforePq (_beforePq : fork < .pq)
    (computed : processRegistryUpdates config state = .ok after) : StepKeeps state after :=
  (blockKeeps_processRegistryUpdates computed).1

/-- From PQ, the registry updates keep the slot and activity through the fixed epoch.

An activation lands after the fixed epoch, as before PQ. -/
theorem stepKeeps_processRegistryUpdates_of_pq (_pq : .pq ≤ fork)
    (computed : processRegistryUpdates config state = .ok after) : StepKeeps state after :=
  (blockKeeps_processRegistryUpdates computed).1

/-- From PQ, the attesting set update keeps the slot and activity.

It writes only the core entry balance and the attesting sets. -/
theorem stepKeeps_processAttestingSetUpdate {pq : .pq ≤ fork}
    (computed : processAttestingSetUpdate config state pq = .ok after) : StepKeeps state after := by
  rw [processAttestingSetUpdate_eq] at computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨_, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨_, rfl⟩, -, -⟩ := computeCoreIndicesFrom_spec coreOk
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  cases computed
  exact StepKeeps.of_validators

/-- The registry updates keep the slot and activity through the fixed epoch, at every fork. -/
theorem stepKeeps_processRegistryUpdates
    (computed : processRegistryUpdates config state = .ok after) : StepKeeps state after :=
  (blockKeeps_processRegistryUpdates computed).1

/-- Each validator of the later state has the exit epoch of the one at its index before. -/
private def ExitsSame {f g : Fork} (state : BeaconState preset f) (after : BeaconState preset g) :
    Prop :=
  ∀ (j : Nat) (w : Validator), after.validators.data[j]? = some w →
    ∃ v, state.validators.data[j]? = some v ∧ w.exitEpoch = v.exitEpoch

private theorem ExitsStart.of_same {f g : Fork} {state : BeaconState preset f}
    {after : BeaconState preset g} (same : ExitsSame state after) : ExitsStart state after := by
  intro i v w found read far assigned
  obtain ⟨v', found', equal⟩ := same i w read
  obtain rfl := Option.some.inj (found.symm.trans found')
  exact absurd (equal.trans far) assigned

private theorem ExitsSame.setValidatorAt {state current after : BeaconState preset fork}
    {i : Nat} {old v : Validator} (kept : ExitsSame state current)
    (found : getValidatorAt current i = .ok old) (set : current.setValidatorAt i v = .ok after)
    (same : v.exitEpoch = old.exitEpoch) : ExitsSame state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : current.validators.data[i] = old := by simpa [getValidatorAt, inside] using found
  intro j w read
  by_cases here : j = i
  · subst here
    obtain rfl : w = v := by
      simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside] using
        read.symm
    obtain ⟨v₀, found₀, equal⟩ := kept j old (by simp [Array.getElem?_eq_getElem inside, oldEq])
    exact ⟨v₀, found₀, same.trans equal⟩
  · refine kept j w ?_
    simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, here, Ne.symm here] using read

/-- The update of the effective balances writes validators that keep their exit epochs. -/
private theorem exitsSame_processEffectiveBalanceUpdates
    (computed : processEffectiveBalanceUpdates state = .ok after) : ExitsSame state after := by
  refine processEffectiveBalanceUpdates_induction (ExitsSame state)
    (fun current _ next kept step => ?_)
    (fun _ w read => ⟨w, read, rfl⟩) computed
  -- The cap is pure, so the update reads the validator and the balance, then writes.
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨_, found, _, _, _, _, set⟩ := step
  exact kept.setValidatorAt found set rfl

private theorem blockKeeps_processEffectiveBalanceUpdates
    (computed : processEffectiveBalanceUpdates state = .ok after) : BlockKeeps state after :=
  ⟨StepKeeps.of_step (frame_processEffectiveBalanceUpdates computed).registryGrows
    (activeStep_processEffectiveBalanceUpdates computed),
    fun _ => ExitsStart.of_same (exitsSame_processEffectiveBalanceUpdates computed)⟩

/-- A pass over pending consolidations keeps the slot, activity and exit starts.

It moves ordinary balances and consumes queue entries.

It keeps each validator record, effective balance included. -/
private theorem blockKeeps_processPendingConsolidations {electra : .pectra ≤ fork}
    (computed : processPendingConsolidations state electra = .ok after) :
    BlockKeeps state after := by
  have kept := (processPendingConsolidations_kept computed).1
  refine ⟨StepKeeps.of_pass kept (frame_processPendingConsolidations computed).slot,
    fun _ i v w found read far assigned => absurd ?_ assigned⟩
  have same := kept.2.2 i
  rw [found, read] at same
  have exit := congrArg Validator.exitEpoch (Option.some.inj same)
  simp only at exit
  exact exit.trans far

/-- From Altair, at every fork, each stage of an epoch keeps the slot and exit starts.

From Altair, at every fork, it also keeps activity through the fixed epoch. -/
private theorem blockKeeps_stage (altair : .altair ≤ fork) {k : EpochStage}
    {a b : BeaconState preset fork} (ok : EpochStage.action config checks k a = .ok b) :
    BlockKeeps a b := by
  have edge := EpochStage.action_cases.mp ok
  cases k <;> simp only [EpochStage.Edge, altair, ↓reduceDIte] at edge
  · exact blockKeeps_processJustificationAndFinalization edge
  · exact blockKeeps_processInactivityUpdates edge
  · exact BlockKeeps.of_step (frame_processRewardsAndPenalties edge).registryGrows
      (activeStep_processRewardsAndPenalties edge)
      (congrArg (·.validators.data) (processRewardsAndPenalties_frame edge))
  · exact blockKeeps_processRegistryUpdates edge
  · exact BlockKeeps.of_step (frame_processSlashings edge).registryGrows
      (activeStep_processSlashings edge)
      (congrArg (·.validators.data) (processSlashings_frame edge))
  · split at edge
    · exact BlockKeeps.of_step (frame_processEth1DataReset edge).registryGrows
        (activeStep_processEth1DataReset edge)
        (congrArg (·.validators.data) (processEth1DataReset_frame edge))
    · exact edge ▸ BlockKeeps.refl _
  · split at edge
    · unfold processPendingDepositsAtFork at edge
      exact processPendingDeposits_of BlockKeeps BlockKeeps.refl (fun one two => one.trans two)
        (fun applied => blockKeeps_applyPendingDeposit applied)
        (fun _ _ _ => BlockKeeps.of_validators) edge
    · exact edge ▸ BlockKeeps.refl _
  · split at edge
    · exact blockKeeps_processPendingConsolidations edge
    · exact edge ▸ BlockKeeps.refl _
  · split at edge
    · rw [processBuilderPendingPayments_eq edge]
      exact BlockKeeps.of_validators
    · exact edge ▸ BlockKeeps.refl _
  · exact blockKeeps_processEffectiveBalanceUpdates edge
  · obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    exact BlockKeeps.of_validators
  · obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    exact BlockKeeps.of_validators
  · split at edge
    · unfold processHistoricalSummariesUpdate at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact BlockKeeps.refl _
    · rename_i early
      exact ⟨StepKeeps.of_step (frame_processHistoricalRootsUpdate edge).registryGrows
        (activeStep_processHistoricalRootsUpdate edge),
        fun electra => absurd (Nat.le_trans (by decide) electra) early⟩
  · subst b
    exact BlockKeeps.of_validators
  · unfold processSyncCommitteeUpdates at edge
    simp only [bind, Except.bind, pure, Except.pure] at edge
    repeat' (split at edge <;> try cases edge)
    all_goals exact BlockKeeps.refl _
  · split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact BlockKeeps.of_validators
    · exact edge ▸ BlockKeeps.refl _
  · split at edge
    · exact ⟨stepKeeps_processAttestingSetUpdate edge, fun _ => ExitsStart.of_data
        (congrArg (·.data) (processAttestingSetUpdate_spec edge).1)⟩
    · exact edge ▸ BlockKeeps.refl _
  · split at edge
    · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact BlockKeeps.of_validators
    · exact edge ▸ BlockKeeps.refl _
  · split at edge
    · rw [← edge]
      exact BlockKeeps.of_validators
    · exact edge ▸ BlockKeeps.refl _

/-- From Altair, any trace of epoch stages keeps the slot and exit starts.

From Altair it also keeps activity through the fixed epoch. -/
private theorem blockKeeps_epochTrace (altair : .altair ≤ fork) {stages : List EpochStage}
    (trace : EpochTrace (EpochStage.action config checks) stages state after) :
    BlockKeeps state after :=
  trace.transport BlockKeeps BlockKeeps.refl (fun a b => a.trans b)
    fun _ _ _ _ ok => blockKeeps_stage altair ok

/-- **From Electra, a trace of epoch stages exits only validators activated by its start.**

A validator with no exit before the trace and one after it was activated by the current epoch. -/
theorem epochTrace_exit_activated (altair : .altair ≤ fork) (electra : .pectra ≤ fork)
    {stages : List EpochStage}
    (trace : EpochTrace (EpochStage.action config checks) stages state after) {i : Nat}
    {v w : Validator} (before : state.validators.data[i]? = some v)
    (later : after.validators.data[i]? = some w) (unset : v.exitEpoch = FAR_FUTURE_EPOCH)
    (set : w.exitEpoch ≠ FAR_FUTURE_EPOCH) : v.activationEpoch ≤ getCurrentEpoch state :=
  (blockKeeps_epochTrace altair trace).2 electra i v w before later unset set

/-- From Altair, a trace of epoch stages keeps the slot, the registry and activity.

Activity is kept up to the fixed epoch of its first state. -/
theorem stepKeeps_epochTrace (altair : .altair ≤ fork) {stages : List EpochStage}
    (trace : EpochTrace (EpochStage.action config checks) stages state after) :
    StepKeeps state after :=
  (blockKeeps_epochTrace altair trace).1

/-- From Altair, any trace of epoch stages keeps activity up to the fixed epoch of its first state.

A prefix of the epoch up to the attesting set update is such a trace.

So is the rest of the epoch after it. -/
theorem activeKept_epochTrace (altair : .altair ≤ fork) {stages : List EpochStage}
    (trace : EpochTrace (EpochStage.action config checks) stages state after) :
    ActiveKept (activityFixedEpoch state) state after :=
  (blockKeeps_epochTrace altair trace).1.2.2

/-- At every fork, the epoch step from Altair keeps activity through the fixed epoch.

At every fork, the epoch step from Altair also keeps exit starts. -/
private theorem blockKeeps_processEpochAltair {altair : .altair ≤ fork}
    (computed : processEpochAltair config checks state altair = .ok after) :
    BlockKeeps state after := by
  rw [processEpochAltair_eq_run] at computed
  exact blockKeeps_epochTrace altair (EpochTrace.run_ok_iff.mp computed)

/-- **From Electra, an epoch transition exits only a validator activated by its start.**

A validator with no exit before the epoch and one after it was activated by the current epoch. -/
theorem processEpochAltair_exit_activated {altair : .altair ≤ fork} (electra : .pectra ≤ fork)
    (computed : processEpochAltair config checks state altair = .ok after) {i : Nat}
    {v w : Validator} (before : state.validators.data[i]? = some v)
    (later : after.validators.data[i]? = some w) (unset : v.exitEpoch = FAR_FUTURE_EPOCH)
    (set : w.exitEpoch ≠ FAR_FUTURE_EPOCH) : v.activationEpoch ≤ getCurrentEpoch state :=
  (blockKeeps_processEpochAltair computed).2 electra i v w before later unset set

/-- At every fork, the epoch step from Altair keeps the slot and activity through the fixed epoch.
-/
private theorem stepKeeps_processEpochAltair {altair : .altair ≤ fork}
    (computed : processEpochAltair config checks state altair = .ok after) :
    StepKeeps state after :=
  (blockKeeps_processEpochAltair computed).1

/-- At every fork, the epoch step keeps activity up to the current epoch plus `MAX_SEED_LOOKAHEAD`.
-/
theorem activeKept_processEpoch (computed : processEpoch config checks state = .ok after) :
    ActiveKept (activityFixedEpoch state) state after := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processEpoch_of_altair altair] at computed
    exact (stepKeeps_processEpochAltair computed).2.2
  · exact activeKept_processEpoch_of_lt_altair (Nat.lt_of_not_le altair) computed

/-- The epoch step never shrinks the registry. -/
private theorem processEpoch_registryGrows
    (computed : processEpoch config checks state = .ok after) :
    state.validators.data.size ≤ after.validators.data.size := by
  obtain ⟨_, justifiedOk, frame⟩ := processEpoch_frame computed
  rw [← (processJustificationAndFinalization_keeps justifiedOk).2.2.2.2.2.1]
  exact frame.registryGrows

/-! ## Slots and upgrades -/

/-- One slot never shrinks the registry.

It keeps activity. -/
private theorem advanceSlot_kept (computed : advanceSlot config checks state = .ok after) :
    state.validators.data.size ≤ after.validators.data.size ∧
      ActiveKept (activityFixedEpoch state) state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  -- The slot step writes neither the registry nor the slot.
  have validators : run.cached.validators = state.validators := by rw [cachedEq]
  have epoch : activityFixedEpoch run.cached = activityFixedEpoch state :=
    activityFixedEpoch_eq_of_slot (by rw [cachedEq])
  have first : ActiveKept (activityFixedEpoch state) state run.cached :=
    ActiveKept.of_validators (by rw [validators]) _
  suffices kept : run.cached.validators.data.size ≤ run.epoched.validators.data.size ∧
      ActiveKept (activityFixedEpoch run.cached) run.cached run.epoched by
    refine ⟨validators ▸ kept.1, first.trans ?_⟩
    exact (epoch ▸ kept.2).trans (ActiveKept.of_validators rfl _)
  obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
  · exact ⟨processEpoch_registryGrows epochedOk, activeKept_processEpoch epochedOk⟩
  · rw [same]
    exact ⟨Nat.le_refl _, ActiveKept.refl _ _⟩

/-- One slot never shrinks the registry. -/
theorem advanceSlot_registryGrows (computed : advanceSlot config checks state = .ok after) :
    state.validators.data.size ≤ after.validators.data.size :=
  (advanceSlot_kept computed).1

/-- Queueing a validator that is not yet active keeps its activation and exit epochs. -/
private theorem stepKeeps_queuePreActivation {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : queuePreActivation state electra index = .ok after) : StepKeeps state after := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨validator, found, _, -, _, -, _, set₁, _, set₂, rfl⟩ := computed
  obtain ⟨_, rfl⟩ := setBalance_ok set₁
  exact ((StepKeeps.of_validators : StepKeeps state _).trans
    (stepKeeps_setValidator (by exact found) (fun _ _ => by simp only [isActiveValidator])
      set₂)).trans StepKeeps.of_validators

private theorem stepKeeps_queueCompoundingExcess {electra : .pectra ≤ fork} {index : Nat}
    (computed : queueCompoundingExcess state electra index = .ok after) :
    StepKeeps state after := by
  unfold queueCompoundingExcess at computed
  split at computed
  · split at computed
    · exact (blockKeeps_queueExcessActiveBalance (liftAccessor_ok.mp computed)).1
    · cases computed
      exact StepKeeps.refl _
  · cases computed
    exact StepKeeps.refl _

/-- The upgrade to Electra keeps activity up to the current epoch plus `MAX_SEED_LOOKAHEAD`. -/
private theorem activeKept_upgradeToElectra {pre : BeaconState preset .dencun}
    {post : BeaconState preset .pectra} (computed : upgradeToElectra config pre = .ok post) :
    ActiveKept (activityFixedEpoch pre) pre post := by
  simp only [upgradeToElectra, bind_ok_iff] at computed
  obtain ⟨_, -, _, -, _, -, _, -, middle, queued, compounded⟩ := computed
  have step := (StepKeeps.foldlM (fun _ _ _ ok => stepKeeps_queuePreActivation ok) queued).trans
    (StepKeeps.foldlM (fun _ _ _ ok => stepKeeps_queueCompoundingExcess ok) compounded)
  exact (ActiveKept.of_validators rfl _).trans
    step.2.2

/-- A block keeps activity up to the current epoch plus `MAX_SEED_LOOKAHEAD`, at every fork. -/
theorem activeKept_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ActiveKept (activityFixedEpoch state) state after :=
  (stepKeeps_processBlock computed).2.2

/-- Take two states of one fork with the same activity up to an epoch.

Suppose they have the same activation and eligibility epochs at each validator of the first.

Then they agree on the active indices up to it. -/
theorem forkActiveKept_of_marks {bound : Epoch} (active : ActiveKept bound state after)
    (marks : MarksKept state after) : ForkActiveKept bound state after := by
  intro epoch le position
  have same := active epoch le position
  simp only [isActiveAt] at same
  unfold isActiveAtFork
  cases found : state.validators.data[position]? with
  | none =>
    rw [found] at same
    cases later : after.validators.data[position]? with
    | none => rfl
    | some w =>
      rw [later] at same
      simp only [Option.map_some, Option.getD_some, Option.map_none, Option.getD_none] at same ⊢
      simp [isActiveValidatorAtFork_eq, same]
  | some v =>
    obtain ⟨w, later, a, e⟩ := marks position v found
    rw [found, later] at same
    rw [later]
    simp only [Option.map_some, Option.getD_some] at same ⊢
    simpa [isActiveValidatorAtFork_eq] using same


/-- Take an epoch up to the current epoch plus `MAX_SEED_LOOKAHEAD`.

At every fork, a block keeps membership in the active indices in that epoch.

A block keeps the activation and eligibility epochs of each validator it had.

It also keeps the state's ordinary activity. -/
theorem forkActiveKept_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ForkActiveKept (activityFixedEpoch state) state after :=
  forkActiveKept_of_marks (stepKeeps_processBlock computed).2.2 (marksKept_processBlock computed)

/-- A step of a block before its attestations.

It is a block frame, and it never shrinks the registry.

It keeps the slot and activity, and the activation and eligibility epochs of each validator.

Of the RANDAO mixes, it writes at most the one of the current epoch. -/
private structure BeforeVotes (state after : BeaconState preset fork) : Prop where
  frame : BlockFrame state after
  step : StepKeeps state after
  mixes : MixesKeptBut (getCurrentEpoch state) state after
  marks : MarksKept state after

/-- Every state is a step before votes to itself. -/
private theorem BeforeVotes.refl (state : BeaconState preset fork) : BeforeVotes state state :=
  ⟨BlockFrame.refl state, StepKeeps.refl state, fun _ _ => rfl, MarksKept.refl state⟩

/-- Two steps before votes in a row are one. -/
private theorem BeforeVotes.trans {first second third : BeaconState preset fork}
    (one : BeforeVotes first second) (two : BeforeVotes second third) :
    BeforeVotes first third := by
  have epoch : getCurrentEpoch second = getCurrentEpoch first := by
    simp only [getCurrentEpoch, one.frame.slot]
  exact ⟨one.frame.trans two.frame, one.step.trans two.step,
    fun other apart => (two.mixes other (epoch ▸ apart)).trans (one.mixes other apart),
    one.marks.trans two.marks⟩

/-- Take a block frame that never shrinks the registry.

Suppose it keeps the mixes and the activation and eligibility epochs.

Then it is a step before votes. -/
private theorem BeforeVotes.of_mixes (frame : BlockFrame state after)
    (step : StepKeeps state after) (mixes : after.randaoMixes = state.randaoMixes)
    (marks : MarksKept state after) : BeforeVotes state after :=
  ⟨frame, step, fun _ _ => by rw [mixes], marks⟩

/-- A proposer slashing is a step before votes. -/
private theorem beforeVotes_processProposerSlashing {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    BeforeVotes state after :=
  BeforeVotes.of_mixes (frame_processProposerSlashing computed)
    (stepKeeps_processProposerSlashing computed)
    (payloadInputs_processProposerSlashing computed).randaoMixes
    (marksKept_processProposerSlashing computed)

/-- An attester slashing is a step before votes. -/
private theorem beforeVotes_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    BeforeVotes state after :=
  BeforeVotes.of_mixes (frame_processAttesterSlashing computed)
    (stepKeeps_processAttesterSlashing computed)
    (payloadInputs_processAttesterSlashing computed).randaoMixes
    (marksKept_processAttesterSlashing computed)

/-- The header step is a step before votes. -/
private theorem beforeVotes_processBlockHeader {block : BeaconBlock preset fork}
    (computed : processBlockHeader state block = .ok after) : BeforeVotes state after :=
  BeforeVotes.of_mixes (frame_processBlockHeader computed)
    (blockKeeps_processBlockHeader computed).1
    (payloadInputs_processBlockHeader computed).randaoMixes
    (by obtain ⟨_, _, rfl⟩ := processBlockHeader_eq computed; exact MarksKept.of_data)

/-- The RANDAO step is a step before votes. -/
private theorem beforeVotes_processRandao {body : BeaconBlockBody preset fork}
    (computed : processRandao config checks state body = .ok after) : BeforeVotes state after :=
  ⟨frame_processRandao computed, (blockKeeps_processRandao computed).1,
    mixesKeptBut_processRandao computed,
    by obtain ⟨_, rfl⟩ := processRandao_eq computed; exact MarksKept.of_data⟩

/-- The vote on the deposit contract is a step before votes. -/
private theorem beforeVotes_processEth1Data {before : fork < .hegota}
    {body : BeaconBlockBody preset fork}
    (computed : processEth1Data before state body = .ok after) : BeforeVotes state after :=
  BeforeVotes.of_mixes (frame_processEth1Data computed) (stepKeeps_processEth1Data computed)
    (payloadInputs_processEth1Data computed).randaoMixes
    (by obtain ⟨_, _, rest⟩ := processEth1Data_eq computed; rw [← rest]; exact MarksKept.of_data)

/-- Where a list of attestations starts, each has the attesters of an earlier state.

The start must have the slot of the earlier state.

It must also keep its active indices up to its current epoch.

Of the RANDAO mixes, the start may differ from it at most at the one of its current epoch.

From PQ the start must also read the attesting sets of the earlier state.

There must be more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes. -/
theorem getAttestingIndices_eq_of_foldlM {first last : BeaconState preset fork}
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (slotEq : first.slot = state.slot)
    (active : ForkActiveKept (getCurrentEpoch state) state first)
    (mixes : MixesKeptBut (getCurrentEpoch state) state first)
    (sets : SetsKept state first)
    {parentSlot : Slot} {attestations : List (Attestation preset fork)}
    (attested :
      attestations.foldlM (processAttestation config checks · parentSlot ·) first = .ok last) :
    ∀ attestation ∈ attestations,
      getAttestingIndices first attestation = getAttestingIndices state attestation := by
  intro attestation member
  -- The fold runs the attestation at a state with the slot of the earlier state.
  obtain ⟨index, bound, found⟩ := List.getElem_of_mem member
  obtain ⟨mid, _, prefixOk, ok, -⟩ := (foldlM_ok_steps (fun _ _ => True) (fun _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ => trivial) attested).2 index bound
  rw [found] at ok
  have slot : mid.slot = state.slot :=
    foldlM_ok_invariant (fun next : BeaconState preset fork => next.slot = state.slot)
      (fun _ _ _ holds ok => (frame_processAttestation ok).slot.trans holds) slotEq prefixOk
  have current : getCurrentEpoch mid = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  have previous : getPreviousEpoch mid = getPreviousEpoch state := by
    simp only [getPreviousEpoch, current]
  have previousNat := getPreviousEpoch_toNat state
  have recent := processAttestation_slotEpoch ok
  rw [previous, current] at recent
  have low : computeEpochAtSlot preset attestation.data.slot ≤ getCurrentEpoch state := by
    rcases recent with same | same <;> rw [same]
    · exact getPreviousEpoch_le state
    · exact UInt64.le_refl _
  have high : (getCurrentEpoch state).toNat ≤
      (computeEpochAtSlot preset attestation.data.slot).toNat + 1 := by
    rcases recent with same | same <;> rw [same] <;> omega
  exact getAttestingIndices_eq_of_forkActiveAt apart (active _ low) mixes low high
    fun pq => sets.getAttestingSet_eq pq _

/-- The steps of a block before its attestations are a step before votes. -/
private theorem beforeVotes_attestationsStart {engine : ExecutionEngine preset fork}
    {state input proposersDone first : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    (started : OperationsInput config checks engine state block input)
    (proposers : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    (slashings : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first) :
    BeforeVotes state first :=
  (started.step_of BeforeVotes BeforeVotes.refl BeforeVotes.trans
    (fun _ ok => BeforeVotes.of_mixes (frame_processParentExecutionPayload ok)
      (stepKeeps_processParentExecutionPayload ok)
      (payloadInputs_processParentExecutionPayload ok).randaoMixes
      (marksKept_processParentExecutionPayload ok))
    beforeVotes_processBlockHeader
    (fun _ ok => BeforeVotes.of_mixes (frame_processBlockExecution ok)
      (stepKeeps_processBlockExecution ok) (randaoMixes_processBlockExecution ok)
      (marksKept_processBlockExecution ok))
    beforeVotes_processRandao (fun _ ok => beforeVotes_processEth1Data ok)).trans <|
    (foldlM_ok_steps BeforeVotes BeforeVotes.refl BeforeVotes.trans
      (fun _ _ _ ok => beforeVotes_processProposerSlashing ok) proposers).1.trans <|
    (foldlM_ok_steps BeforeVotes BeforeVotes.refl BeforeVotes.trans
      (fun _ _ _ ok => beforeVotes_processAttesterSlashing ok) slashings).1

/-- Where the attestations of a block start, each has the attesters of the state before it.

The start is the state after the operations input and the slashings of the block.

The attestations succeed when they are processed in order from that start.

There must be more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes. -/
theorem getAttestingIndices_attestationsStart
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {engine : ExecutionEngine preset fork} {state : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    {input proposersDone first last : BeaconState preset fork}
    (started : OperationsInput config checks engine state block input)
    (proposers : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    (slashings : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first)
    (attested : block.body.attestations.data.toList.foldlM
      (processAttestation config checks · state.latestBlockHeader.slot ·) first = .ok last)
    {attestation : Attestation preset fork}
    (member : attestation ∈ block.body.attestations.data.toList) :
    getAttestingIndices first attestation = getAttestingIndices state attestation :=
  let head := beforeVotes_attestationsStart started proposers slashings
  -- The steps before the votes keep every attesting-set read.
  have sets : SetsKept state first :=
    (setsKept_operationsInput started).trans <|
      (foldlM_ok_invariant (SetsKept input)
        (fun _ _ _ before ok => before.trans (setsKept_processProposerSlashing ok))
        (SetsKept.refl _) proposers).trans <|
      foldlM_ok_invariant (SetsKept proposersDone)
        (fun _ _ _ before ok => before.trans (setsKept_processAttesterSlashing ok))
        (SetsKept.refl _) slashings
  getAttestingIndices_eq_of_foldlM apart head.frame.slot
    (forkActiveKept_of_marks (head.step.2.2.mono (getCurrentEpoch_le_activityFixedEpoch _))
      head.marks) head.mixes sets attested
    attestation member

/-- The steps of a block before its attestations keep the slot and activity at each fork.

Activity is that of the fork, up to the fixed epoch of the state before the block. -/
theorem forkActiveKept_attestationsStart {engine : ExecutionEngine preset fork}
    {state input proposersDone first : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    (started : OperationsInput config checks engine state block input)
    (proposers : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    (slashings : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first) :
    first.slot = state.slot ∧ ForkActiveKept (activityFixedEpoch state) state first :=
  have votes := beforeVotes_attestationsStart started proposers slashings
  ⟨votes.frame.slot, forkActiveKept_of_marks votes.step.2.2 votes.marks⟩

/-- A block runs its attestations in order, between two block frames.

Where they start, the attesters of each of them are those of the state before the block.

There must be more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes. -/
theorem processBlock_attestationSplit
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ∃ first last, BlockFrame state first ∧
      (∀ attestation ∈ block.body.attestations.data,
        getAttestingIndices first attestation = getAttestingIndices state attestation) ∧
      block.body.attestations.data.toList.foldlM
        (processAttestation config checks · state.latestBlockHeader.slot ·) first = .ok last ∧
      BlockFrame last after := by
  obtain ⟨input, proposersDone, first, last, started, proposers, slashings, attested, tail⟩ :=
    processBlock_folds computed
  exact ⟨first, last, (beforeVotes_attestationsStart started proposers slashings).frame,
    fun _ member => getAttestingIndices_attestationsStart apart started proposers slashings
      attested (Array.mem_toList_iff.mpr member), attested, tail⟩

/-- One slot keeps activity up to the current epoch plus `MAX_SEED_LOOKAHEAD`, at every fork. -/
theorem activeKept_advanceSlot (computed : advanceSlot config checks state = .ok after) :
    ActiveKept (activityFixedEpoch state) state after :=
  (advanceSlot_kept computed).2

/-- Take an epoch up to the current epoch plus `MAX_SEED_LOOKAHEAD`.

An upgrade that ends before Izar keeps activity in that epoch.

The upgrade to Izar assigns the epochs of each validator as `upgradeNext_validators_of_pq` states.
-/
theorem activeKept_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (beforePq : post.val.fork < .izar) :
    ActiveKept (activityFixedEpoch pre.state) pre.state post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case phase0 =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact ActiveKept.of_validators (upgradeToAltair_spec upgraded).1 _
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ActiveKept.of_validators rfl _
  case dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact activeKept_upgradeToElectra upgraded
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact ActiveKept.of_validators (upgradeToFulu_spec upgraded).1 _
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact ActiveKept.of_validators (upgradeToGloas_spec upgraded).1 _
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact ActiveKept.of_validators (upgradeHezeFields_lists _).1 _
  case hegota | izar =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, -, rfl⟩ := computed
    exact absurd beforePq (by dsimp only; decide)
  all_goals
    simp only [upgradeNext] at computed
    cases computed

/-- An upgrade that reaches PQ is the upgrade to PQ of an Izar state. -/
theorem upgradeNext_toPq {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (pq : .pq ≤ post.val.fork) :
    ∃ (state : BeaconState preset .izar) (upgraded : BeaconState preset .pq),
      pre = ⟨.izar, state⟩ ∧ post.val = ⟨.pq, upgraded⟩ ∧
        upgradeToPq config state = .ok upgraded := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case izar =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact ⟨state, _, rfl, rfl, upgraded⟩
  case pq =>
    simp only [upgradeNext] at computed
    cases computed
  all_goals
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    first
      | (obtain ⟨_, -, rfl⟩ := computed; exact absurd pq (by dsimp only; decide))
      | cases computed

/-- An upgrade that reaches Izar is the upgrade to Izar of a Heze state. -/
theorem upgradeNext_toIzar {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (izar : post.val.fork = .izar) :
    ∃ (state : BeaconState preset .hegota) (upgraded : BeaconState preset .izar),
      pre = ⟨.hegota, state⟩ ∧ post.val = ⟨.izar, upgraded⟩ ∧
        upgradeToIzar config state = .ok upgraded := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact ⟨state, _, rfl, rfl, upgraded⟩
  case pq =>
    simp only [upgradeNext] at computed
    cases computed
  all_goals
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    first
      | (obtain ⟨_, -, rfl⟩ := computed; exact absurd izar (by dsimp only; decide))
      | cases computed

/-- The upgrade to Izar is due only at the Izar fork epoch. -/
theorem upgradeDue_izar_epoch {heze : BeaconState preset .hegota}
    (due : upgradeDue config ⟨.hegota, heze⟩ = true) :
    getCurrentEpoch heze = config.IZAR_FORK_EPOCH := by
  simp only [upgradeDue, Config.nextFork, Option.any_some, Bool.and_eq_true, beq_iff_eq] at due
  exact due.2

/-- The upgrade to PQ is due only at the PQ fork epoch. -/
theorem upgradeDue_pq_epoch {izar : BeaconState preset .izar}
    (due : upgradeDue config ⟨.izar, izar⟩ = true) :
    getCurrentEpoch izar = config.PQ_FORK_EPOCH := by
  simp only [upgradeDue, Config.nextFork, Option.any_some, Bool.and_eq_true, beq_iff_eq] at due
  exact due.2

/-- The upgrade to Izar starts from Heze, and gives each validator the epochs of its role.

The validators after it are `computeValidators` of the filtered Heze state.

`upgradePqValidator` leaves a registered validator's epochs unchanged.

That includes an assigned exit later than the fork.

It caps the exit of every unregistered validator at the upgrade epoch.

It does so whatever the validator's credentials or activity.

It moves no activation to the fork. -/
theorem upgradeNext_validators_of_pq {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (izar : post.val.fork = .izar) :
    ∃ (state : BeaconState preset .hegota) (merged : BeaconState preset .hegota),
      pre = ⟨.hegota, state⟩ ∧ removeUnfinalizedPqRegistrations state = merged ∧
      computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY merged =
        .ok post.val.state.validators.data := by
  obtain ⟨state, upgraded, rfl, reached, ok⟩ := upgradeNext_toIzar computed izar
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToIzar_merged ok
  refine ⟨state, merged, rfl, merge, ?_⟩
  rw [reached]
  exact upgradeToIzar_validators ok merge

/-- One step of a chain never shrinks the registry, nor moves the current epoch back.

It keeps activity when it ends before PQ.

At PQ the upgrade assigns new epochs. -/
private theorem chainStep_kept {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) :
    forked.state.validators.data.size ≤ after.state.validators.data.size ∧
      (after.fork < .izar →
        ActiveKept (activityFixedEpoch forked.state) forked.state after.state) ∧
      getCurrentEpoch forked.state ≤ getCurrentEpoch after.state := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    -- The upgrades keep the slot and the registry, and activity while they end before Izar.
    obtain ⟨grows, active, slot⟩ := processUpgrades_induction
      (property := fun upgraded =>
        advanced.validators.data.size ≤ upgraded.state.validators.data.size ∧
          (upgraded.fork < .izar →
            ActiveKept (activityFixedEpoch advanced) advanced upgraded.state) ∧
          upgraded.state.slot = advanced.slot)
      (fun {pre post} ⟨grows, active, slot⟩ stepOk => by
        have frame := upgradeFrame_upgradeNext stepOk
        have epoch : activityFixedEpoch pre.state = activityFixedEpoch advanced :=
          activityFixedEpoch_eq_of_slot slot
        exact ⟨Nat.le_trans grows frame.registryGrows, fun beforePq =>
          (active (Nat.lt_trans post.2 beforePq)).trans
            (epoch ▸ activeKept_upgradeNext stepOk beforePq), frame.slot.trans slot⟩)
      ⟨Nat.le_refl _, fun _ => ActiveKept.refl _ _, rfl⟩ upgraded
    obtain ⟨advancedGrows, advancedActive⟩ := advanceSlot_kept advancedOk
    -- The slot moves on by one, so the current epoch does not move back.
    have later : getCurrentEpoch forked.state ≤ getCurrentEpoch advanced := by
      have sum := advanceSlot_slot advancedOk
      apply UInt64.le_iff_toNat_le.mpr
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, sum]
      exact Nat.div_le_div_right (Nat.le_succ _)
    have epoch : getCurrentEpoch after.state = getCurrentEpoch advanced := by
      simp only [getCurrentEpoch, slot]
    exact ⟨Nat.le_trans advancedGrows grows,
      fun beforePq => advancedActive.trans ((active beforePq).mono
        (activityFixedEpoch_mono later)), epoch ▸ later⟩
  | @block _ blockState _ engine signed validateResult computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    have blockOk := blockRun.processedOk
    have kept := stepKeeps_processBlock blockOk
    have epoch : getCurrentEpoch blockRun.result = getCurrentEpoch blockState := by
      simp only [getCurrentEpoch, (frame_processBlock blockOk).slot]
    exact ⟨kept.1, fun _ => kept.2.2, UInt64.le_of_eq epoch.symm⟩

/-- A run of steps of a chain never shrinks the registry.

It keeps activity when it ends before Izar. -/
private theorem chainSteps_kept {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last) :
    first.state.validators.data.size ≤ last.state.validators.data.size ∧
      (last.fork < .izar → ActiveKept (activityFixedEpoch first.state) first.state last.state) := by
  induction steps using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨Nat.le_refl _, fun _ => ActiveKept.refl _ _⟩
  | head step rest more =>
    obtain ⟨grows, active, later⟩ := chainStep_kept step
    -- The current epoch never decreases along a chain.
    --
    -- So the bound never decreases either.
    --
    -- The fork never decreases either, so each step of a run that ends before Izar does too.
    exact ⟨Nat.le_trans grows more.1, fun beforePq =>
      (active (Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest) beforePq)).trans
        ((more.2 beforePq).mono (activityFixedEpoch_mono later))⟩

/-- Take an epoch up to the current epoch plus `MAX_SEED_LOOKAHEAD`.

One step of a chain that ends before Izar keeps activity in that epoch.

At PQ the upgrade assigns new epochs, as `upgradeNext_validators_of_pq` states. -/
theorem ChainStep.activeKept_of_beforePq {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) (beforePq : after.fork < .izar) :
    ActiveKept (activityFixedEpoch forked.state) forked.state after.state :=
  (chainStep_kept step).2.1 beforePq

/-- A run of chain steps that ends before Izar keeps activity up to the fixed epoch of its start.

That is the current epoch of its start plus `MAX_SEED_LOOKAHEAD`. -/
theorem activeKept_of_chainSteps_of_beforePq {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (beforePq : last.fork < .izar) :
    ActiveKept (activityFixedEpoch first.state) first.state last.state :=
  (chainSteps_kept steps).2 beforePq

/-- From Izar no upgrade is due, so the upgrades of a slot keep the state. -/
theorem processUpgrades_eq_of_pq {forked after : ForkedBeaconState preset}
    (pq : .pq ≤ forked.fork) (computed : processUpgrades config checks forked = .ok after) :
    after = forked := by
  refine processUpgrades_induction (property := fun upgraded => upgraded = forked)
    (fun {pre post} same stepOk => ?_) rfl computed
  subst same
  -- No upgrade starts at PQ.
  exact absurd (fork_lt_pq_of_upgradeNext stepOk) (Nat.not_lt_of_le pq)

/-- From Izar, one step of a chain keeps activity up to the current epoch plus `MAX_SEED_LOOKAHEAD`.

The only upgrade due, to PQ, carries the registry; a slot keeps activity, and so does a block. -/
theorem ChainStep.activeKept_of_pq {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) (pq : .izar ≤ forked.fork) :
    ActiveKept (activityFixedEpoch forked.state) forked.state after.state := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    have kept := processUpgrades_induction (forked := ⟨forked.fork, advanced⟩)
      (property := fun upgraded => .izar ≤ upgraded.fork ∧
        upgraded.state.validators.data = advanced.validators.data)
      (fun {pre post} ⟨late, same⟩ stepOk =>
        ⟨Nat.le_trans late (Nat.le_of_lt post.2),
          (upgradeNext_validators_of_izar_le stepOk late).trans same⟩) ⟨pq, rfl⟩ upgraded
    exact (activeKept_advanceSlot advancedOk).trans (ActiveKept.of_validators kept.2 _)
  | block engine signed validateResult computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    exact (stepKeeps_processBlock blockRun.processedOk).2.2

/-- From Izar, a run of steps of a chain keeps activity up to the fixed epoch of its start.

The upgrade to Izar moves activations and exits to its epoch, so a run that crosses it need not. -/
theorem activeKept_of_chainSteps_of_pq {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (pq : .izar ≤ first.fork) :
    ActiveKept (activityFixedEpoch first.state) first.state last.state := by
  induction steps using Relation.ReflTransGen.head_induction_on with
  | refl => exact ActiveKept.refl _ _
  | head step rest more =>
    have later := (chainStep_kept step).2.2
    exact (step.activeKept_of_pq pq).trans
      ((more (Nat.le_trans pq step.fork_le)).mono (activityFixedEpoch_mono later))

/-- One step of a chain does not move the current epoch back. -/
theorem ChainStep.currentEpoch_le {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) :
    getCurrentEpoch forked.state ≤ getCurrentEpoch after.state :=
  (chainStep_kept step).2.2

/-- A run of steps of a chain does not move the current epoch back. -/
theorem currentEpoch_le_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last) :
    getCurrentEpoch first.state ≤ getCurrentEpoch last.state := by
  induction steps with
  | refl => exact UInt64.le_refl _
  | tail _ step more => exact UInt64.le_trans more step.currentEpoch_le

/-- One step of a chain never shrinks the registry. -/
theorem ChainStep.registryGrows {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) :
    forked.state.validators.data.size ≤ after.state.validators.data.size :=
  (chainStep_kept step).1

/-- A run of steps of a chain never shrinks the registry. -/
theorem registryGrows_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last) :
    first.state.validators.data.size ≤ last.state.validators.data.size :=
  (chainSteps_kept steps).1

/-! ## Exits start from activity at every chain step -/

private theorem ExitsStart.of_data_right {f g h : Fork} {state : BeaconState preset f}
    {middle : BeaconState preset g} {after : BeaconState preset h}
    (starts : ExitsStart state middle)
    (same : after.validators.data = middle.validators.data := by rfl) : ExitsStart state after := by
  intro i v w found read far assigned
  rw [same] at read
  exact starts i v w found read far assigned

/-- Each exit that a step of one fork assigns is of a validator activated by its start.

From PQ it may also be of a validator with no activation epoch, an unseated entrant. -/
private def ExitsOr (state after : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v w : Validator), state.validators.data[i]? = some v →
    after.validators.data[i]? = some w → v.exitEpoch = FAR_FUTURE_EPOCH →
      w.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.activationEpoch ≤ getCurrentEpoch state ∨
          (Fork.izar ≤ fork ∧ v.activationEpoch = FAR_FUTURE_EPOCH)

/-- From Electra, an epoch assigns an exit only to a validator activated by its start. -/
private theorem exitsOr_processEpochAltair {altair : .altair ≤ fork} (electra : .pectra ≤ fork)
    (ok : processEpochAltair config checks state altair = .ok after) : ExitsOr state after :=
  fun i v w found read far assigned =>
    .inl ((blockKeeps_processEpochAltair ok).2 electra i v w found read far assigned)

/-- One slot assigns exits as `ExitsOr` states, from Electra. -/
private theorem exitsOr_advanceSlot (electra : .pectra ≤ fork)
    (computed : advanceSlot config checks state = .ok after) : ExitsOr state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have first : BlockKeeps state run.cached :=
    BlockKeeps.of_validators (by rw [cachedEq]) (by rw [cachedEq])
  obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
  · have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
    rw [processEpoch_of_altair altair] at epochedOk
    intro i v w read later unset assigned
    simpa [getCurrentEpoch, cachedEq] using exitsOr_processEpochAltair electra epochedOk i v w
      (by simpa [cachedEq] using read) later unset assigned
  · rw [AdvanceSlotRun.result, same]
    have starts : ExitsStart state run.cached := first.2 electra
    exact fun i v w read later unset assigned => .inl (starts i v w read later unset assigned)

/-- From Electra, an upgrade that ends before Izar keeps the validators as the same sequence.

The upgrade to Izar assigns them as `upgradeToIzar_validators` states. -/
theorem upgradeNext_validators_of_electra {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (electra : .pectra ≤ pre.fork) (computed : upgradeNext config checks pre = .ok post)
    (beforePq : post.val.fork < .izar) :
    post.val.state.validators.data = pre.state.validators.data := by
  obtain ⟨fork, state⟩ := pre
  change .pectra ≤ fork at electra
  cases fork
  case phase0 | altair | bellatrix | shapella | dencun => exact absurd electra (by decide)
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact (upgradeToFulu_spec upgraded).1
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact (upgradeToGloas_spec upgraded).1
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact (upgradeHezeFields_lists _).1
  case hegota | izar =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, -, rfl⟩ := computed
    exact absurd beforePq (by dsimp only; decide)
  all_goals
    simp only [upgradeNext] at computed
    cases computed

/-! ## Exits through a block at every fork -/

/-- A step of a block keeps the slot and the activation epochs.

It assigns exits as `ExitsOr` states. -/
private structure BlockExits (state after : BeaconState preset fork) : Prop where
  slot : after.slot = state.slot
  marks : MarksKept state after
  exits : ExitsOr state after

private theorem BlockExits.refl (state : BeaconState preset fork) : BlockExits state state :=
  ⟨rfl, MarksKept.refl state, fun _ _ _ found read far assigned => by
    obtain rfl := Option.some.inj (found.symm.trans read)
    exact absurd far assigned⟩

private theorem BlockExits.trans {first second third : BeaconState preset fork}
    (one : BlockExits first second) (two : BlockExits second third) : BlockExits first third := by
  refine ⟨two.slot.trans one.slot, one.marks.trans two.marks,
    fun i v w found read far assigned => ?_⟩
  obtain ⟨z, middle, activation, -⟩ := one.marks i v found
  by_cases still : z.exitEpoch = FAR_FUTURE_EPOCH
  · have epoch : getCurrentEpoch second = getCurrentEpoch first := by
      simp only [getCurrentEpoch, one.slot]
    -- The middle record has the activation epoch of the first.
    rcases two.exits i z w middle read still assigned with le | ⟨pq, unset⟩
    · exact .inl (activation ▸ epoch ▸ le)
    · exact .inr ⟨pq, activation ▸ unset⟩
  · exact one.exits i v z found middle far still

private theorem BlockExits.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s x s', step s x = .ok s' → BlockExits s s') {items : List α}
    {state after : BeaconState preset fork}
    (computed : items.foldlM step state = .ok after) : BlockExits state after :=
  foldlM_ok_invariant (BlockExits state) (fun _ _ _ before ok => before.trans (keeps _ _ _ ok))
    (BlockExits.refl state) computed

/-- Take a step that keeps activity and starts exits only of activated validators.

From Electra it assigns exits as `ExitsOr` states. -/
private theorem BlockExits.of_blockKeeps (electra : .pectra ≤ fork) (keeps : BlockKeeps state after)
    (marks : MarksKept state after) : BlockExits state after :=
  ⟨keeps.1.2.1, marks, fun i v w found read far assigned =>
    .inl (keeps.2 electra i v w found read far assigned)⟩

private theorem blockExits_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    BlockExits state after := by
  rcases withdrawalRequest_cases computed with rfl | ⟨_, _, accepted, exited⟩ |
    ⟨_, _, _, _, withdrawn⟩
  · exact BlockExits.refl _
  · refine BlockExits.of_blockKeeps electra
      (blockKeeps_initiateValidatorExit (fun v read _ => ?_) exited)
      (marksKept_initiateValidatorExit exited)
    rw [getValidator_eq_ok_iff.mpr accepted.found] at read
    obtain rfl := Except.ok.inj read
    exact activationLe_of_canRequest accepted.allowed
  · exact BlockExits.of_blockKeeps electra (blockKeeps_requestPartialWithdrawal withdrawn)
      (marksKept_requestPartialWithdrawal withdrawn)

private theorem blockExits_processVoluntaryExitRequest {pq : .izar ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    BlockExits state after := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  rcases voluntaryExitRequest_cases_atFork computed with rfl | ⟨_, _, read, allowed, exited⟩
  · exact BlockExits.refl _
  · refine BlockExits.of_blockKeeps electra
      (blockKeeps_initiateValidatorExit (fun v found _ => ?_) exited)
      (marksKept_initiateValidatorExit exited)
    obtain rfl := Except.ok.inj (found.symm.trans read)
    exact activationLe_of_canRequest allowed

private theorem blockExits_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    BlockExits state after :=
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  processParentExecutionPayload_step_of BlockExits BlockExits.refl (fun one two => one.trans two)
    (fun frame same => ⟨frame.slot, MarksKept.of_data (by rw [same]),
      fun _ _ _ found read far assigned => by
        rw [same] at read
        obtain rfl := Option.some.inj (found.symm.trans read)
        exact absurd far assigned⟩)
    (fun ok => blockExits_processWithdrawalRequest ok)
    (fun ok => BlockExits.of_blockKeeps electra (blockKeeps_processConsolidationRequest ok)
      (marksKept_processConsolidationRequest ok))
    (fun ok => blockExits_processVoluntaryExitRequest ok) computed

/-- From Electra, a block assigns exits as `ExitsOr` states, at every fork. -/
private theorem blockExits_processBlock (electra : .pectra ≤ fork) {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    BlockExits state after := by
  obtain ⟨_, last, started, operatedOk, -, synced⟩ := processBlock_operationsInput computed
  -- Only the parent payload runs execution requests, which exit validators that may request it.
  have head := started.step_of BlockExits BlockExits.refl (fun one two => one.trans two)
    (fun _ ok => blockExits_processParentExecutionPayload ok)
    (fun ok => BlockExits.of_blockKeeps electra (blockKeeps_processBlockHeader ok)
      (marksKept_processBlockHeader ok))
    (fun _ ok => BlockExits.of_blockKeeps electra (blockKeeps_processBlockExecution ok)
      (marksKept_processBlockExecution ok))
    (fun ok => BlockExits.of_blockKeeps electra (blockKeeps_processRandao ok)
      (marksKept_processRandao ok))
    (fun _ ok => BlockExits.of_blockKeeps electra (blockKeeps_processEth1Data ok)
      (marksKept_processEth1Data ok))
  have tail : BlockExits last after := by
    split at synced
    · exact BlockExits.of_blockKeeps electra (blockKeeps_processSyncAggregate synced)
        (by obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced; exact MarksKept.of_data)
    · cases synced
      exact BlockExits.refl _
  exact head.trans <| (BlockExits.of_blockKeeps electra (blockKeeps_processOperations operatedOk)
    (marksKept_processOperations operatedOk)).trans tail

/-- **From Electra, an exit that starts now leaves no earlier than the first exit epoch.**

That epoch is the current epoch plus one plus the seed lookahead.

The exit queue spends churn from there, and removing a PQ registration first changes no epoch. -/
theorem initiateValidatorExit_exitEpoch_first {state after : BeaconState preset fork}
    (electra : .pectra ≤ fork) {index : ValidatorIndex} {validator : Validator}
    (found : getValidator state index = .ok validator)
    (notExiting : validator.exitEpoch = FAR_FUTURE_EPOCH)
    (computed : initiateValidatorExit config state index = .ok after) :
    ∃ exited, getValidator after index = .ok exited ∧
      (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
        exited.exitEpoch.toNat := by
  obtain ⟨read, readOk, ⟨started, _⟩ | ⟨_, queued, exitEpoch, withdrawableEpoch, queue, -,
    set⟩⟩ := initiateValidatorExit_ok computed
  · rw [found] at readOk
    cases readOk
    exact absurd notExiting started
  · rw [found] at readOk
    cases readOk
    refine ⟨{ validator with exitEpoch, withdrawableEpoch }, getValidator_setValidator_self set, ?_⟩
    -- The queue reads the state without the registration, whose epoch is the same.
    unfold exitQueue at queue
    simp only [electra, ↓reduceDIte] at queue
    exact (computeExitEpochAndUpdateChurn_first queue).1

/-- **From Electra, a queued consolidation's source leaves no earlier than the first exit epoch.**

The consolidation churn spends from the current epoch plus one plus the seed lookahead. -/
theorem queueConsolidation_exitEpoch_first {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    ∃ exited, after.validators.data[sourceIndex.toNat]? = some exited ∧
      (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
        exited.exitEpoch.toNat := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps computed
  have firstLe := (computeConsolidationEpochAndUpdateChurn_first run.churned).1
  obtain ⟨inside, written⟩ := setValidator_ok run.writtenOk
  refine ⟨{ source with exitEpoch := run.churn.epoch, withdrawableEpoch := run.withdrawal }, ?_,
    firstLe⟩
  simp [written, BeaconState.putValidator]

/-- A prefix of the upgrades due at a slot, including the empty prefix. -/
def DueUpgradePrefix (config : Config) (checks : SignatureChecks) :
    ForkedBeaconState preset → ForkedBeaconState preset → Prop :=
  Relation.ReflTransGen fun a b => upgradeDue config a = true ∧
    ∃ h : a.fork < b.fork, upgradeNext config checks a = .ok ⟨b, h⟩

/-- From Electra, a chain step assigns an exit to a validator in one of three ways.

The validator is activated by the start epoch of the step.

Or the slot advances to the PQ upgrade, which exits the validator at the upgrade epoch.

Before pq-orbit dcf80de99 the merge did so for a consolidation source.

The assignment does so for an unregistered validator outside the kept role.

Or from PQ the validator has no activation epoch, as an unseated entrant that exits has.

A validator not activated by the start epoch may still have an activation scheduled later. -/
private theorem ChainStep.exit_assigned_activated_cases {forked after : ForkedBeaconState preset}
    (electra : .pectra ≤ forked.fork) (step : ChainStep config checks forked after)
    {i : Nat} {v w : Validator} (before : forked.state.validators.data[i]? = some v)
    (later : after.state.validators.data[i]? = some w) (unset : v.exitEpoch = FAR_FUTURE_EPOCH)
    (set : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    v.activationEpoch ≤ getCurrentEpoch forked.state ∨
      (∃ (advanced : BeaconState preset forked.fork) (heze : BeaconState preset .hegota)
          (upgraded : BeaconState preset .izar),
        advanceSlot config checks forked.state = .ok advanced ∧
          DueUpgradePrefix config checks ⟨forked.fork, advanced⟩ ⟨.hegota, heze⟩ ∧
          upgradeDue config ⟨.hegota, heze⟩ = true ∧
          forked.fork < .izar ∧ .izar ≤ after.fork ∧
          upgradeToIzar config heze = .ok upgraded ∧
          w.exitEpoch = getCurrentEpoch heze) ∨
      (.izar ≤ forked.fork ∧ v.activationEpoch = FAR_FUTURE_EPOCH) := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    have starts := exitsOr_advanceSlot electra advancedOk
    -- Before Izar the upgrades keep the registry, and so does the upgrade from Izar to PQ.
    --
    -- The upgrade to Izar assigns the registry once.
    have reached := processUpgrades_induction_due
      (property := fun upgraded =>
        (forked.fork ≤ upgraded.fork ∧ .pectra ≤ upgraded.fork ∧
          upgraded.state.validators.data = advanced.validators.data ∧
          DueUpgradePrefix config checks ⟨forked.fork, advanced⟩ upgraded) ∨
        ∃ (heze : BeaconState preset .hegota) (post : BeaconState preset .izar),
          forked.fork ≤ .hegota ∧ .izar ≤ upgraded.fork ∧
            upgradeToIzar config heze = .ok post ∧
            upgraded.state.validators.data = post.validators.data ∧
            heze.validators.data = advanced.validators.data ∧
            DueUpgradePrefix config checks ⟨forked.fork, advanced⟩ ⟨.hegota, heze⟩ ∧
            upgradeDue config ⟨.hegota, heze⟩ = true)
      (fun {pre post} due holds stepOk => by
        rcases holds with ⟨grows, kept, validators, path⟩ |
          ⟨heze, done, early, izar, ok, same, validators, path, hezeDue⟩
        · by_cases beforeIzar : post.val.fork < .izar
          · exact .inl ⟨Nat.le_trans grows (Nat.le_of_lt post.2),
              Nat.le_trans kept (Nat.le_of_lt post.2),
              (upgradeNext_validators_of_electra kept stepOk beforeIzar).trans validators,
              Relation.ReflTransGen.tail path ⟨due, post.property, stepOk⟩⟩
          · by_cases started : .izar ≤ pre.fork
            · -- From Izar the upgrade to PQ carries the registry.
              exact .inl ⟨Nat.le_trans grows (Nat.le_of_lt post.2),
                Nat.le_trans kept (Nat.le_of_lt post.2),
                (upgradeNext_validators_of_izar_le stepOk started).trans validators,
                Relation.ReflTransGen.tail path ⟨due, post.property, stepOk⟩⟩
            · have izar : post.val.fork = .izar := upgradeNext_eq_izar_of_crossing stepOk
                (Nat.lt_of_not_le started) (Nat.le_of_not_lt beforeIzar)
              obtain ⟨heze, done, rfl, reachedEq, ok⟩ := upgradeNext_toIzar stepOk izar
              exact .inr ⟨heze, done, grows, by rw [izar]; exact Nat.le_refl _, ok,
                by rw [reachedEq], validators, path, due⟩
        · exact .inr ⟨heze, done, early, Nat.le_trans izar (Nat.le_of_lt post.2), ok,
            (upgradeNext_validators_of_izar_le stepOk izar).trans same, validators, path,
            hezeDue⟩)
      (forked := (⟨_, advanced⟩ : ForkedBeaconState preset))
      (.inl ⟨Nat.le_refl _, electra, rfl, Relation.ReflTransGen.refl⟩) upgraded
    rcases reached with ⟨-, -, validators, -⟩ |
      ⟨heze, post, early, izar, ok, same, validators, path, due⟩
    · -- The registry is that of the advanced state, whose exits start from activity.
      rw [validators] at later
      exact (starts i v w before later unset set).elim .inl
        fun unactivated => .inr (.inr unactivated)
    rw [same] at later
    -- The upgrade to Izar keeps the registry's size, so the index was in the Heze registry.
    have inside : i < heze.validators.data.size := by
      have size : post.validators.data.size = heze.validators.data.size :=
        upgradeToIzar_validators_size ok
      rw [← size]
      exact (Array.getElem?_eq_some_iff.mp later).1
    have read : advanced.validators.data[i]? = some heze.validators.data[i] := by
      rw [← validators]
      exact Array.getElem?_eq_getElem inside
    by_cases still : heze.validators.data[i].exitEpoch = FAR_FUTURE_EPOCH
    · -- With no exit before it, the upgrade exits the validator at the upgrade epoch.
      rcases upgradeToIzar_exit_of_far ok (Array.getElem?_eq_getElem inside) later still with
        far | lowered
      · exact absurd far set
      exact .inr (.inl ⟨advanced, heze, post, advancedOk, path, due,
        Nat.lt_of_le_of_lt early (by decide), izar, ok, lowered⟩)
    · exact (starts i v _ before read unset still).elim .inl fun unactivated =>
        absurd unactivated.1 (Nat.not_le_of_lt (Nat.lt_of_le_of_lt early (by decide)))
  | block engine signed validateResult computed =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps computed
    rcases (blockExits_processBlock electra run.processedOk).exits i v w before later unset set
      with le | ⟨pq, far⟩
    · exact .inl le
    · exact .inr (.inr ⟨pq, far⟩)

/-- From Electra, a chain step assigns an exit only in one of two ways.

It assigns it to a validator activated by its start epoch.

Or the step reaches Izar, and one of two cases holds.

In the first, the validator after the step is a `PqUnqueuedExit`.

The upgrade to Izar gives one when it lowers an exit to the Izar fork epoch.

In the second, the validator had no assigned activation before the step. -/
theorem ChainStep.exit_assigned_activated {forked after : ForkedBeaconState preset}
    (electra : .pectra ≤ forked.fork) (step : ChainStep config checks forked after)
    {i : Nat} {v w : Validator} (before : forked.state.validators.data[i]? = some v)
    (later : after.state.validators.data[i]? = some w) (unset : v.exitEpoch = FAR_FUTURE_EPOCH)
    (set : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    v.activationEpoch ≤ getCurrentEpoch forked.state ∨
      (.izar ≤ after.fork ∧
        (PqUnqueuedExit config w ∨ v.activationEpoch = FAR_FUTURE_EPOCH)) := by
  rcases step.exit_assigned_activated_cases electra before later unset set with activated |
    ⟨_, heze, _, -, -, due, -, reached, -, lowered⟩ | ⟨pq, unactivated⟩
  · exact .inl activated
  · -- The upgrade to Izar is due at the first slot of the Izar fork epoch.
    have epoch : getCurrentEpoch heze = config.IZAR_FORK_EPOCH := upgradeDue_izar_epoch due
    exact .inr ⟨reached, .inl (.inr (.inl (lowered.trans epoch)))⟩
  · exact .inr ⟨Nat.le_trans pq step.fork_le, .inr unactivated⟩

/-- **From PQ, an exit that a step of a chain sets lands after the step's fixed epoch.**

It is at least the step's current epoch plus one plus `MAX_SEED_LOOKAHEAD`.

Otherwise the validator had no activation before the step. -/
theorem ChainStep.exitEpoch_late_of_pq {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) (pq : .pq ≤ forked.fork)
    {i : Nat} {v w : Validator} (before : forked.state.validators.data[i]? = some v)
    (later : after.state.validators.data[i]? = some w) (unset : v.exitEpoch = FAR_FUTURE_EPOCH)
    (set : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    (getCurrentEpoch forked.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
        w.exitEpoch.toNat ∨
      v.activationEpoch = FAR_FUTURE_EPOCH := by
  have electra : .pectra ≤ forked.fork := Nat.le_trans (by decide) pq
  by_cases far : v.activationEpoch = FAR_FUTURE_EPOCH
  · exact .inr far
  left
  have activated : v.activationEpoch ≤ getCurrentEpoch forked.state := by
    rcases step.exit_assigned_activated_cases electra before later unset set with
      le | ⟨-, -, -, -, -, -, beforePq, -⟩ | ⟨-, unactivated⟩
    · exact le
    · -- The upgrade to Izar starts before Izar, so it is not a step from PQ.
      exact absurd pq (Nat.not_le_of_lt (Nat.lt_of_lt_of_le beforePq (by decide)))
    · exact absurd unactivated far
  have kept := step.activeKept_of_pq (Nat.le_trans (by decide) pq)
  have fixedNat := activityFixedEpoch_toNat forked.state
  have actNat : v.activationEpoch.toNat ≤ (getCurrentEpoch forked.state).toNat :=
    UInt64.le_iff_toNat_le.mp activated
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have actLt : v.activationEpoch.toNat < 2 ^ 64 - 1 := by
    have := v.activationEpoch.toNat_lt
    have ne : v.activationEpoch.toNat ≠ FAR_FUTURE_EPOCH.toNat := fun eq =>
      far (UInt64.toNat_inj.mp eq)
    omega
  have exitLt : w.exitEpoch.toNat < 2 ^ 64 - 1 := by
    have := w.exitEpoch.toNat_lt
    have ne : w.exitEpoch.toNat ≠ FAR_FUTURE_EPOCH.toNat := fun eq =>
      set (UInt64.toNat_inj.mp eq)
    omega
  -- Were the exit at most the fixed epoch, the validator would be active there before the step.
  --
  -- It is not after the step, at the later of its activation and its exit.
  refine Nat.le_of_not_lt fun early => ?_
  let epoch : Epoch := UInt64.ofNat (max v.activationEpoch.toNat w.exitEpoch.toNat)
  have epochNat : epoch.toNat = max v.activationEpoch.toNat w.exitEpoch.toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have bounded : epoch ≤ activityFixedEpoch forked.state := by
    rw [UInt64.le_iff_toNat_le, epochNat, fixedNat]
    omega
  have same := kept epoch bounded i
  have wasActive : isActiveAt forked.state epoch i = true := by
    refine isActiveAt_eq_true_iff.mpr ⟨v, before, ?_⟩
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, unset,
      UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, epochNat, farNat]
    omega
  rw [← same] at wasActive
  obtain ⟨u, found, active⟩ := isActiveAt_eq_true_iff.mp wasActive
  obtain rfl := Option.some.inj (found.symm.trans later)
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
    UInt64.lt_iff_toNat_lt, epochNat] at active
  omega

/-- **From PQ, a validator that a step of a chain appends with an exit is late or never active.**

Its exit is at least the step's current epoch plus one plus `MAX_SEED_LOOKAHEAD`.

Otherwise its exit is at or before its activation, so it is active in no epoch.

A legacy deposit appends one that exits at once, with no activation. -/
theorem ChainStep.exitEpoch_late_of_pq_appended {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) (pq : .pq ≤ forked.fork)
    {i : Nat} {w : Validator} (appended : forked.state.validators.data.size ≤ i)
    (later : after.state.validators.data[i]? = some w) (set : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    (getCurrentEpoch forked.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
        w.exitEpoch.toNat ∨
      w.exitEpoch ≤ w.activationEpoch := by
  by_cases entry : w.exitEpoch ≤ w.activationEpoch
  · exact .inr entry
  left
  have fixedNat := activityFixedEpoch_toNat forked.state
  have exitLt : w.exitEpoch.toNat < 2 ^ 64 - 1 := by
    have := w.exitEpoch.toNat_lt
    have ne : w.exitEpoch.toNat ≠ FAR_FUTURE_EPOCH.toNat := fun eq =>
      set (UInt64.toNat_inj.mp eq)
    change _ ≠ 18446744073709551615 at ne
    omega
  have actLt : w.activationEpoch.toNat < w.exitEpoch.toNat := by
    exact Nat.lt_of_not_le fun le => entry (UInt64.le_iff_toNat_le.mpr le)
  -- An exit by the fixed epoch would make the new index active at its activation.
  --
  -- The step keeps that epoch inactive there, as the index was beyond the registry.
  refine Nat.le_of_not_lt fun early => ?_
  have bounded : w.activationEpoch ≤ activityFixedEpoch forked.state := by
    rw [UInt64.le_iff_toNat_le, fixedNat]
    omega
  have same := step.activeKept_of_pq (Nat.le_trans (by decide) pq) w.activationEpoch bounded i
  have nowActive : isActiveAt after.state w.activationEpoch i = true := by
    refine isActiveAt_eq_true_iff.mpr ⟨w, later, ?_⟩
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_refl,
      UInt64.lt_iff_toNat_lt, true_and]
    exact actLt
  rw [same] at nowActive
  obtain ⟨u, found, -⟩ := isActiveAt_eq_true_iff.mp nowActive
  have := (Array.getElem?_eq_some_iff.mp found).1
  omega

/-! ## Activity through block operations -/

/-- The block header keeps the slot and activity. -/
theorem activeStep_processBlockHeader {block : BeaconBlock preset fork}
    (computed : processBlockHeader state block = .ok after) : ActiveStep state after :=
  ((blockKeeps_processBlockHeader computed).1).2

/-- The execution part of a block keeps the slot and activity. -/
theorem activeStep_processBlockExecution {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    ActiveStep state after :=
  (stepKeeps_processBlockExecution computed).2

/-- The RANDAO reveal keeps the slot and activity. -/
theorem activeStep_processRandao {body : BeaconBlockBody preset fork}
    (computed : processRandao config checks state body = .ok after) : ActiveStep state after :=
  (blockKeeps_processRandao computed).1.2

/-- The vote on the deposit contract keeps the slot and activity. -/
theorem activeStep_processEth1Data {before : fork < .hegota}
    {body : BeaconBlockBody preset fork}
    (computed : processEth1Data before state body = .ok after) : ActiveStep state after :=
  (stepKeeps_processEth1Data computed).2

/-- A proposer slashing keeps the slot and activity. -/
theorem activeStep_processProposerSlashing {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    ActiveStep state after :=
  (stepKeeps_processProposerSlashing computed).2

/-- An attester slashing keeps the slot and activity. -/
theorem activeStep_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    ActiveStep state after :=
  (stepKeeps_processAttesterSlashing computed).2

/-- An attestation keeps the slot and activity. -/
theorem activeStep_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    ActiveStep state after :=
  (stepKeeps_processAttestation computed).2

/-- A deposit keeps the slot and activity. -/
theorem activeStep_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    ActiveStep state after :=
  (stepKeeps_processDeposit computed).2

/-- A voluntary exit keeps the slot and activity. -/
theorem activeStep_processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    ActiveStep state after :=
  (stepKeeps_processVoluntaryExit computed).2

/-- A change to an execution address keeps the slot and activity. -/
theorem activeStep_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    ActiveStep state after :=
  (stepKeeps_processBlsToExecutionChange computed).2

/-- A deposit request keeps the slot and activity. -/
theorem activeStep_processDepositRequest {electra : .pectra ≤ fork}
    {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    ActiveStep state after :=
  (blockKeeps_processDepositRequest computed).1.2

/-- A withdrawal request keeps the slot and activity. -/
theorem activeStep_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    ActiveStep state after :=
  (stepKeeps_processWithdrawalRequest computed).2

/-- A consolidation request keeps the slot and activity. -/
theorem activeStep_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    ActiveStep state after :=
  (blockKeeps_processConsolidationRequest computed).1.2

/-- From Izar, a voluntary exit request keeps the slot and activity.

It keeps the state or starts an ordinary exit. -/
theorem activeStep_processVoluntaryExitRequest {pq : .izar ≤ fork} {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    ActiveStep state after := by
  rcases voluntaryExitRequest_cases_atFork computed with rfl | ⟨_, _, _, _, exited⟩
  · exact ActiveStep.refl _
  · exact (stepKeeps_initiateValidatorExit exited).2

end EthLib.Consensus
