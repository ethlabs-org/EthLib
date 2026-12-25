module

public import EthLib.Consensus.Proofs.Transition.Chain
public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.PayloadInputs
public import EthLib.Consensus.Proofs.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Transition.PqUnqueuedExit
import EthLib.Consensus.Proofs.AttestingSetUpdate
import EthLib.Consensus.Proofs.Transition.IzarConsolidations
import EthLib.Consensus.Proofs.Transition.IzarEffectiveBalance
import EthLib.Consensus.Proofs.Transition.IzarValidators
import EthLib.Consensus.Proofs.Transition.LegacyValidatorExits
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

From Altair, a step also assigns an exit only to a validator that is already activated. -/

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

From Altair it also starts exits only of activated validators. -/
private def BlockKeeps (state after : BeaconState preset fork) : Prop :=
  StepKeeps state after ∧ (Fork.altair ≤ fork → ExitsStart state after)

private theorem BlockKeeps.refl (state : BeaconState preset fork) : BlockKeeps state state :=
  ⟨StepKeeps.refl state, fun _ => ExitsStart.of_data⟩

private theorem BlockKeeps.trans {first second third : BeaconState preset fork}
    (one : BlockKeeps first second) (two : BlockKeeps second third) : BlockKeeps first third := by
  refine ⟨one.1.trans two.1, fun altair i v w found read far assigned => ?_⟩
  have inside : i < second.validators.data.size :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp found).1 one.1.1
  obtain ⟨z, middle⟩ : ∃ z, second.validators.data[i]? = some z :=
    ⟨_, Array.getElem?_eq_some_iff.mpr ⟨inside, rfl⟩⟩
  by_cases still : z.exitEpoch = FAR_FUTURE_EPOCH
  · have activated := two.2 altair i z w middle read still assigned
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
  · exact one.2 altair i v z found middle far still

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

/-- A slashable validator's activation is before the far-future epoch. -/
theorem assigned_of_slashable {v : Validator} {epoch : Epoch}
    (slashable : isSlashableValidator v epoch = true) : v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
  simp only [isSlashableValidator, Bool.and_eq_true, decide_eq_true_eq] at slashable
  intro far
  have less := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_le_of_lt slashable.1.2 slashable.2)
  rw [far] at less
  have bound := v.withdrawableEpoch.toNat_lt
  change (2 ^ 64 - 1 : Nat) < v.withdrawableEpoch.toNat at less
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
  · have same := (exitEpochAndUpdateChurnAtFork_validators queue).1
    have found : getValidatorAt queued index.toNat = .ok old := by
      rw [← getValidator_eq_getValidatorAt]
      exact (getValidator_of_validators_eq same index).trans read
    rw [setValidator_eq_setValidatorAt] at set
    have epoch := (frame_exitEpochAndUpdateChurnAtFork queue).epochs.1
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
    (blockKeeps_increaseBalance run.whistleblowerPaidOk).trans ?_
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
  obtain ⟨_, rfl⟩ := processDepositRequest_ok computed
  exact BlockKeeps.of_validators

private theorem blockKeeps_requestPartialWithdrawal {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    BlockKeeps state after := by
  rcases requestPartialWithdrawal_steps computed with rfl | ⟨_, _, _, _, _, churned, -, -, rfl⟩
  · exact BlockKeeps.refl _
  · obtain ⟨-, validators, -⟩ := computeExitEpochAndUpdateChurn_earliest churned
    exact BlockKeeps.of_validators (by rw [validators])
      (frame_computeExitEpochAndUpdateChurn churned).slot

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
    -- The request is accepted only for a validator that is active.
    exact activationLe_of_active (isActiveValidator_of_canRequestWithdrawal accepted.allowed)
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

/-- The source of a consolidation had not started to exit, and exits after the fixed epoch. -/
private theorem blockKeeps_queueConsolidation
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    {sourceIndex : ValidatorIndex} {source : Validator} {targetIndex : ValidatorIndex}
    -- The source is the validator at its index.
    (found : state.validators.data[sourceIndex.toNat]? = some source)
    -- The source has no assigned exit.
    (far : source.exitEpoch = FAR_FUTURE_EPOCH)
    -- The source is active in the current epoch.
    (active : isActiveValidator source (getCurrentEpoch state) = true)
    -- Queueing the consolidation takes `state` to `after`.
    (computed :
      queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    -- The step keeps the slot and activity, and from Altair starts exits of activated ones only.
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
  obtain ⟨_, rfl⟩ := processBuilderDepositRequest_builders computed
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

/-- A step of the payload of a parent keeps activity, at every fork. -/
private theorem stepKeeps_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    StepKeeps state after :=
  processParentExecutionPayload_step_of StepKeeps StepKeeps.refl (fun one two => one.trans two)
    (fun frame same => StepKeeps.of_validators (by rw [same]) frame.slot)
    (fun ok => stepKeeps_processWithdrawalRequest ok)
    (fun ok => (blockKeeps_processConsolidationRequest ok).1) computed

private theorem blockKeeps_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    BlockKeeps state after :=
  processParentExecutionPayload_step_of BlockKeeps BlockKeeps.refl (fun one two => one.trans two)
    (fun frame same => BlockKeeps.of_validators (by rw [same]) frame.slot)
    (fun ok => blockKeeps_processWithdrawalRequest ok)
    (fun ok => blockKeeps_processConsolidationRequest ok) computed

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
  have changes : BlockKeeps exited changed :=
    processBlsToExecutionChanges_step_of BlockKeeps BlockKeeps.refl BlockKeeps.trans
      blockKeeps_processBlsToExecutionChange changesOk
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
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  -- The steps before the operations, each of which keeps the relation.
  have head := (OperationsInput.of_run run.input).step_of BlockKeeps BlockKeeps.refl
    (fun one two => one.trans two)
    (fun _ ok => blockKeeps_processParentExecutionPayload ok)
    (fun ok => blockKeeps_processBlockHeader ok) (fun _ ok => blockKeeps_processBlockExecution ok)
    (fun ok => blockKeeps_processRandao ok) (fun _ ok => blockKeeps_processEth1Data ok)
  -- From Altair and before PQ the sync aggregate comes last.
  have tail : BlockKeeps run.operated run.result := run.syncedStep_of BlockKeeps BlockKeeps.refl
    fun _ synced => blockKeeps_processSyncAggregate synced
  exact head.trans <| (blockKeeps_processOperations run.operatedOk).trans tail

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
  obtain ⟨validator, found, ⟨-, _, -, set⟩ | ⟨-, active, i, converted, exited⟩ |
      ⟨-, -, eligible, set⟩ | ⟨-, -, -, rfl⟩⟩ := updateRegistryEntryElectra_steps computed
  · exact blockKeeps_setValidatorAt found set (fun _ _ => by simp only [isActiveValidator])
      (fun far assigned => absurd far assigned)
  · have indexEq : i.toNat = index := (ofNatChecked_ok_iff.mp converted).2
    refine blockKeeps_initiateValidatorExit (fun v read _ => ?_) exited
    have same : getValidator state i = .ok validator := by
      simpa [getValidator_eq_getValidatorAt, indexEq] using found
    obtain rfl := Except.ok.inj (read.symm.trans same)
    simp only [Bool.and_eq_true] at active
    exact activationLe_of_active active.1
  · simp only [isEligibleForActivation, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at eligible
    -- Neither the far-future epoch nor the new one is at or before the fixed epoch.
    exact blockKeeps_setValidatorAt found set
      (fun _ le => isActiveValidator_eq_of_activation
        (.inl eligible.2) (activityFixedEpoch_lt_of_toNat_lt later) le)
      (fun far assigned => absurd far assigned)
  · exact BlockKeeps.refl _

/-- Before Electra, the registry updates of one validator keep activity up to the fixed epoch.

Joining the queue changes only the eligibility epoch, and an ejected validator is active. -/
private theorem blockKeeps_updateRegistryEntry {index : Nat}
    (computed : updateRegistryEntry config state index = .ok after) : BlockKeeps state after := by
  simp only [updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, queued, queuedOk, marked, markedOk, computed⟩ := computed
  -- Joining the queue changes only the eligibility epoch.
  have same : queued.activationEpoch = validator.activationEpoch ∧
      queued.exitEpoch = validator.exitEpoch := by
    obtain ⟨_, rfl, -⟩ := queueForActivation_ok queuedOk
    exact ⟨rfl, rfl⟩
  have first : BlockKeeps state marked := blockKeeps_setValidatorAt found markedOk
    (fun _ _ => by simp only [isActiveValidator, same.1, same.2])
    (fun far assigned => absurd (same.2.trans far) assigned)
  split at computed
  · rename_i active
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨i, converted, exited⟩ := computed
    have indexEq : i.toNat = index := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp converted)).2
    have set : state.setValidator i queued = .ok marked := by
      simpa [setValidator_eq_setValidatorAt, indexEq] using markedOk
    refine first.trans (blockKeeps_initiateValidatorExit (fun v read _ => ?_) exited)
    obtain rfl := Except.ok.inj (read.symm.trans (getValidator_setValidator_self set))
    simp only [Bool.and_eq_true] at active
    exact activationLe_of_active active.1
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ first

/-- Activating validators that are not yet active keeps activity up to the fixed epoch.

Each must have the far-future activation epoch, or one after the fixed epoch.

An activation writes no exit. -/
private theorem blockKeeps_foldlM_activateValidator :
    ∀ {indices : List ValidatorIndex} {state after : BeaconState preset fork},
      (∀ index ∈ indices, ∀ validator, getValidator state index = .ok validator →
        validator.activationEpoch = FAR_FUTURE_EPOCH ∨
          activityFixedEpoch state < validator.activationEpoch) →
      indices.foldlM activateValidator state = .ok after → BlockKeeps state after
  | [], state, after, _, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ BlockKeeps.refl _
  | index :: rest, state, after, pending, computed => by
    rw [List.foldlM_cons, bind_ok_iff] at computed
    obtain ⟨middle, step, computed⟩ := computed
    simp only [activateValidator, bind_ok_iff, liftAccessor_ok, liftArith,
      mapError_ok_iff] at step
    obtain ⟨validator, found, activation, activationOk, set⟩ := step
    have activationEq := (computeActivationExitEpoch_ok_iff.mp activationOk).2
    -- Neither the old nor the new activation epoch is at or before the fixed epoch.
    have first : BlockKeeps state middle := blockKeeps_setValidator found set (fun _ le =>
      isActiveValidator_eq_of_activation (pending index List.mem_cons_self validator found)
        (activityFixedEpoch_lt_of_toNat_lt (by simp only [activationEq]; omega)) le)
      (fun far assigned => absurd far assigned)
    refine first.trans (blockKeeps_foldlM_activateValidator (fun other member written ok => ?_)
      computed)
    rw [activityFixedEpoch_eq_of_slot first.1.2.1]
    by_cases same : other = index
    · subst same
      rw [getValidator_setValidator_self set] at ok
      cases ok
      refine .inr (activityFixedEpoch_lt_of_toNat_lt ?_)
      simp only [activationEq]
      omega
    · rw [getValidator_setValidator_of_ne set same] at ok
      exact pending other (List.mem_cons_of_mem index member) written ok

private theorem blockKeeps_processRegistryUpdates
    (computed : processRegistryUpdates config state = .ok after) : BlockKeeps state after := by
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
  · -- Each validator in turn may join the queue and be ejected, then the queue is activated.
    obtain ⟨updated, _, updatedOk, _, activated⟩ :=
      processRegistryUpdates_ok_of_lt_electra (Nat.lt_of_not_le electra) computed
    have first := foldlM_ok_rel BlockKeeps BlockKeeps.refl BlockKeeps.trans
      (fun _ _ _ ok => blockKeeps_updateRegistryEntry ok) updatedOk
    refine first.trans (blockKeeps_foldlM_activateValidator (fun index member validator found => ?_)
      activated)
    -- The queue holds only validators whose activation epoch is still the far future.
    have queued := activationEpochAt_of_mem_activationQueue
      (updated.validators.size_le (Nat.lt_trans (Nat.lt_of_not_le electra) (by decide)))
      (List.mem_of_mem_take member)
    simp only [activationEpochAt, found, Except.map] at queued
    exact .inl (Except.ok.inj queued)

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

private theorem ExitsSame.setValidatorAt {f : Fork} {state : BeaconState preset f}
    {current after : BeaconState preset fork}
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

/-- Each stage before the payments keeps the slot and activity up to the fixed epoch.

From Altair it also assigns exits only to validators already activated.

That holds at every fork, because the stages that an earlier fork lacks keep the state. -/
private theorem blockKeeps_prefixStage {k : EpochStage} (member : k ∈ EpochStage.prefixStages)
    {a b : BeaconState preset fork} (edge : EpochStage.Edge config checks k a b) :
    BlockKeeps a b := by
  cases k <;> simp only [EpochStage.Edge] at edge
  · exact blockKeeps_processJustificationAndFinalization edge
  · split at edge
    · exact blockKeeps_processInactivityUpdates edge
    · exact edge ▸ BlockKeeps.refl _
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
      split at edge
      · exact processPendingDepositsIzar_of BlockKeeps BlockKeeps.refl
          (fun one two => one.trans two) (fun added => blockKeeps_addValidatorToRegistry added)
          (fun _ _ _ => BlockKeeps.of_validators) edge
      · exact processPendingDeposits_of BlockKeeps BlockKeeps.refl (fun one two => one.trans two)
          (fun applied => blockKeeps_applyPendingDeposit applied)
          (fun _ _ _ => BlockKeeps.of_validators) edge
    · exact edge ▸ BlockKeeps.refl _
  · split at edge
    · exact blockKeeps_processPendingConsolidations edge
    · exact edge ▸ BlockKeeps.refl _
  all_goals exact absurd member (by decide)

/-- From Altair, at every fork, each stage of an epoch keeps the slot and exit starts.

From Altair, at every fork, it also keeps activity through the fixed epoch. -/
private theorem blockKeeps_stage (altair : .altair ≤ fork) {k : EpochStage}
    {a b : BeaconState preset fork} (ok : EpochStage.action config checks k a = .ok b) :
    BlockKeeps a b := by
  have edge := EpochStage.action_cases.mp ok
  by_cases prefixed : k ∈ EpochStage.prefixStages
  · exact blockKeeps_prefixStage prefixed edge
  cases k
  case justification | inactivity | rewards | registry | slashings | eth1Reset
    | pendingDeposits | pendingConsolidations => exact absurd (by decide) prefixed
  all_goals simp only [EpochStage.Edge, altair, ↓reduceDIte] at edge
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
      -- The historical roots change no validator.
      refine ⟨StepKeeps.of_step (frame_processHistoricalRootsUpdate edge).registryGrows
        (activeStep_processHistoricalRootsUpdate edge), fun _ => ExitsStart.of_data ?_⟩
      obtain ⟨-, -, written⟩ := processHistoricalRootsUpdate_eq (Nat.lt_of_not_le early) edge
      split at written
      · obtain ⟨_, _, _, same⟩ := written
        exact congrArg (fun s => s.validators.data) same
      · rw [written]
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

/-- From Altair, any trace of epoch stages keeps the slot and exit starts.

From Altair it also keeps activity through the fixed epoch. -/
private theorem blockKeeps_epochTrace (altair : .altair ≤ fork) {stages : List EpochStage}
    (trace : EpochTrace (EpochStage.action config checks) stages state after) :
    BlockKeeps state after :=
  trace.transport BlockKeeps BlockKeeps.refl (fun a b => a.trans b)
    fun _ _ _ _ ok => blockKeeps_stage altair ok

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

/-- The epoch stages before the payments keep the slot, and activity up to the fixed epoch.

That holds at every fork. -/
theorem activeStep_epochBeforePayments
    (computed : epochBeforePayments config checks state = .ok after) : ActiveStep state after := by
  rw [epochBeforePayments_eq_run] at computed
  exact ((EpochTrace.run_ok_iff.mp computed).transport BlockKeeps BlockKeeps.refl
    (fun a b => a.trans b) fun _ member _ _ ok =>
      blockKeeps_prefixStage member (EpochStage.action_cases.mp ok)).1.2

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
  obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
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
  obtain ⟨validator, _, _, _, _, found, -, -, set₂, rfl⟩ := queuePreActivation_steps computed
  exact ((StepKeeps.of_validators : StepKeeps state _).trans
    (stepKeeps_setValidator (by exact found) (fun _ _ => by simp only [isActiveValidator])
      set₂)).trans StepKeeps.of_validators

private theorem stepKeeps_queueCompoundingExcess {electra : .pectra ≤ fork} {index : Nat}
    (computed : queueCompoundingExcess state electra index = .ok after) :
    StepKeeps state after := by
  rcases queueCompoundingExcess_cases computed with rfl | ⟨_, -, -, queueOk⟩
  · exact StepKeeps.refl _
  · exact (blockKeeps_queueExcessActiveBalance queueOk).1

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
  have epoch : getCurrentEpoch second = getCurrentEpoch first := one.frame.epochs.1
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

/-- Where a list of attestations starts, each has the attesters of an earlier state. -/
theorem getAttestingIndices_eq_of_foldlM {first last : BeaconState preset fork}
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The start `first` has the slot of `state`.
    (slotEq : first.slot = state.slot)
    -- The start `first` keeps the activity of `state` up to the current epoch of `state`.
    (active : ForkActiveKept (getCurrentEpoch state) state first)
    -- Of the RANDAO mixes, `first` differs from `state` at most at the one of its current epoch.
    (mixes : MixesKeptBut (getCurrentEpoch state) state first)
    -- The start reads the attesting sets of `state`, which exist only from PQ.
    (sets : SetsKept state first)
    {parentSlot : Slot} {attestations : List (Attestation preset fork)}
    -- The attestations, processed in order from `first`, give `last`.
    (attested :
      attestations.foldlM (processAttestation config checks · parentSlot ·) first = .ok last) :
    -- At `first`, the attesters of each attestation are those of `state`.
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
    -- The block starts its operations at `input`, from `state`.
    (started : OperationsInput config checks engine state block input)
    -- The proposer slashings of the block take `input` to `proposersDone`.
    (proposers : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    -- The attester slashings of the block take `proposersDone` to `first`.
    (slashings : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first) :
    -- The step from `state` to `first` is a step before votes.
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

/-- Where the attestations of a block start, each has the attesters of the state before it. -/
theorem getAttestingIndices_attestationsStart
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {engine : ExecutionEngine preset fork} {state : BeaconState preset fork}
    {block : BeaconBlock preset fork}
    {input proposersDone first last : BeaconState preset fork}
    -- The block starts its operations at `input`, from `state`.
    (started : OperationsInput config checks engine state block input)
    -- The proposer slashings of the block take `input` to `proposersDone`.
    (proposers : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    -- The attester slashings of the block take `proposersDone` to `first`.
    (slashings : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first)
    -- The attestations of the block, processed in order from `first`, give `last`.
    (attested : block.body.attestations.data.toList.foldlM
      (processAttestation config checks · state.latestBlockHeader.slot ·) first = .ok last)
    {attestation : Attestation preset fork}
    -- The attestation is one of the block.
    (member : attestation ∈ block.body.attestations.data.toList) :
    -- At `first`, its attesters are those of `state`.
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

/-- A block runs its attestations in order, between two block frames. -/
theorem processBlock_attestationSplit
    -- There are more than `MIN_SEED_LOOKAHEAD + 2` epochs of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {block : BeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- From `state` to some `first` is a block frame.
    ∃ first last, BlockFrame state first ∧
      -- At `first`, the attesters of each attestation are those of `state`.
      (∀ attestation ∈ block.body.attestations.data,
        getAttestingIndices first attestation = getAttestingIndices state attestation) ∧
      -- The attestations, processed in order from `first`, give `last`.
      block.body.attestations.data.toList.foldlM
        (processAttestation config checks · state.latestBlockHeader.slot ·) first = .ok last ∧
      -- From `last` to `after` is a block frame.
      BlockFrame last after := by
  obtain ⟨input, proposersDone, first, last, started, proposers, slashings, attested, tail⟩ :=
    processBlock_folds computed
  exact ⟨first, last, (beforeVotes_attestationsStart started proposers slashings).frame,
    fun _ member => getAttestingIndices_attestationsStart apart started proposers slashings
      attested (Array.mem_toList_iff.mpr member), attested, tail⟩

/-- A state at which a block runs an attestation is a frame of the state before the block. -/
theorem kept_attestationsPrefix {engine : ExecutionEngine preset fork}
    {state : BeaconState preset fork} {block : BeaconBlock preset fork}
    {input proposersDone first mid : BeaconState preset fork}
    -- The block starts its operations at `input`, from `state`.
    (started : OperationsInput config checks engine state block input)
    -- The proposer slashings of the block take `input` to `proposersDone`.
    (proposers : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposersDone)
    -- The attester slashings of the block take `proposersDone` to `first`.
    (slashings : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposersDone = .ok first)
    {parentSlot : Slot} {earlier : List (Attestation preset fork)}
    -- Any attestations, such as those of the block that run before it.
    (attested : earlier.foldlM (processAttestation config checks · parentSlot ·) first = .ok mid) :
    -- From `state` to `mid` is a frame.
    Frame state mid ∧
      -- It keeps activity up to the fixed epoch.
      ActiveKept (activityFixedEpoch state) state mid ∧
      -- It writes at most the RANDAO mix of the current epoch.
      MixesKeptBut (getCurrentEpoch state) state mid := by
  let Votes := fun (s t : BeaconState preset fork) =>
    Frame s t ∧ StepKeeps s t ∧ MixesKeptBut (getCurrentEpoch s) s t
  have votesTrans : ∀ {s m t}, Votes s m → Votes m t → Votes s t := fun {s m _} one two => by
    have epoch : getCurrentEpoch m = getCurrentEpoch s := one.1.epochs.1
    exact ⟨one.1.trans two.1, one.2.1.trans two.2.1,
      fun other apart => (two.2.2 other (epoch ▸ apart)).trans (one.2.2 other apart)⟩
  have head := beforeVotes_attestationsStart started proposers slashings
  -- An attestation writes only flags and balances, so it keeps the mixes.
  have votes := foldlM_ok_rel Votes (fun s => ⟨Frame.refl s, StepKeeps.refl s, fun _ _ => rfl⟩)
    votesTrans (fun _ _ _ ok => ⟨frame_processAttestation ok, stepKeeps_processAttestation ok,
      fun _ _ => by rw [(payloadInputs_processAttestation ok).randaoMixes]⟩) attested
  have all := votesTrans ⟨head.frame.toFrame, head.step, head.mixes⟩ votes
  exact ⟨all.1, all.2.1.2.2, all.2.2⟩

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
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, -, rfl⟩ := computed
    exact absurd beforePq (by dsimp only; decide)
  all_goals
    simp only [upgradeNext] at computed
    cases computed

/-- An upgrade that reaches the tag `.pq` is the direct upgrade of a Heze state to Izar. -/
theorem upgradeNext_toPq {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (pq : .pq ≤ post.val.fork) :
    ∃ (state : BeaconState preset .hegota) (upgraded : BeaconState preset .pq),
      pre = ⟨.hegota, state⟩ ∧ post.val = ⟨.pq, upgraded⟩ ∧
        upgradeToIzar1880 config state = .ok upgraded := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact ⟨state, _, rfl, rfl, upgraded⟩
  case phase0 | dencun | pectra | fusaka | glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, -, rfl⟩ := computed
    exact absurd pq (by dsimp only; decide)
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact absurd pq (by dsimp only; decide)
  all_goals
    simp only [upgradeNext] at computed
    cases computed

/-- The upgrade to Izar is due only at the Izar fork epoch. -/
theorem upgradeDue_izar_epoch {heze : BeaconState preset .hegota}
    (due : upgradeDue config ⟨.hegota, heze⟩ = true) :
    getCurrentEpoch heze = config.IZAR_FORK_EPOCH := by
  simp only [upgradeDue, Config.nextConsensusFork, Option.any_some, Bool.and_eq_true,
    beq_iff_eq] at due
  exact due.2

/-- The direct upgrade to Izar adds at most one validator for each pending deposit.

It also gives the slashed flag and the epochs of each old validator.

`upgradeNext_validators_of_pq` explains them. -/
theorem upgradeToIzar1880_validators {pre : BeaconState preset .hegota}
    -- The upgrade from Heze takes `pre` to `post` at Izar.
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) :
    -- The current epoch of `pre` plus the unregistered withdrawal delay fits 64 bits.
    (getCurrentEpoch pre).toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
        2 ^ 64 ∧
      -- The upgrade keeps every validator of `pre`.
      (pre.validators.data.size ≤ post.validators.data.size ∧
        -- It adds at most one validator for each pending deposit of `pre`.
        post.validators.data.size ≤
          pre.validators.data.size + (pre.pendingDeposits (by decide)).data.size) ∧
      -- Take a validator `v` of `pre` and the validator `w` at its index after the upgrade.
      ∀ (i : Nat) (v w : Validator), pre.validators.data[i]? = some v →
        post.validators.data[i]? = some w →
        -- A legacy validator takes the exit dates of the upgrade, and any other keeps its own.
        let dates := if IzarUpgrade.legacy v w then
          legacyValidatorExit (getCurrentEpoch pre)
            (getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) v v
          else v
        -- The upgrade keeps the slashed flag.
        w.slashed = v.slashed ∧
          -- It keeps the epoch of activation eligibility.
          w.activationEligibilityEpoch = v.activationEligibilityEpoch ∧
          -- It keeps the activation epoch.
          w.activationEpoch = v.activationEpoch ∧
          -- The exit and withdrawable epochs are those dates.
          w.exitEpoch = dates.exitEpoch ∧ w.withdrawableEpoch = dates.withdrawableEpoch := by
  have grown := upgradeToIzar1880_validators_size ok
  simp only [upgradeToIzar1880, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨epoch, epochOk, vs, vsOk, ⟨builders, payments, withdrawals⟩, -, first, firstOk, moved,
    movedOk, partials, -, exited, exitedOk, applied, leftoversOk, updated, updatedOk, sets, setsOk,
    lookahead, -, window, -, rfl⟩ := ok
  have current : epoch = getCurrentEpoch pre := by
    simp only [liftArith, mapError_ok_iff] at epochOk
    exact UInt64.toNat_inj.mp <|
      (Uint64.divChecked_ok_iff.mp epochOk).2.trans (getCurrentEpoch_toNat pre).symm
  subst current
  -- The registry starts as the converted records, and the consolidations move only balances.
  have firstEq : first.validators.data = vs.map IzarUpgrade.record := by
    unfold IzarUpgrade.initial at firstOk
    dsimp only at firstOk
    split at firstOk
    · cases firstOk
      rfl
    · cases firstOk
  have movedEq : moved.validators = first.validators := by
    simp only [processConsolidations, processConsolidationsWith, bind_ok_iff] at movedOk
    obtain ⟨_, -, folded⟩ := movedOk
    refine foldlM_ok_invariant (fun s => s.validators = first.validators) ?_ rfl folded
    rintro s ⟨source, target⟩ t held step
    simp only [bind_ok_iff] at step
    obtain ⟨_, -, _, -, step⟩ := step
    split at step
    · exact (applyConsolidation_validators step).trans held
    · cases step
      exact held
  -- The sum of the upgrade epoch and the delay fits, and only legacy validators take new dates.
  simp only [initiateLegacyValidatorExits, bind_ok_iff, liftArith, mapError_ok_iff] at exitedOk
  obtain ⟨withdrawable, sumOk, exitedOk⟩ := exitedOk
  obtain ⟨fits, sum⟩ := Uint64.addChecked_ok_iff.mp sumOk
  obtain rfl : withdrawable =
      getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY :=
    UInt64.toNat_inj.mp (by rw [sum, UInt64.toNat_add, Nat.mod_eq_of_lt fits])
  obtain ⟨exitedSize, exits⟩ := legacyValidatorExitsWith_ok_iff.mp exitedOk
  have setsEq : sets.validators.data = updated.validators.data := by
    rw [upgradeAttestingSets_frame setsOk]
  have movedSize : moved.validators.data.size = pre.validators.data.size := by
    rw [movedEq, firstEq, Array.size_map, upgradeValidatorsToIzar_size vsOk]
  refine ⟨fits, grown, fun i v w found read => ?_⟩
  change sets.validators.data[i]? = some w at read
  rw [setsEq] at read
  have inside : i < moved.validators.data.size := by
    rw [movedSize]
    exact (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨old, oldFound, notLegacy, isLegacy⟩ := exits i inside
  obtain rfl := Option.some.inj (found.symm.trans oldFound)
  have exitInside : i < exited.size := by omega
  -- The leftover deposits keep this validator, and the final pass writes only its balance.
  have appliedEq : applied.validators.data[i]? = some (exited[i]'exitInside) :=
    ((IzarUpgrade.processLegacyDeposits_frame leftoversOk).getElem? exitInside).trans
      (Array.getElem?_eq_getElem exitInside)
  obtain ⟨_, balance, _, _, -, written, -⟩ :=
    (IzarEffectiveBalance.processEffectiveBalanceUpdates_ok updatedOk).2 i
      (exited[i]'exitInside) appliedEq
  obtain rfl := Option.some.inj (read.symm.trans written)
  -- The converted record has the flag and the dates of the Heze validator.
  have vsInside : i < vs.size := by
    rw [upgradeValidatorsToIzar_size vsOk]
    exact (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨-, -, -, slashed, eligibility, activation, exit, withdraw⟩ :=
    upgradeValidatorsToIzar_fields vsOk found (Array.getElem?_eq_getElem vsInside)
  have recorded : moved.validators.data[i] = IzarUpgrade.record vs[i] := by
    simp only [movedEq, firstEq, Array.getElem_map]
  rw [recorded] at notLegacy isLegacy
  clear written
  generalize exited[i]'(by omega) = e at notLegacy isLegacy ⊢
  -- An exit keeps the key, so the test for a legacy validator gives the same result after it.
  cases legacy : IzarUpgrade.legacy v (IzarUpgrade.record vs[i]) with
  | false =>
    obtain rfl := notLegacy legacy
    have test : IzarUpgrade.legacy v
        { IzarUpgrade.record vs[i] with effectiveBalance := balance } = false := legacy
    simp only [test, Bool.false_eq_true, ↓reduceIte]
    exact ⟨slashed, eligibility, activation, exit, withdraw⟩
  | true =>
    obtain rfl := isLegacy legacy
    have test : IzarUpgrade.legacy v { legacyValidatorExit (getCurrentEpoch pre)
        (getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) v
        (IzarUpgrade.record vs[i]) with effectiveBalance := balance } = true := by
      unfold legacyValidatorExit
      repeat' split
      all_goals exact legacy
    simp only [test, ↓reduceIte]
    unfold legacyValidatorExit
    repeat' split
    all_goals first
      | exact ⟨slashed, eligibility, activation, exit, withdraw⟩
      | exact ⟨slashed, eligibility, activation, rfl, rfl⟩

/-- The upgrade to Izar starts from Heze and sets the dates of each validator there.

It may add validators at the end of the registry, at most one for each pending deposit.

It keeps the slashed flag and both activation epochs.

A validator whose new key is the one derived from its BLS key is a legacy validator.

It takes the exit and withdrawable epochs of `legacyValidatorExit`; any other keeps its own.

The upgrade also writes keys, addresses, thresholds and balances, which this theorem leaves out. -/
theorem upgradeNext_validators_of_pq {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    -- The next upgrade takes `pre` to `post`, at Izar or later.
    (computed : upgradeNext config checks pre = .ok post) (pq : .pq ≤ post.val.fork) :
    -- The state `pre` is a Heze state `state`.
    ∃ state : BeaconState preset .hegota, pre = ⟨.hegota, state⟩ ∧
      -- The current epoch of `state` plus the unregistered withdrawal delay fits 64 bits.
      (getCurrentEpoch state).toNat +
          config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 ∧
      -- The upgrade keeps every validator of `state`.
      (state.validators.data.size ≤ post.val.state.validators.data.size ∧
        -- It adds at most one validator for each pending deposit of `state`.
        post.val.state.validators.data.size ≤
          state.validators.data.size + (state.pendingDeposits (by decide)).data.size) ∧
      -- Take a validator `v` of `state` and the validator `w` at its index after the upgrade.
      ∀ (i : Nat) (v w : Validator), state.validators.data[i]? = some v →
        post.val.state.validators.data[i]? = some w →
        -- A legacy validator takes the exit dates of the upgrade, and any other keeps its own.
        let dates := if IzarUpgrade.legacy v w then
          legacyValidatorExit (getCurrentEpoch state)
            (getCurrentEpoch state + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) v v
          else v
        -- The upgrade keeps the slashed flag.
        w.slashed = v.slashed ∧
          -- It keeps the epoch of activation eligibility.
          w.activationEligibilityEpoch = v.activationEligibilityEpoch ∧
          -- It keeps the activation epoch.
          w.activationEpoch = v.activationEpoch ∧
          -- The exit and withdrawable epochs are those dates.
          w.exitEpoch = dates.exitEpoch ∧ w.withdrawableEpoch = dates.withdrawableEpoch := by
  obtain ⟨state, upgraded, rfl, reached, ok⟩ := upgradeNext_toPq computed pq
  refine ⟨state, rfl, ?_⟩
  rw [reached]
  exact upgradeToIzar1880_validators ok

/-- What the upgrade to Izar gives each validator that it adds, one of a leftover deposit.

It is not slashed and never activates, and it has exited at the upgrade epoch. -/
theorem upgradeNext_new_of_pq {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    -- The next upgrade takes `pre` to `post`, at Izar or later.
    (computed : upgradeNext config checks pre = .ok post) (pq : .pq ≤ post.val.fork) {i : Nat}
    -- The index `i` is past the registry of `pre`.
    (new : pre.state.validators.data.size ≤ i) {w : Validator}
    -- The validator at `i` after the upgrade is `w`.
    (found : post.val.state.validators.data[i]? = some w) :
    -- It is not slashed, and it is never eligible for activation.
    w.slashed = false ∧ w.activationEligibilityEpoch = FAR_FUTURE_EPOCH ∧
      -- It never activates, and it exits at the current epoch of `pre`.
      w.activationEpoch = FAR_FUTURE_EPOCH ∧ w.exitEpoch = getCurrentEpoch pre.state ∧
      -- It can withdraw at that epoch plus the withdrawal delay, which does not overflow.
      Uint64.addChecked (getCurrentEpoch pre.state) config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY =
        .ok w.withdrawableEpoch := by
  obtain ⟨state, upgraded, rfl, reached, ok⟩ := upgradeNext_toPq computed pq
  rw [reached] at found
  obtain ⟨_, _, _, -, delay, rfl⟩ := upgradeToIzar1880_new ok new found
  exact ⟨rfl, rfl, rfl, rfl, delay⟩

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
    have epoch := (frame_processBlock blockOk).epochs.1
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

/-- Before Izar, two runs of chain steps from one shared state list the same active validators.

That holds in each epoch up to the fixed epoch of the shared state.

That epoch is its current epoch plus `MAX_SEED_LOOKAHEAD`, capped at `2^64 - 1`. -/
theorem getActiveValidatorIndices_eq_of_chainSteps {shared left right : ForkedBeaconState preset}
    (toLeft : Relation.ReflTransGen (ChainStep config checks) shared left)
    (toRight : Relation.ReflTransGen (ChainStep config checks) shared right)
    (leftBefore : left.fork < .izar) (rightBefore : right.fork < .izar) {epoch : Epoch}
    (fixed : epoch ≤ activityFixedEpoch shared.state) :
    getActiveValidatorIndices left.state epoch = getActiveValidatorIndices right.state epoch := by
  have leftPq : left.fork < .pq := Nat.lt_trans leftBefore (by decide)
  have rightPq : right.fork < .pq := Nat.lt_trans rightBefore (by decide)
  have shared : shared.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps toLeft) leftPq
  -- Each run keeps the activity of the shared state up to its fixed epoch.
  rw [(activeKept_of_chainSteps_of_beforePq toLeft leftBefore).getActiveValidatorIndices_eq fixed
      shared leftPq,
    (activeKept_of_chainSteps_of_beforePq toRight rightBefore).getActiveValidatorIndices_eq fixed
      shared rightPq]

/-- Two states that chain steps reach from one state have the same count of committees per slot.

Both states are before Izar, since from PQ the count reads the attesting sets.

The epoch must be at most the current epoch of the common state plus `MAX_SEED_LOOKAHEAD`.

That bound is capped at `2^64 - 1`. -/
theorem getCommitteeCountPerSlot_eq_of_chainSteps {base duty last : ForkedBeaconState preset}
    {epoch : Epoch} (fixed : epoch ≤ activityFixedEpoch base.state)
    (toDuty : Relation.ReflTransGen (ChainStep config checks) base duty)
    (toLast : Relation.ReflTransGen (ChainStep config checks) base last)
    (dutyBefore : duty.fork < .izar) (lastBefore : last.fork < .izar) :
    getCommitteeCountPerSlot last.state epoch = getCommitteeCountPerSlot duty.state epoch := by
  have dutyPq : duty.fork < .pq := Nat.lt_trans dutyBefore (by decide)
  have lastPq : last.fork < .pq := Nat.lt_trans lastBefore (by decide)
  have basePq : base.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps toDuty) dutyPq
  exact ((activeKept_of_chainSteps_of_beforePq toLast lastBefore).getCommitteeCountPerSlot_eq
      fixed basePq lastPq).trans
    ((activeKept_of_chainSteps_of_beforePq toDuty dutyBefore).getCommitteeCountPerSlot_eq
      fixed basePq dutyPq).symm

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

/-- From Altair, an epoch assigns an exit only to a validator activated by its start. -/
private theorem exitsOr_processEpochAltair {altair : .altair ≤ fork}
    (ok : processEpochAltair config checks state altair = .ok after) : ExitsOr state after :=
  fun i v w found read far assigned =>
    .inl ((blockKeeps_processEpochAltair ok).2 altair i v w found read far assigned)

/-- One slot assigns exits as `ExitsOr` states, from Altair. -/
private theorem exitsOr_advanceSlot (altair : .altair ≤ fork)
    (computed : advanceSlot config checks state = .ok after) : ExitsOr state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have first : BlockKeeps state run.cached :=
    BlockKeeps.of_validators (by rw [cachedEq]) (by rw [cachedEq])
  obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
  · rw [processEpoch_of_altair altair] at epochedOk
    intro i v w read later unset assigned
    simpa [getCurrentEpoch, cachedEq] using exitsOr_processEpochAltair epochedOk i v w
      (by simpa [cachedEq] using read) later unset assigned
  · rw [AdvanceSlotRun.result, same]
    have starts : ExitsStart state run.cached := first.2 altair
    exact fun i v w read later unset assigned => .inl (starts i v w read later unset assigned)

/-- From Electra, an upgrade that ends before Izar keeps the validators as the same sequence.

The upgrade to Izar assigns them as `upgradeNext_validators_of_pq` states. -/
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
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, -, rfl⟩ := computed
    exact absurd beforePq (by dsimp only; decide)
  all_goals
    simp only [upgradeNext] at computed
    cases computed

/-- A state with the validators of another keeps every exit. -/
private theorem ExitsSame.of_data {f g : Fork} {a : BeaconState preset f} {b : BeaconState preset g}
    (same : b.validators.data = a.validators.data) : ExitsSame a b :=
  fun _ w read => ⟨w, by rw [← same]; exact read, rfl⟩

/-- Keeping every exit across two steps keeps every exit across both. -/
private theorem ExitsSame.trans {f g h : Fork} {a : BeaconState preset f}
    {b : BeaconState preset g} {c : BeaconState preset h} (one : ExitsSame a b)
    (two : ExitsSame b c) : ExitsSame a c := by
  intro j w read
  obtain ⟨v, found, equal⟩ := two j w read
  obtain ⟨u, found', equal'⟩ := one j v found
  exact ⟨u, found', equal.trans equal'⟩

/-- Queueing a validator that is not yet active, at the Electra upgrade, keeps every exit. -/
private theorem ExitsSame.queuePreActivation {f : Fork} {first : BeaconState preset f}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (kept : ExitsSame first state) (computed : queuePreActivation state electra index = .ok after) :
    ExitsSame first after := by
  obtain ⟨validator, _, _, _, _, found, -, -, set₂, rfl⟩ :=
    Consensus.queuePreActivation_steps computed
  rw [getValidator_eq_getValidatorAt] at found
  rw [setValidator_eq_setValidatorAt] at set₂
  -- The validator write keeps its exit epoch; the last write changes only the pending deposits.
  have written := ExitsSame.setValidatorAt (old := validator) (set := set₂)
    (kept := by exact kept) (found := by exact found) (same := by rfl)
  exact written

/-- Queueing the excess balance of a validator, at the Electra upgrade, keeps every exit. -/
private theorem ExitsSame.queueCompoundingExcess {f : Fork} {first : BeaconState preset f}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {index : Nat}
    (kept : ExitsSame first state)
    (computed : queueCompoundingExcess state electra index = .ok after) :
    ExitsSame first after := by
  rcases queueCompoundingExcess_cases computed with rfl | ⟨_, -, -, queued⟩
  · exact kept
  · obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes queued
    exact kept

/-- The upgrade to Electra keeps every exit. -/
private theorem upgradeToElectra_exitsSame {pre : BeaconState preset .dencun}
    {after : BeaconState preset .pectra} (computed : upgradeToElectra config pre = .ok after) :
    ExitsSame pre after := by
  simp only [upgradeToElectra, bind_ok_iff] at computed
  obtain ⟨_, -, _, -, _, -, _, -, middle, queued, compounded⟩ := computed
  refine foldlM_ok_invariant (ExitsSame pre)
    (fun _ _ _ before step => before.queueCompoundingExcess step)
    (foldlM_ok_invariant (ExitsSame pre)
      (fun _ _ _ before step => before.queuePreActivation step) ?_ queued) compounded
  -- The fields carry over, so each validator is the one at its position before.
  intro j w read
  exact ⟨w, by simpa [carryFields, carryRooted] using read, rfl⟩

/-- From Altair, an upgrade that ends before Izar keeps every exit. -/
private theorem upgradeNext_exitsSame {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (altair : .altair ≤ pre.fork) (computed : upgradeNext config checks pre = .ok post)
    (beforePq : post.val.fork < .izar) :
    ExitsSame pre.state post.val.state := by
  by_cases electra : .pectra ≤ pre.fork
  · exact ExitsSame.of_data (upgradeNext_validators_of_electra electra computed beforePq)
  obtain ⟨fork, state⟩ := pre
  change .altair ≤ fork at altair
  change ¬ .pectra ≤ fork at electra
  cases fork
  case phase0 => exact absurd altair (by decide)
  case pectra | fusaka | glamsterdam | hegota | izar | pq => exact absurd (by decide) electra
  case dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeToElectra_exitsSame upgraded
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    intro j w read
    exact ⟨w, by simpa [carryFields, carryRooted] using read, rfl⟩
  -- Every other fork either comes before Altair or has no upgrade.
  all_goals
    first
    | exact absurd altair (by decide)
    | simp [upgradeNext, throw, throwThe, MonadExceptOf.throw] at computed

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

From Altair it assigns exits as `ExitsOr` states. -/
private theorem BlockExits.of_blockKeeps (altair : .altair ≤ fork) (keeps : BlockKeeps state after)
    (marks : MarksKept state after) : BlockExits state after :=
  ⟨keeps.1.2.1, marks, fun i v w found read far assigned =>
    .inl (keeps.2 altair i v w found read far assigned)⟩

private theorem blockExits_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    BlockExits state after := by
  rcases withdrawalRequest_cases computed with rfl | ⟨_, _, accepted, exited⟩ |
    ⟨_, _, _, _, withdrawn⟩
  · exact BlockExits.refl _
  · refine BlockExits.of_blockKeeps (Nat.le_trans (by decide) electra)
      (blockKeeps_initiateValidatorExit (fun v read _ => ?_) exited)
      (marksKept_initiateValidatorExit exited)
    rw [getValidator_eq_ok_iff.mpr accepted.found] at read
    obtain rfl := Except.ok.inj read
    exact activationLe_of_active (isActiveValidator_of_canRequestWithdrawal accepted.allowed)
  · exact BlockExits.of_blockKeeps (Nat.le_trans (by decide) electra)
      (blockKeeps_requestPartialWithdrawal withdrawn)
      (marksKept_requestPartialWithdrawal withdrawn)

private theorem blockExits_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    BlockExits state after :=
  have altair : .altair ≤ fork := Nat.le_trans (by decide) gloas
  processParentExecutionPayload_step_of BlockExits BlockExits.refl (fun one two => one.trans two)
    (fun frame same => ⟨frame.slot, MarksKept.of_data (by rw [same]),
      fun _ _ _ found read far assigned => by
        rw [same] at read
        obtain rfl := Option.some.inj (found.symm.trans read)
        exact absurd far assigned⟩)
    (fun ok => blockExits_processWithdrawalRequest ok)
    (fun ok => BlockExits.of_blockKeeps altair (blockKeeps_processConsolidationRequest ok)
      (marksKept_processConsolidationRequest ok)) computed

/-- From Altair, a block assigns exits as `ExitsOr` states, at every fork. -/
private theorem blockExits_processBlock (altair : .altair ≤ fork) {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    BlockExits state after := by
  obtain ⟨run, rfl⟩ := processBlock_ok computed
  -- Only the parent payload runs execution requests, which exit validators that may request it.
  have head := (OperationsInput.of_run run.input).step_of BlockExits BlockExits.refl
    (fun one two => one.trans two)
    (fun _ ok => blockExits_processParentExecutionPayload ok)
    (fun ok => BlockExits.of_blockKeeps altair (blockKeeps_processBlockHeader ok)
      (marksKept_processBlockHeader ok))
    (fun _ ok => BlockExits.of_blockKeeps altair (blockKeeps_processBlockExecution ok)
      (marksKept_processBlockExecution ok))
    (fun ok => BlockExits.of_blockKeeps altair (blockKeeps_processRandao ok)
      (marksKept_processRandao ok))
    (fun _ ok => BlockExits.of_blockKeeps altair (blockKeeps_processEth1Data ok)
      (marksKept_processEth1Data ok))
  have tail : BlockExits run.operated run.result := run.syncedStep_of BlockExits BlockExits.refl
    fun _ synced => BlockExits.of_blockKeeps altair (blockKeeps_processSyncAggregate synced)
      (by obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced; exact MarksKept.of_data)
  exact head.trans <| (BlockExits.of_blockKeeps altair
    (blockKeeps_processOperations run.operatedOk)
    (marksKept_processOperations run.operatedOk)).trans tail

/-- A prefix of the upgrades due at a slot, including the empty prefix. -/
def DueUpgradePrefix (config : Config) (checks : SignatureChecks) :
    ForkedBeaconState preset → ForkedBeaconState preset → Prop :=
  Relation.ReflTransGen fun a b => upgradeDue config a = true ∧
    ∃ h : a.fork < b.fork, upgradeNext config checks a = .ok ⟨b, h⟩

/-- From Altair, a chain step assigns an exit to a validator in one of three ways.

The validator is activated by the start epoch of the step.

Or the slot advances to the Izar upgrade, which exits the validator at the upgrade epoch.

The upgrade does so only for a validator with the XMSS key derived from its BLS key.

Or from PQ the validator has no activation epoch, as an unseated entrant that exits has.

A validator not activated by the start epoch may still have an activation scheduled later. -/
private theorem ChainStep.exit_assigned_activated_cases {forked after : ForkedBeaconState preset}
    -- The fork of `forked` is Altair or later, and a step leads from it to `after`.
    (altair : .altair ≤ forked.fork) (step : ChainStep config checks forked after)
    -- The registry of `forked` holds `v` at the position `i`.
    {i : Nat} {v w : Validator} (before : forked.state.validators.data[i]? = some v)
    -- The registry of `after` holds `w` there, and the exit of `v` is not assigned.
    (later : after.state.validators.data[i]? = some w) (unset : v.exitEpoch = FAR_FUTURE_EPOCH)
    -- The exit of `w` is assigned.
    (set : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- Either `v` activates by the current epoch of `forked`.
    v.activationEpoch ≤ getCurrentEpoch forked.state ∨
      -- Or the step crosses into Izar, with the three states below on the way.
      (∃ (advanced : BeaconState preset forked.fork) (heze : BeaconState preset .hegota)
          (upgraded : BeaconState preset .pq),
        -- The slot leads from `forked` to `advanced`.
        advanceSlot config checks forked.state = .ok advanced ∧
          -- Upgrades due at that slot lead from `advanced` to the Heze state `heze`.
          DueUpgradePrefix config checks ⟨forked.fork, advanced⟩ ⟨.hegota, heze⟩ ∧
          -- The next upgrade is due at `heze`.
          upgradeDue config ⟨.hegota, heze⟩ = true ∧
          -- The step starts before Izar and ends at Izar or later.
          forked.fork < .izar ∧ .izar ≤ after.fork ∧
          -- The upgrade to Izar takes `heze` to `upgraded`.
          upgradeToIzar1880 config heze = .ok upgraded ∧
          -- The exit epoch of `w` is the current epoch of `heze`.
          w.exitEpoch = getCurrentEpoch heze) ∨
      -- Or the step starts at Izar or later, and `v` has no assigned activation epoch.
      (.izar ≤ forked.fork ∧ v.activationEpoch = FAR_FUTURE_EPOCH) := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    have starts := exitsOr_advanceSlot altair advancedOk
    -- Before Izar the upgrades keep every exit, and the upgrade to Izar assigns them once.
    have reached := processUpgrades_induction_due
      (property := fun upgraded =>
        (forked.fork ≤ upgraded.fork ∧ .altair ≤ upgraded.fork ∧
          ExitsSame advanced upgraded.state ∧
          DueUpgradePrefix config checks ⟨forked.fork, advanced⟩ upgraded) ∨
        ∃ (heze : BeaconState preset .hegota) (post : BeaconState preset .pq),
          forked.fork ≤ .hegota ∧ .izar ≤ upgraded.fork ∧
            upgradeToIzar1880 config heze = .ok post ∧
            upgraded.state.validators.data = post.validators.data ∧
            ExitsSame advanced heze ∧
            DueUpgradePrefix config checks ⟨forked.fork, advanced⟩ ⟨.hegota, heze⟩ ∧
            upgradeDue config ⟨.hegota, heze⟩ = true)
      (fun {pre post} due holds stepOk => by
        rcases holds with ⟨grows, kept, exits, path⟩ |
          ⟨heze, done, early, izar, ok, same, exits, path, hezeDue⟩
        · by_cases beforeIzar : post.val.fork < .izar
          · exact .inl ⟨Nat.le_trans grows (Nat.le_of_lt post.2),
              Nat.le_trans kept (Nat.le_of_lt post.2),
              exits.trans (upgradeNext_exitsSame kept stepOk beforeIzar),
              Relation.ReflTransGen.tail path ⟨due, post.property, stepOk⟩⟩
          · by_cases started : .izar ≤ pre.fork
            · -- No upgrade starts from Izar.
              exact .inl ⟨Nat.le_trans grows (Nat.le_of_lt post.2),
                Nat.le_trans kept (Nat.le_of_lt post.2),
                exits.trans (ExitsSame.of_data (upgradeNext_validators_of_izar_le stepOk started)),
                Relation.ReflTransGen.tail path ⟨due, post.property, stepOk⟩⟩
            · have crossed : .izar ≤ post.val.fork := Nat.le_of_not_lt beforeIzar
              obtain ⟨heze, done, rfl, reachedEq, ok⟩ :=
                upgradeNext_toPq stepOk (upgradeNext_pq_of_izar_le stepOk crossed)
              exact .inr ⟨heze, done, grows, crossed, ok,
                by rw [reachedEq], exits, path, due⟩
        · exact .inr ⟨heze, done, early, Nat.le_trans izar (Nat.le_of_lt post.2), ok,
            (upgradeNext_validators_of_izar_le stepOk izar).trans same, exits, path,
            hezeDue⟩)
      (forked := (⟨_, advanced⟩ : ForkedBeaconState preset))
      (.inl ⟨Nat.le_refl _, altair, ExitsSame.of_data rfl, Relation.ReflTransGen.refl⟩)
      upgraded
    rcases reached with ⟨-, -, exits, -⟩ |
      ⟨heze, post, early, izar, ok, same, exits, path, due⟩
    · -- The exits are those of the advanced state, whose exits start from activity.
      obtain ⟨z, middle, equal⟩ := exits i w later
      exact (starts i v z before middle unset fun far => set (equal.trans far)).elim .inl
        fun unactivated => .inr (.inr unactivated)
    rw [same] at later
    -- A validator of a leftover deposit exits at the upgrade epoch.
    by_cases inside : i < heze.validators.data.size
    case neg =>
      obtain ⟨_, _, _, -, -, rfl⟩ := upgradeToIzar1880_new ok (Nat.le_of_not_lt inside) later
      exact .inr (.inl ⟨advanced, heze, post, advancedOk, path, due,
        Nat.lt_of_le_of_lt early (by decide), izar, ok, rfl⟩)
    by_cases still : heze.validators.data[i].exitEpoch = FAR_FUTURE_EPOCH
    · -- With no exit before it, the upgrade exits the validator at the upgrade epoch.
      have dates := (upgradeToIzar1880_validators ok).2.2 i _ _
        (Array.getElem?_eq_getElem inside) later
      have lowered : w.exitEpoch = getCurrentEpoch heze := by
        have exit := dates.2.2.2.1
        unfold legacyValidatorExit at exit
        split at exit
        · -- A legacy validator keeps its unset exit, or exits at the upgrade epoch.
          split at exit
          · exact absurd (exit.trans still) set
          split at exit
          · exact absurd (exit.trans still) set
          exact exit
        · exact absurd (exit.trans still) set
      exact .inr (.inl ⟨advanced, heze, post, advancedOk, path, due,
        Nat.lt_of_le_of_lt early (by decide), izar, ok, lowered⟩)
    · obtain ⟨z, middle, equal⟩ := exits i _ (Array.getElem?_eq_getElem inside)
      exact (starts i v z before middle unset fun far => still (equal.trans far)).elim .inl
        fun unactivated => absurd unactivated.1
          (Nat.not_le_of_lt (Nat.lt_of_le_of_lt early (by decide)))
  | block engine signed validateResult computed =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps computed
    rcases (blockExits_processBlock altair run.processedOk).exits i v w before later unset set
      with le | ⟨pq, far⟩
    · exact .inl le
    · exact .inr (.inr ⟨pq, far⟩)

/-- From Altair, a chain step assigns an exit only in one of two ways.

It assigns it to a validator activated by its start epoch.

Or the step reaches Izar, and one of two cases holds.

In the first, the validator after the step is a `PqUnqueuedExit`.

The upgrade to Izar gives one when it lowers an exit to the Izar fork epoch.

In the second, the validator had no assigned activation before the step. -/
theorem ChainStep.exit_assigned_activated {forked after : ForkedBeaconState preset}
    -- The fork of `forked` is Altair or later, and a step leads from it to `after`.
    (altair : .altair ≤ forked.fork) (step : ChainStep config checks forked after)
    -- The registry of `forked` holds `v` at the position `i`.
    {i : Nat} {v w : Validator} (before : forked.state.validators.data[i]? = some v)
    -- The registry of `after` holds `w` there, and the exit of `v` is not assigned.
    (later : after.state.validators.data[i]? = some w) (unset : v.exitEpoch = FAR_FUTURE_EPOCH)
    -- The exit of `w` is assigned.
    (set : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    -- Either `v` activates by the current epoch of `forked`.
    v.activationEpoch ≤ getCurrentEpoch forked.state ∨
      -- Or the step ends at Izar or later, and one of two facts holds.
      (.izar ≤ after.fork ∧
        -- The exit of `w` is outside the exit queue, or `v` has no assigned activation epoch.
        (PqUnqueuedExit config w ∨ v.activationEpoch = FAR_FUTURE_EPOCH)) := by
  rcases step.exit_assigned_activated_cases altair before later unset set with activated |
    ⟨_, heze, _, -, -, due, -, reached, -, lowered⟩ | ⟨pq, unactivated⟩
  · exact .inl activated
  · -- The upgrade to Izar is due at the first slot of the Izar fork epoch.
    have epoch : getCurrentEpoch heze = config.IZAR_FORK_EPOCH := upgradeDue_izar_epoch due
    exact .inr ⟨reached, .inl (.inr (.inl (lowered.trans epoch)))⟩
  · exact .inr ⟨Nat.le_trans pq step.fork_le, .inr unactivated⟩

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

end EthLib.Consensus
