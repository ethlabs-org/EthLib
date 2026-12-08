module

public import EthLib.Consensus.Proofs.Transition.Chain
public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.PayloadInputs
public import EthLib.Consensus.Proofs.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Transition.PqUnqueuedExit
public import EthLib.Consensus.Proofs.Transition.PqSeatWrites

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
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount = .ok after) :
    StepKeeps state after :=
  -- A new validator has no activation epoch yet, so it is active in no epoch.
  StepKeeps.of_step (by rw [addValidatorToRegistry_validators_eq_push computed]; simp)
    (activeStep_addValidatorToRegistry computed)

/-! ## PQ seat writes

From PQ a validator gets an activation epoch only from the far future, at an epoch after the fixed
epoch, when it takes a seat. A validator that never took one may exit at once. Neither changes
activity up to the fixed epoch. -/

/-- A validator with no activation epoch is active in no epoch. -/
private theorem isActiveValidator_of_far {v : Validator}
    (far : v.activationEpoch = FAR_FUTURE_EPOCH) (epoch : Epoch) :
    isActiveValidator v epoch = false := by
  have high := v.exitEpoch.toNat_lt
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  simp only [isActiveValidator, far, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  omega

/-- A step keeps activity when it keeps the slot and the registry size, and each validator keeps
its activity up to the fixed epoch. -/
private theorem stepKeeps_of_each (slot : after.slot = state.slot)
    (size : after.validators.data.size = state.validators.data.size)
    (each : ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
      ∃ w, after.validators.data[i]? = some w ∧
        ∀ epoch ≤ activityFixedEpoch state, isActiveValidator w epoch = isActiveValidator v epoch) :
    StepKeeps state after := by
  refine ⟨Nat.le_of_eq size.symm, slot, fun epoch le position => ?_⟩
  cases found : state.validators.data[position]? with
  | none =>
    have absent : after.validators.data[position]? = none := by
      rw [Array.getElem?_eq_none_iff] at found ⊢
      omega
    simp [isActiveAt, found, absent]
  | some v =>
    obtain ⟨w, read, same⟩ := each position v found
    simp [isActiveAt, found, read, same epoch le]

/-- A validator that differs only in an activation epoch booked from the far future, after the
fixed epoch, has the same activity up to it. -/
private theorem isActiveValidator_eq_of_booked {v w : Validator} {bound : Nat} {epoch : Epoch}
    (rest : { w with activationEpoch := v.activationEpoch } = v)
    (activation : w.activationEpoch = v.activationEpoch ∨
      v.activationEpoch = FAR_FUTURE_EPOCH ∧ bound ≤ w.activationEpoch.toNat)
    (late : (getCurrentEpoch state).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < bound)
    (le : epoch ≤ activityFixedEpoch state) :
    isActiveValidator w epoch = isActiveValidator v epoch := by
  rcases activation with same | ⟨far, low⟩
  · rw [← same] at rest
    rw [← rest]
  · exact isActiveValidator_eq_of_activation (.inl far)
      (activityFixedEpoch_lt_of_toNat_lt (by omega)) le

/-- From PQ, the seat pass keeps the slot and activity. -/
private theorem stepKeeps_of_seatBooked
    (booked : SeatBooked ((getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
      state after) :
    StepKeeps state after :=
  stepKeeps_of_each booked.1 booked.2.1 fun i v read => by
    obtain ⟨w, later, rest, activation⟩ := booked.2.2 i v read
    exact ⟨w, later, fun _ le => isActiveValidator_eq_of_booked rest activation (by omega) le⟩

/-- From PQ, exits of validators never activated keep activity. -/
private theorem stepKeeps_of_unactivated (slot : after.slot = state.slot)
    (exits : UnactivatedExits state after) : StepKeeps state after :=
  stepKeeps_of_each slot exits.1 fun i v read => by
    obtain ⟨w, later, activation, rest⟩ := exits.2 i v read
    refine ⟨w, later, fun epoch _ => ?_⟩
    rcases rest with rfl | ⟨far, -⟩
    · rfl
    · rw [isActiveValidator_of_far far, isActiveValidator_of_far (activation.trans far)]

/-- From PQ, joining the attesting set keeps the slot and activity. -/
private theorem stepKeeps_moveToAttestingSet {pq : .pq ≤ fork} {index : ValidatorIndex}
    {balance : Gwei} {epoch : Epoch}
    (computed : moveToAttestingSet config state pq index balance = .ok (after, epoch)) :
    StepKeeps state after := by
  obtain ⟨low, slot, size, each⟩ := moveToAttestingSet_activation computed
  exact stepKeeps_of_each slot size fun i v read => by
    obtain ⟨w, later, rest, activation⟩ := each i v read
    refine ⟨w, later, fun _ le => isActiveValidator_eq_of_booked rest
      (activation.imp_right fun ⟨far, eq⟩ => ⟨far, eq ▸ low⟩) (by omega) le⟩

/-- From PQ, a relation holds across a replacement when it holds across a move into the attesting
set and a write of the attester records. -/
theorem replaceAttestingValidator_of {pq : .pq ≤ fork}
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    (move : ∀ {s t : BeaconState preset fork} {index : ValidatorIndex} {balance : Gwei}
      {epoch : Epoch}, moveToAttestingSet config s pq index balance = .ok (t, epoch) → R s t)
    (records : ∀ (s : BeaconState preset fork) records,
      R s { s with attesterRecords := records })
    {replaced index : ValidatorIndex} {balance : Gwei}
    (computed : replaceAttestingValidator config state pq replaced index balance = .ok after) :
    R state after := by
  unfold replaceAttestingValidator at computed
  obtain ⟨⟨moved, _⟩, moveOk, rest⟩ := bind_ok_iff.mp computed
  refine trans (move moveOk) ?_
  dsimp only at rest
  repeat' split at rest
  all_goals first
    | exact absurd rest (by simp [throw, throwThe, MonadExceptOf.throw])
    | (simp only [pure, Except.pure, Except.ok.injEq] at rest
       subst rest
       exact records _ _)

/-- From PQ, a relation holds across a top-up when it holds across a balance increase, a move into
the attesting set and a write of the attester records. -/
theorem applyTopUp_of {pq : .pq ≤ fork}
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (refl : ∀ s, R s s) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (increase : ∀ {s t : BeaconState preset fork} {index : ValidatorIndex} {amount : Gwei},
      increaseBalance s index amount = .ok t → R s t)
    (move : ∀ {s t : BeaconState preset fork} {index : ValidatorIndex} {balance : Gwei}
      {epoch : Epoch}, moveToAttestingSet config s pq index balance = .ok (t, epoch) → R s t)
    (records : ∀ (s : BeaconState preset fork) records,
      R s { s with attesterRecords := records })
    {index : ValidatorIndex} {amount : Gwei}
    (computed : applyTopUp config state pq index amount = .ok after) : R state after := by
  -- A refill candidate may replace the smallest holder that may be replaced.
  have smallest {s t : BeaconState preset fork} {index : ValidatorIndex} {balance : Gwei}
      {won : Bool}
      (ok : replaceSmallestAttestingValidator config s pq index balance = .ok (t, won)) :
      R s t := by
    unfold replaceSmallestAttestingValidator at ok
    simp only [bind, Except.bind, pure, Except.pure] at ok
    repeat' split at ok
    all_goals first
      | (cases ok; done)
      | (cases ok; exact refl _)
      | (rename_i replacedOk
         obtain ⟨⟩ := ok
         exact replaceAttestingValidator_of R trans move records replacedOk)
  unfold applyTopUp at computed
  obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp computed
  refine trans (increase credit) ?_
  simp only [bind, Except.bind, pure, Except.pure] at rest
  repeat' split at rest
  all_goals first
    | (cases rest; done)
    | (cases rest; exact refl _)
    | (rename_i replaced
       cases rest
       exact smallest replaced)

/-- From PQ, a pending deposit keeps the slot and activity.

A new validator that may not enter exits at once, never activated. -/
private theorem stepKeeps_applyPendingDepositPq {pq : .pq ≤ fork} {deposit : PendingDeposit}
    (computed : applyPendingDepositPq config checks state pq deposit = .ok after) :
    StepKeeps state after := by
  unfold applyPendingDepositPq at computed
  dsimp only at computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, top⟩ := computed
    exact applyTopUp_of StepKeeps StepKeeps.refl (fun a b => a.trans b)
      (fun h => stepKeeps_increaseBalance h) (fun h => stepKeeps_moveToAttestingSet h)
      (fun _ _ => StepKeeps.of_validators) top
  obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp computed
  cases creates
  · cases rest
    exact StepKeeps.refl _
  simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
  obtain ⟨index, indexOk, added, add, v, found, branch⟩ := rest
  refine (stepKeeps_addValidatorToRegistry add).trans ?_
  split at branch
  · simp only [pure, Except.pure, Except.ok.injEq] at branch
    subst branch
    exact StepKeeps.of_validators
  -- The new validator has no activation epoch.
  have far : v.activationEpoch = FAR_FUTURE_EPOCH := by
    have read := getValidator_eq_ok_iff.mp found
    rw [addValidatorToRegistry_validators_eq_push add,
      (getIndexForNewValidator_ok_iff.mp indexOk).2] at read
    simp only [Array.getElem?_push_size, Option.some.injEq] at read
    rw [← read]
    rfl
  simp only [bind_ok_iff, liftAccessor_ok] at branch
  obtain ⟨_, _, set⟩ := branch
  exact stepKeeps_setValidator found (fun epoch _ => by
    rw [isActiveValidator_of_far far]
    exact isActiveValidator_of_far (by exact far) _) set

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
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount = .ok after) :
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
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact BlockKeeps.refl _
  · exact blockKeeps_increaseBalance raised
  · exact blockKeeps_addValidatorToRegistry added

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
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps computed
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
  unfold processBuilderDepositRequest addBuilderToRegistry at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact BlockKeeps.of_validators)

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

/-- From PQ, an exit request keeps the state or exits a validator that may make a request. -/
private theorem voluntaryExitRequest_cases_atFork {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    after = state ∨
      ∃ i v, getValidator state i = .ok v ∧ canRequest config state v = .ok true ∧
        initiateValidatorExit config state i = .ok after := by
  unfold processVoluntaryExitRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals try first
    | (cases computed; done)
    | (cases computed; exact .inl rfl)
  subst_vars
  exact .inr ⟨_, _, liftAccessor_ok.mp ‹liftAccessor (getValidator _ _) = _›,
    ‹canRequest _ _ _ = _›, liftAccessor_ok.mp computed⟩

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

private theorem blockKeeps_processSyncAggregate {during : .altair ≤ fork ∧ fork < .pq}
    {aggregate : SyncAggregate preset}
    (computed : processSyncAggregate config checks state during aggregate = .ok after) :
    BlockKeeps state after := by
  obtain ⟨_, rfl⟩ := processSyncAggregate_eq computed
  exact BlockKeeps.of_validators

theorem stepKeeps_processSyncAggregate {during : .altair ≤ fork ∧ fork < .pq}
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
    (later : fork < .pq →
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
        (.inl eligible.2.2) (activityFixedEpoch_lt_of_toNat_lt (later eligible.1)) le)
      (fun far assigned => absurd far assigned)
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ BlockKeeps.refl _

/-- Before PQ, registry updates keep the slot, activity through the fixed epoch, and exit starts.

From PQ an unseated entrant exits without an activation, so exits need not start from activity. -/
private theorem blockKeeps_processRegistryUpdates (beforePq : fork < .pq)
    (computed : processRegistryUpdates config state = .ok after) : BlockKeeps state after := by
  have grows := (frame_processRegistryUpdates computed).registryGrows
  by_cases electra : Fork.pectra ≤ fork
  · -- Each step keeps the slot, so the activation epoch stays after the fixed epoch.
    refine (processRegistryUpdates_invariant_of_electra electra beforePq
      (fun middle => BlockKeeps state middle ∧ middle.slot = state.slot)
      (fun _ activationOk middle _ next before ok => ⟨before.1.trans
        (blockKeeps_updateRegistryEntryElectra (fun _ => ?_) ok),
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
theorem stepKeeps_processRegistryUpdates_of_beforePq (beforePq : fork < .pq)
    (computed : processRegistryUpdates config state = .ok after) : StepKeeps state after :=
  (blockKeeps_processRegistryUpdates beforePq computed).1

/-- From PQ, the registry updates keep the slot and activity through the fixed epoch.

The pruning writes only the records, and the pass over the entries activates nobody. The seat pass
books activations after the fixed epoch, from the far future, and the unseated entrants that exit
were never activated. -/
private theorem stepKeeps_processRegistryUpdates_of_pq (pq : .pq ≤ fork)
    (computed : processRegistryUpdates config state = .ok after) : StepKeeps state after := by
  unfold processRegistryUpdates at computed
  simp only [pq, ↓reduceDIte, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨pruned, pruneOk, updated, passOk, seated, seatOk, exitOk⟩ := computed
  have prune : StepKeeps state pruned := by
    unfold pruneAttesterRecords at pruneOk
    obtain ⟨_, _, done⟩ := bind_ok_iff.mp pruneOk
    simp only [pure, Except.pure, Except.ok.injEq] at done
    subst done
    exact StepKeeps.of_validators
  have pass : StepKeeps pruned updated :=
    (BlockKeeps.foldlM (fun _ _ _ step => blockKeeps_updateRegistryEntryElectra
      (fun early => absurd pq (Nat.not_le_of_lt early)) step) passOk).1
  exact prune.trans <| pass.trans <|
    (stepKeeps_of_seatBooked (processSeatUpdates_seatBooked seatOk)).trans
    (stepKeeps_of_unactivated (mutatorEpochFrameLaws.exitUnseatedEntrants exitOk).slot
      (exitUnseatedEntrants_unactivated exitOk))

/-- The registry updates keep the slot and activity through the fixed epoch, at every fork. -/
theorem stepKeeps_processRegistryUpdates
    (computed : processRegistryUpdates config state = .ok after) : StepKeeps state after := by
  by_cases early : fork < .pq
  · exact stepKeeps_processRegistryUpdates_of_beforePq early computed
  · exact stepKeeps_processRegistryUpdates_of_pq (Nat.le_of_not_lt early) computed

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
  unfold updateEffectiveBalance at step
  -- From PQ the cap is read from the state, and before it from the credentials.
  by_cases pq : Fork.pq ≤ fork
  all_goals
    simp only [pq, ↓reduceDIte, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at step
    obtain ⟨_, found, _, _, _, _, _, _, set⟩ := step
    exact kept.setValidatorAt found set rfl

private theorem blockKeeps_processEffectiveBalanceUpdates
    (computed : processEffectiveBalanceUpdates state = .ok after) : BlockKeeps state after :=
  ⟨StepKeeps.of_step (frame_processEffectiveBalanceUpdates computed).registryGrows
    (activeStep_processEffectiveBalanceUpdates computed),
    fun _ => ExitsStart.of_same (exitsSame_processEffectiveBalanceUpdates computed)⟩

/-- Before PQ, the epoch step from Altair keeps activity through the fixed epoch and exit starts.

From PQ its registry updates exit unseated entrants, which were never activated. -/
private theorem blockKeeps_processEpochAltair {altair : .altair ≤ fork} (beforePq : fork < .pq)
    (computed : processEpochAltair config checks state altair = .ok after) :
    BlockKeeps state after := by
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt beforePq
  rw [processEpochAltair_eq_run] at computed
  apply (EpochTrace.run_ok_iff.mp computed).transport BlockKeeps BlockKeeps.refl
    (fun a b => a.trans b)
  intro k _ a b ok
  have edge := EpochStage.action_cases.mp ok
  cases k <;> simp only [EpochStage.Edge, altair, beforePq, notPq, and_self, ↓reduceDIte] at edge
  · exact blockKeeps_processJustificationAndFinalization edge
  · exact blockKeeps_processInactivityUpdates edge
  · exact BlockKeeps.of_step (frame_processRewardsAndPenalties edge).registryGrows
      (activeStep_processRewardsAndPenalties edge)
      (congrArg (·.validators.data) (processRewardsAndPenalties_frame edge))
  -- The reserve rewards run only from PQ.
  · exact edge ▸ BlockKeeps.refl _
  · exact blockKeeps_processRegistryUpdates beforePq edge
  · exact BlockKeeps.of_step (frame_processSlashings edge).registryGrows
      (activeStep_processSlashings edge)
      (congrArg (·.validators.data) (processSlashings_frame edge))
  · split at edge
    · exact BlockKeeps.of_step (frame_processEth1DataReset edge).registryGrows
        (activeStep_processEth1DataReset edge)
        (congrArg (·.validators.data) (processEth1DataReset_frame edge))
    · exact edge ▸ BlockKeeps.refl _
  · split at edge
    · rw [processPendingDepositsAtFork_of_before _ _ _ _ beforePq] at edge
      exact processPendingDeposits_of BlockKeeps BlockKeeps.refl (fun one two => one.trans two)
        (fun applied => blockKeeps_applyPendingDeposit applied)
        (fun _ _ _ => BlockKeeps.of_validators) edge
    · exact edge ▸ BlockKeeps.refl _
  · split at edge
    · exact BlockKeeps.of_validators
        (by rw [(processPendingConsolidations_kept edge).1.1 beforePq])
        (frame_processPendingConsolidations edge).slot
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
    · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact BlockKeeps.of_validators
    · exact edge ▸ BlockKeeps.refl _
  -- The expiry of preregistrations runs only from PQ.
  · exact edge ▸ BlockKeeps.refl _

/-- The epoch step from Altair keeps the slot and activity through the fixed epoch, at every
fork. -/
private theorem stepKeeps_processEpochAltair {altair : .altair ≤ fork}
    (computed : processEpochAltair config checks state altair = .ok after) :
    StepKeeps state after := by
  by_cases early : fork < .pq
  · exact (blockKeeps_processEpochAltair early computed).1
  have pq : .pq ≤ fork := Nat.le_of_not_lt early
  have late : ¬ fork < .hegota := Nat.not_lt_of_le (Nat.le_trans (by decide) pq)
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) pq
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  rw [processEpochAltair_eq_run] at computed
  apply (EpochTrace.run_ok_iff.mp computed).transport StepKeeps StepKeeps.refl
    (fun a b => a.trans b)
  intro k _ a b ok
  have edge := EpochStage.action_cases.mp ok
  cases k <;> simp only [EpochStage.Edge, pq, electra, altair, capella, gloas, fulu, early, late,
    and_false, ↓reduceDIte] at edge
  case justification => exact (blockKeeps_processJustificationAndFinalization edge).1
  case inactivity => exact (blockKeeps_processInactivityUpdates edge).1
  case rewards =>
    exact StepKeeps.of_step (frame_processRewardsAndPenalties edge).registryGrows
      (activeStep_processRewardsAndPenalties edge)
  case reserveRewards =>
    exact processReserveRewards_rel StepKeeps StepKeeps.refl (fun a b => a.trans b)
      (fun h => stepKeeps_increaseBalance h) (by simpa [EpochStage.Edge, pq] using edge)
  case registry => exact stepKeeps_processRegistryUpdates_of_pq pq edge
  case slashings =>
    exact StepKeeps.of_step (frame_processSlashings edge).registryGrows
      (activeStep_processSlashings edge)
  case pendingDeposits =>
    simp only [processPendingDepositsAtFork, pq, ↓reduceDIte] at edge
    exact processPendingDeposits_of (applyOne := fun s => applyPendingDepositPq config checks s pq)
      StepKeeps StepKeeps.refl (fun a b => a.trans b)
      (fun h => stepKeeps_applyPendingDepositPq h) (fun _ _ _ => StepKeeps.of_validators) edge
  case effectiveBalances => exact (blockKeeps_processEffectiveBalanceUpdates edge).1
  all_goals first
    | exact edge ▸ StepKeeps.refl _
    | exact StepKeeps.of_pass (processPendingConsolidations_kept edge).1
        (frame_processPendingConsolidations edge).slot
    | (rw [processBuilderPendingPayments_eq edge]; exact StepKeeps.of_validators)
    | (obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge; exact StepKeeps.of_validators)
    | (obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
       exact StepKeeps.of_validators)
    | (unfold processHistoricalSummariesUpdate at edge
       simp only [bind, Except.bind, pure, Except.pure] at edge
       repeat' (split at edge <;> try cases edge)
       all_goals exact StepKeeps.refl _)
    | (simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
         Except.ok.injEq] at edge
       obtain ⟨_, _, _, _, rfl⟩ := edge
       exact StepKeeps.of_validators)
    | (simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
       obtain ⟨_, _, _, _, rfl⟩ := edge
       exact StepKeeps.of_validators)

/-- The epoch step keeps activity up to the current epoch plus `MAX_SEED_LOOKAHEAD`, at every
fork. -/
theorem activeKept_processEpoch (computed : processEpoch config checks state = .ok after) :
    ActiveKept (activityFixedEpoch state) state after := by
  by_cases altair : Fork.altair ≤ fork
  · rw [processEpoch_of_altair altair] at computed
    exact (stepKeeps_processEpochAltair computed).2.2
  · exact activeKept_processEpoch_of_lt_altair (Nat.lt_of_not_le altair) computed

/-- Before PQ, the epoch step keeps activity up to the current epoch plus `MAX_SEED_LOOKAHEAD`. -/
theorem activeKept_processEpoch_of_beforePq (_beforePq : fork < .pq)
    (computed : processEpoch config checks state = .ok after) :
    ActiveKept (activityFixedEpoch state) state after :=
  activeKept_processEpoch computed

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

/-! ## The attestations of a block -/

/-- A step that keeps the activation and eligibility epochs of each validator it had.

Validators it adds may have any epochs. -/
def MarksKept (state after : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
    ∃ w, after.validators.data[i]? = some w ∧ w.activationEpoch = v.activationEpoch ∧
      w.activationEligibilityEpoch = v.activationEligibilityEpoch

theorem MarksKept.refl (state : BeaconState preset fork) : MarksKept state state :=
  fun _ v found => ⟨v, found, rfl, rfl⟩

theorem MarksKept.trans {first second third : BeaconState preset fork}
    (one : MarksKept first second) (two : MarksKept second third) : MarksKept first third := by
  intro i v found
  obtain ⟨m, middle, a, e⟩ := one i v found
  obtain ⟨w, last, a', e'⟩ := two i m middle
  exact ⟨w, last, a'.trans a, e'.trans e⟩

/-- Equal validator arrays keep the marks. -/
theorem MarksKept.of_data
    (same : after.validators.data = state.validators.data := by rfl) : MarksKept state after :=
  fun _ v found => ⟨v, by rw [same]; exact found, rfl, rfl⟩

/-- A fold of steps that each keep the marks keeps them. -/
theorem MarksKept.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s x s', step s x = .ok s' → MarksKept s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : MarksKept state after :=
  foldlM_ok_invariant (MarksKept state) (fun _ _ _ before ok => before.trans (keeps _ _ _ ok))
    (MarksKept.refl state) computed

private theorem MarksKept.setValidatorAt {index : Nat} {validator old : Validator}
    (found : getValidatorAt state index = .ok old)
    (set : state.setValidatorAt index validator = .ok after)
    (activation : validator.activationEpoch = old.activationEpoch)
    (eligibility : validator.activationEligibilityEpoch = old.activationEligibilityEpoch) :
    MarksKept state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : state.validators.data[index] = old := by simpa [getValidatorAt, inside] using found
  intro j v read
  by_cases same : j = index
  · subst same
    obtain rfl : v = old := by simpa [Array.getElem?_eq_getElem inside, oldEq] using read.symm
    exact ⟨validator, by
      simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside],
      activation, eligibility⟩
  · refine ⟨v, ?_, rfl, rfl⟩
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, Ne.symm same, ↓reduceIte]
    exact read

private theorem MarksKept.setValidator {index : ValidatorIndex} {validator old : Validator}
    (found : getValidator state index = .ok old)
    (set : state.setValidator index validator = .ok after)
    (activation : validator.activationEpoch = old.activationEpoch)
    (eligibility : validator.activationEligibilityEpoch = old.activationEligibilityEpoch) :
    MarksKept state after :=
  MarksKept.setValidatorAt (by rwa [← getValidator_eq_getValidatorAt])
    (by rwa [← setValidator_eq_setValidatorAt]) activation eligibility

private theorem MarksKept.push {validator : Validator}
    (added : after.validators.data = state.validators.data.push validator) :
    MarksKept state after := by
  intro j v before
  have inside := (Array.getElem?_eq_some_iff.mp before).1
  refine ⟨v, ?_, rfl, rfl⟩
  rw [added, Array.getElem?_push_lt inside, ← Array.getElem?_eq_getElem inside]
  exact before

private theorem marksKept_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : MarksKept state after :=
  MarksKept.of_data (congrArg (·.data) (increaseBalance_validators computed))

private theorem marksKept_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : MarksKept state after :=
  MarksKept.of_data (congrArg (·.data) (decreaseBalance_validators computed))

private theorem marksKept_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) : MarksKept state after := by
  obtain ⟨old, read, unchanged | ⟨-, queued, exitEpoch, withdrawable, queue, -, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · rw [unchanged.2]
    exact MarksKept.refl _
  · have same := (exitQueue_validators_removed queue).1
    have found : getValidator queued index = .ok old :=
      (getValidator_of_validators_eq same index).trans read
    exact (MarksKept.of_data (congrArg (·.data) same) : MarksKept state queued).trans
      (MarksKept.setValidator found set rfl rfl)

private theorem marksKept_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    MarksKept state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  refine (marksKept_initiateValidatorExit run.exitedOk).trans <|
    (MarksKept.setValidator
      (validator := { run.validator with slashed := true, withdrawableEpoch := _ })
      run.validatorOk run.markedOk rfl rfl).trans <|
    (MarksKept.of_data :
      MarksKept run.marked { run.marked with slashings := run.slashings }).trans <|
    (marksKept_decreaseBalance run.loweredOk).trans <|
    (marksKept_increaseBalance run.raisedOk).trans <|
    (marksKept_increaseBalance run.lastOk).trans ?_
  rw [done, run.result_writes]
  exact MarksKept.refl _

theorem marksKept_processProposerSlashing {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    MarksKept state after :=
  marksKept_slashValidator (slashValidator_of_processProposerSlashing computed)

theorem marksKept_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    MarksKept state after :=
  foldlM_slashIfSlashable_rel MarksKept MarksKept.refl .trans
    (fun _ _ slashed => marksKept_slashValidator slashed)
    (foldlM_slashIfSlashable_of_processAttesterSlashing computed)

/-- The execution payload of a block keeps the marks. -/
theorem marksKept_processBlockExecution {body : BeaconBlockBody preset fork}
    {bellatrix : .bellatrix ≤ fork}
    (computed : processBlockExecution config checks engine state body bellatrix = .ok after) :
    MarksKept state after :=
  processBlockExecution_of_writes MarksKept (MarksKept.refl _) (fun one two => one.trans two)
    (fun withdrawn => processWithdrawals_of MarksKept (MarksKept.refl _)
      (fun _ applied => applyExpectedWithdrawals_of MarksKept MarksKept.refl
        (fun one two => one.trans two)
        (fun ok => by
          obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases ok
          · exact MarksKept.of_data
          · exact marksKept_decreaseBalance lowered)
        (fun _ validators => MarksKept.of_data (congrArg (·.data) validators)) applied) withdrawn)
    (fun _ _ => MarksKept.of_data) computed

private theorem marksKept_requestPartialWithdrawal {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {validator : Validator} {amount owed : Gwei}
    (computed : requestPartialWithdrawal config state electra index validator amount owed =
      .ok after) :
    MarksKept state after := by
  simp only [requestPartialWithdrawal, bind_ok_iff, liftAccessor_ok, pure, Except.pure] at computed
  obtain ⟨_, _, _, _, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok, Except.ok.injEq] at computed
    obtain ⟨⟨_, _⟩, churned, _, _, _, _, rfl⟩ := computed
    obtain ⟨-, validators, -⟩ := computeExitEpochAndUpdateChurn_earliest churned
    exact MarksKept.of_data (by rw [validators])
  · cases computed
    exact MarksKept.refl _

private theorem marksKept_liftInitiateValidatorExit {index : ValidatorIndex}
    (computed : liftAccessor (initiateValidatorExit config state index) = .ok after) :
    MarksKept state after :=
  marksKept_initiateValidatorExit (liftAccessor_ok.mp computed)

/-- A withdrawal request keeps the marks. -/
theorem marksKept_processWithdrawalRequest {electra : .pectra ≤ fork}
    {request : WithdrawalRequest}
    (computed : processWithdrawalRequest config state electra request = .ok after) :
    MarksKept state after := by
  unfold processWithdrawalRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact MarksKept.refl _)
    | exact marksKept_requestPartialWithdrawal computed
    | exact marksKept_liftInitiateValidatorExit computed

private theorem marksKept_processDepositRequest {electra : .pectra ≤ fork}
    {request : DepositRequest}
    (computed : processDepositRequest state electra request = .ok after) :
    MarksKept state after := by
  obtain ⟨_, _, _, rfl⟩ := processDepositRequest_fields computed
  exact MarksKept.of_data

private theorem marksKept_processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (computed : processConsolidationRequest config state electra request = .ok after) :
    MarksKept state after := by
  rcases consolidationRequest_cases computed with
    rfl | ⟨_, _, _, switched⟩ | ⟨_, source, _, _, accepted, queued⟩
  · exact MarksKept.refl _
  · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
    obtain ⟨_, queued⟩ := queueExcessActiveBalance_writes run.queuedOk
    have queuedStep : MarksKept run.switched run.queued := by
      rw [queued]
      exact MarksKept.of_data
    exact (MarksKept.setValidator run.validatorOk run.switchedOk rfl rfl).trans queuedStep
  · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
    exact (MarksKept.of_data : MarksKept state run.churn.result.1).trans <|
      (MarksKept.setValidator (state := run.churn.result.1) (old := source)
        (getValidator_eq_ok_iff.mpr (by exact accepted.sourceAt)) run.writtenOk
        rfl rfl).trans MarksKept.of_data

private theorem marksKept_processBuilderDepositRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderDepositRequest}
    (computed : processBuilderDepositRequest config checks state gloas request = .ok after) :
    MarksKept state after := by
  unfold processBuilderDepositRequest addBuilderToRegistry at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact MarksKept.of_data)

private theorem marksKept_processBuilderExitRequest {gloas : .glamsterdam ≤ fork}
    {request : BuilderExitRequest}
    (computed : processBuilderExitRequest config state gloas request = .ok after) :
    MarksKept state after := by
  rcases processBuilderExitRequest_cases computed with rfl | ⟨_, _, _, _, _, exited⟩
  · exact MarksKept.refl _
  · simp only [initiateBuilderExit, bind_ok_iff] at exited
    obtain ⟨_, _, _, _, set⟩ := exited
    obtain ⟨_, rfl⟩ := setBuilder_ok set
    exact MarksKept.of_data

private theorem marksKept_processValidatorPreregistrationRequest {pq : .pq ≤ fork}
    {request : ValidatorPreregistrationRequest}
    (computed : processValidatorPreregistrationRequest state pq request = .ok after) :
    MarksKept state after := by
  unfold processValidatorPreregistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact MarksKept.of_data)

/-- A PQ voluntary exit request keeps the marks. -/
theorem marksKept_processVoluntaryExitRequest {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    MarksKept state after := by
  unfold processVoluntaryExitRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact MarksKept.refl _)
    | exact marksKept_liftInitiateValidatorExit computed

private theorem marksKept_processValidatorPqRegistrationRequest {heze : .hegota ≤ fork}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after) :
    MarksKept state after := by
  unfold processValidatorPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact MarksKept.of_data)

private theorem marksKept_processBuilderPqRegistrationRequest {heze : .hegota ≤ fork}
    {request : BuilderPQRegistrationRequest}
    (computed : processBuilderPqRegistrationRequest state heze request = .ok after) :
    MarksKept state after := by
  unfold processBuilderPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals first
    | (cases computed; done)
    | (cases computed; exact MarksKept.of_data)

private theorem marksKept_processParentRequests {gloas : .glamsterdam ≤ fork}
    {requests : ExecutionRequests preset fork}
    (computed : processParentRequests config checks state gloas requests = .ok after) :
    MarksKept state after := by
  unfold processParentRequests at computed
  simp only [bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, depositsOk, _, withdrawalsOk, _, consolidationsOk, _, buildersOk, _, exitsOk,
    computed⟩ := computed
  refine (MarksKept.foldlM (fun _ _ _ ok => marksKept_processDepositRequest ok) depositsOk).trans <|
    (MarksKept.foldlM (fun _ _ _ ok => marksKept_processWithdrawalRequest ok) withdrawalsOk).trans <|
    (MarksKept.foldlM (fun _ _ _ ok => marksKept_processConsolidationRequest ok)
      consolidationsOk).trans <|
    (MarksKept.foldlM (fun _ _ _ ok => marksKept_processBuilderDepositRequest ok)
      buildersOk).trans <|
    (MarksKept.foldlM (fun _ _ _ ok => marksKept_processBuilderExitRequest ok) exitsOk).trans ?_
  split at computed
  · simp only [bind_ok_iff] at computed
    obtain ⟨_, registeredOk, exitedOk⟩ := computed
    exact (MarksKept.foldlM (fun _ _ _ ok => marksKept_processValidatorPreregistrationRequest ok)
      registeredOk).trans
      (MarksKept.foldlM (fun _ _ _ ok => marksKept_processVoluntaryExitRequest ok) exitedOk)
  · unfold processParentPqRegistrations at computed
    split at computed
    · simp only [bind_ok_iff, ← Array.foldlM_toList] at computed
      obtain ⟨_, validatorsOk, buildersOk⟩ := computed
      exact (MarksKept.foldlM (fun _ _ _ ok => marksKept_processValidatorPqRegistrationRequest ok)
        validatorsOk).trans
        (MarksKept.foldlM (fun _ _ _ ok => marksKept_processBuilderPqRegistrationRequest ok)
          buildersOk)
    · cases computed
      exact MarksKept.refl _

/-- The parent execution payload keeps the marks. -/
theorem marksKept_processParentExecutionPayload {gloas : .glamsterdam ≤ fork}
    {body : BeaconBlockBody preset fork}
    (computed : processParentExecutionPayload config checks state gloas body = .ok after) :
    MarksKept state after := by
  rcases processParentExecutionPayload_cases computed with rfl | applied
  · exact MarksKept.refl _
  obtain ⟨settled, _, _, paid, ran, -, rfl⟩ := applyParentExecutionPayload_writes applied
  have settledStep : MarksKept state settled := by
    rw [settleParentPayment_eq paid]
    exact MarksKept.of_data
  exact settledStep.trans ((marksKept_processParentRequests ran).trans MarksKept.of_data)

/-- Two states of one fork with the same activity up to an epoch, and the same activation and
eligibility epochs at each validator of the first, agree on the active indices up to it. -/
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


/-- The block header keeps the marks. -/
theorem marksKept_processBlockHeader {block : BeaconBlock preset fork}
    (computed : processBlockHeader state block = .ok after) : MarksKept state after := by
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq computed
  exact MarksKept.of_data

/-- The RANDAO mix keeps the marks. -/
theorem marksKept_processRandao {body : BeaconBlockBody preset fork}
    (computed : processRandao config checks state body = .ok after) : MarksKept state after := by
  obtain ⟨_, rfl⟩ := processRandao_eq computed
  exact MarksKept.of_data

/-- The Eth1 data vote keeps the marks. -/
theorem marksKept_processEth1Data {before : fork < .hegota}
    {body : BeaconBlockBody preset fork}
    (computed : processEth1Data before state body = .ok after) : MarksKept state after := by
  obtain ⟨_, _, rest⟩ := processEth1Data_eq computed
  rw [← rest]
  exact MarksKept.of_data

theorem marksKept_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    MarksKept state after :=
  MarksKept.of_data (by rw [(processAttestation_registry computed).1])

/-- A voluntary exit keeps the marks. -/
theorem marksKept_processVoluntaryExit {signed : SignedVoluntaryExit}
    (computed : processVoluntaryExit config checks state signed = .ok after) :
    MarksKept state after :=
  marksKept_initiateValidatorExit (processVoluntaryExit_initiates computed)

/-- A BLS credential change keeps the marks. -/
theorem marksKept_processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (computed : processBlsToExecutionChange config checks state signed = .ok after) :
    MarksKept state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok computed
  exact MarksKept.setValidator run.validatorOk run.nextOk rfl rfl

private theorem marksKept_addValidatorToRegistry {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount = .ok after) :
    MarksKept state after :=
  MarksKept.push (addValidatorToRegistry_validators_eq_push computed)

/-- A deposit keeps the marks of the validators it had. -/
theorem marksKept_processDeposit {before : fork < .hegota} {deposit : Deposit}
    (computed : processDeposit config checks before state deposit = .ok after) :
    MarksKept state after := by
  obtain ⟨_, _, next, _, applied⟩ := processDeposit_ok computed
  refine (MarksKept.of_data (state := state)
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
        exact (marksKept_addValidatorToRegistry added).trans MarksKept.of_data
      · cases applied
        exact MarksKept.refl _
    · obtain ⟨_, rfl⟩ := addPendingDeposit_eq (liftAccessor_ok.mp applied)
      exact MarksKept.of_data
  · rcases applyPendingDeposit_cases applied with rfl | ⟨_, raised⟩ | ⟨_, added⟩
    · exact MarksKept.refl _
    · exact marksKept_increaseBalance raised
    · exact marksKept_addValidatorToRegistry added

/-- The execution requests of a block keep the marks. -/
theorem marksKept_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (computed : processExecutionRequests config state body electra = .ok after) :
    MarksKept state after := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, depositsOk, _, withdrawalsOk, consolidationsOk⟩ := computed
  exact (MarksKept.foldlM (fun _ _ _ ok => marksKept_processDepositRequest ok) depositsOk).trans <|
    (MarksKept.foldlM (fun _ _ _ ok => marksKept_processWithdrawalRequest ok) withdrawalsOk).trans <|
    MarksKept.foldlM (fun _ _ _ ok => marksKept_processConsolidationRequest ok) consolidationsOk

private theorem marksKept_processOperations {body : BeaconBlockBody preset fork}
    {parentSlot : Slot}
    (computed : processOperations config checks state body parentSlot = .ok after) :
    MarksKept state after := by
  unfold processOperations at computed
  split at computed
  · obtain ⟨run, rfl⟩ := processOperationsGloas_steps computed
    rw [run.result_eq_changed]
    exact (MarksKept.foldlM (fun _ _ _ ok => marksKept_processProposerSlashing ok)
      run.proposerSlashedOk).trans <|
      (MarksKept.foldlM (fun _ _ _ ok => marksKept_processAttesterSlashing ok)
        run.attesterSlashedOk).trans <|
      (MarksKept.foldlM (fun _ _ _ ok => marksKept_processAttestation ok)
        run.attestedOk).trans <|
      (MarksKept.foldlM (fun _ _ _ ok => marksKept_processVoluntaryExit ok)
        run.exitedOk).trans <|
      MarksKept.foldlM (fun _ _ _ ok => marksKept_processBlsToExecutionChange ok) run.changedOk
  simp only [bind_ok_iff, ensure_ok_iff, ← Array.foldlM_toList] at computed
  obtain ⟨_, _, _, _, _, proposersOk, _, attestersOk, _, attestedOk, _, depositedOk, exited,
    exitsOk, changed, changesOk, requestsOk⟩ := computed
  have changes : MarksKept exited changed := by
    unfold processBlsToExecutionChanges at changesOk
    split at changesOk
    · rw [← Array.foldlM_toList] at changesOk
      exact MarksKept.foldlM (fun _ _ _ ok => marksKept_processBlsToExecutionChange ok) changesOk
    · simp only [pure, Except.pure, Except.ok.injEq] at changesOk
      exact changesOk ▸ MarksKept.refl _
  have requests : MarksKept changed after := by
    split at requestsOk
    · exact marksKept_processExecutionRequests requestsOk
    · simp only [pure, Except.pure, Except.ok.injEq] at requestsOk
      exact requestsOk ▸ MarksKept.refl _
  exact (MarksKept.foldlM (fun _ _ _ ok => marksKept_processProposerSlashing ok)
    proposersOk).trans <|
    (MarksKept.foldlM (fun _ _ _ ok => marksKept_processAttesterSlashing ok) attestersOk).trans <|
    (MarksKept.foldlM (fun _ _ _ ok => marksKept_processAttestation ok) attestedOk).trans <|
    (MarksKept.foldlM (fun _ _ _ ok => marksKept_processDeposit ok) depositedOk).trans <|
    (MarksKept.foldlM (fun _ _ _ ok => marksKept_processVoluntaryExit ok) exitsOk).trans <|
    changes.trans requests

/-- A block keeps the marks. -/
theorem marksKept_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    MarksKept state after := by
  obtain ⟨_, last, started, operatedOk, -, synced⟩ := processBlock_operationsInput computed
  have head := started.step_of MarksKept MarksKept.refl (fun one two => one.trans two)
    (fun _ ok => marksKept_processParentExecutionPayload ok)
    (fun ok => marksKept_processBlockHeader ok) (fun _ ok => marksKept_processBlockExecution ok)
    (fun ok => marksKept_processRandao ok) (fun _ ok => marksKept_processEth1Data ok)
  have tail : MarksKept last after := by
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact MarksKept.of_data
    · cases synced
      exact MarksKept.refl _
  exact head.trans <| (marksKept_processOperations operatedOk).trans tail

/-- At every fork, a block keeps membership in the active indices, in each epoch up to the current
epoch plus `MAX_SEED_LOOKAHEAD`.

A block keeps the activation and eligibility epochs of each validator it had, and its ordinary
activity. -/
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

/-- A block frame that never shrinks the registry, and keeps the mixes and the activation and
eligibility epochs, is a step before votes. -/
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

The start must have the slot of the earlier state, and keep its active indices up to its current
epoch.

Of the RANDAO mixes, the start may differ from it at most at the one of its current epoch.

From PQ the start must also have the attester records of the earlier state.

There must be more than `MIN_SEED_LOOKAHEAD + 2` epochs of mixes. -/
theorem getAttestingIndices_eq_of_foldlM {first last : BeaconState preset fork}
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (slotEq : first.slot = state.slot)
    (active : ForkActiveKept (getCurrentEpoch state) state first)
    (mixes : MixesKeptBut (getCurrentEpoch state) state first)
    (records : ∀ pq, first.attesterRecords pq = state.attesterRecords pq)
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
  exact getAttestingIndices_eq_of_forkActiveAt apart (active _ low) mixes low high records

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
  -- The steps before the votes keep the attester records.
  let kept (t : BeaconState preset fork) := t.attesterRecords = input.attesterRecords
  have proposed : kept proposersDone := foldlM_ok_invariant kept
    (fun _ _ _ before ok => (attesterRecords_processProposerSlashing ok).trans before) rfl
    proposers
  have records : first.attesterRecords = state.attesterRecords :=
    (foldlM_ok_invariant kept
      (fun _ _ _ before ok => (attesterRecords_processAttesterSlashing ok).trans before)
      proposed slashings).trans (attesterRecords_operationsInput started)
  getAttestingIndices_eq_of_foldlM apart head.frame.slot
    (forkActiveKept_of_marks (head.step.2.2.mono (getCurrentEpoch_le_activityFixedEpoch _))
      head.marks) head.mixes (congrFun records) attested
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

/-- Before PQ, one slot keeps activity up to the current epoch plus `MAX_SEED_LOOKAHEAD`. -/
theorem activeKept_advanceSlot_of_beforePq (_beforePq : fork < .pq)
    (computed : advanceSlot config checks state = .ok after) :
    ActiveKept (activityFixedEpoch state) state after :=
  activeKept_advanceSlot computed

/-- An upgrade that ends before PQ keeps activity in each epoch up to the current epoch plus
`MAX_SEED_LOOKAHEAD`.

The upgrade to PQ assigns the epochs of each validator as `upgradeNext_validators_of_pq` states.
-/
theorem activeKept_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (beforePq : post.val.fork < .pq) :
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

/-- An upgrade that reaches PQ is the upgrade to PQ of a Heze state. -/
private theorem upgradeNext_pq_cases {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (pq : .pq ≤ post.val.fork) :
    ∃ (state : BeaconState preset .hegota) (upgraded : BeaconState preset .pq),
      pre = ⟨.hegota, state⟩ ∧ post.val = ⟨.pq, upgraded⟩ ∧
        upgradeToPq config state = .ok upgraded := by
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
      | (obtain ⟨_, -, rfl⟩ := computed; exact absurd pq (by dsimp only; decide))
      | cases computed

/-- The upgrade to PQ starts from Heze, and gives each validator the epochs of its role.

At each index, `upgradePqValidator` moves the activation of a registered validator with finalized
eligibility to the upgrade epoch at the latest, and keeps any other registered validator.

It keeps an active unregistered validator with execution credentials that is not exiting, and gives
any other unregistered validator an exit by the upgrade epoch. -/
theorem upgradeNext_validators_of_pq {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (pq : .pq ≤ post.val.fork) :
    ∃ state : BeaconState preset .hegota, pre = ⟨.hegota, state⟩ ∧
      computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY state =
        .ok post.val.state.validators.data := by
  obtain ⟨state, upgraded, rfl, reached, ok⟩ := upgradeNext_pq_cases computed pq
  refine ⟨state, rfl, ?_⟩
  rw [reached]
  exact upgradeToPq_validators ok

/-- One step of a chain never shrinks the registry, nor moves the current epoch back.

It keeps activity when it ends before PQ.

At PQ the upgrade assigns new epochs. -/
private theorem chainStep_kept {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) :
    forked.state.validators.data.size ≤ after.state.validators.data.size ∧
      (after.fork < .pq →
        ActiveKept (activityFixedEpoch forked.state) forked.state after.state) ∧
      getCurrentEpoch forked.state ≤ getCurrentEpoch after.state := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    -- The upgrades keep the slot and the registry, and activity while they end before PQ.
    obtain ⟨grows, active, slot⟩ := processUpgrades_induction
      (property := fun upgraded =>
        advanced.validators.data.size ≤ upgraded.state.validators.data.size ∧
          (upgraded.fork < .pq →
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

It keeps activity when it ends before PQ. -/
private theorem chainSteps_kept {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last) :
    first.state.validators.data.size ≤ last.state.validators.data.size ∧
      (last.fork < .pq → ActiveKept (activityFixedEpoch first.state) first.state last.state) := by
  induction steps using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨Nat.le_refl _, fun _ => ActiveKept.refl _ _⟩
  | head step rest more =>
    obtain ⟨grows, active, later⟩ := chainStep_kept step
    -- The current epoch never decreases along a chain.
    --
    -- So the bound never decreases either.
    --
    -- The fork never decreases either, so each step of a run that ends before PQ does too.
    exact ⟨Nat.le_trans grows more.1, fun beforePq =>
      (active (Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest) beforePq)).trans
        ((more.2 beforePq).mono (activityFixedEpoch_mono later))⟩

/-- One step of a chain that ends before PQ keeps activity up to the current epoch plus
`MAX_SEED_LOOKAHEAD`.

At PQ the upgrade assigns new epochs, as `upgradeNext_validators_of_pq` states. -/
theorem ChainStep.activeKept_of_beforePq {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) (beforePq : after.fork < .pq) :
    ActiveKept (activityFixedEpoch forked.state) forked.state after.state :=
  (chainStep_kept step).2.1 beforePq

/-- A run of steps of a chain that ends before PQ keeps activity up to the fixed epoch of its
start.

That is the current epoch of its start plus `MAX_SEED_LOOKAHEAD`. -/
theorem activeKept_of_chainSteps_of_beforePq {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (beforePq : last.fork < .pq) :
    ActiveKept (activityFixedEpoch first.state) first.state last.state :=
  (chainSteps_kept steps).2 beforePq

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

private def OldExitsKept (s t : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w : Validator, t.validators.data[i]? = some w ∧ w.exitEpoch = v.exitEpoch

private theorem OldExitsKept.of_data {s t : BeaconState preset fork}
    (same : t.validators.data = s.validators.data := by rfl) : OldExitsKept s t :=
  fun _ v read => ⟨v, same ▸ read, rfl⟩

private theorem OldExitsKept.trans {s m t : BeaconState preset fork}
    (a : OldExitsKept s m) (b : OldExitsKept m t) : OldExitsKept s t := by
  intro i v read
  obtain ⟨w, hw, eq⟩ := a i v read
  obtain ⟨z, hz, eq'⟩ := b i w hw
  exact ⟨z, hz, eq'.trans eq⟩

/-- Each exit that a step of one fork assigns is of a validator activated by its start.

From PQ it may also be of a validator with no activation epoch, an unseated entrant. -/
private def ExitsOr (state after : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v w : Validator), state.validators.data[i]? = some v →
    after.validators.data[i]? = some w → v.exitEpoch = FAR_FUTURE_EPOCH →
      w.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.activationEpoch ≤ getCurrentEpoch state ∨
          (Fork.pq ≤ fork ∧ v.activationEpoch = FAR_FUTURE_EPOCH)

/-- A step that keeps the activation epoch of each validator it had. -/
private def ActsKept (s t : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    ∃ w, t.validators.data[i]? = some w ∧ w.activationEpoch = v.activationEpoch

private theorem ActsKept.refl (s : BeaconState preset fork) : ActsKept s s :=
  fun _ v read => ⟨v, read, rfl⟩

private theorem ActsKept.trans {s m t : BeaconState preset fork}
    (one : ActsKept s m) (two : ActsKept m t) : ActsKept s t := by
  intro i v read
  obtain ⟨w, mid, act⟩ := one i v read
  obtain ⟨u, last, act'⟩ := two i w mid
  exact ⟨u, last, act'.trans act⟩

private theorem ActsKept.of_data {s t : BeaconState preset fork}
    (same : t.validators.data = s.validators.data := by rfl) : ActsKept s t :=
  fun _ v read => ⟨v, same ▸ read, rfl⟩

private theorem ActsKept.of_marks {s t : BeaconState preset fork} (marks : MarksKept s t) :
    ActsKept s t := fun i v read =>
  let ⟨w, later, act, _⟩ := marks i v read
  ⟨w, later, act⟩

private theorem ActsKept.setValidatorAt {index : Nat} {validator old : Validator}
    (found : getValidatorAt state index = .ok old)
    (set : state.setValidatorAt index validator = .ok after)
    (activation : validator.activationEpoch = old.activationEpoch) : ActsKept state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : state.validators.data[index] = old := by simpa [getValidatorAt, inside] using found
  intro j v read
  by_cases same : j = index
  · subst same
    obtain rfl : v = old := by simpa [Array.getElem?_eq_getElem inside, oldEq] using read.symm
    exact ⟨validator, by
      simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside],
      activation⟩
  · refine ⟨v, ?_, rfl⟩
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, Ne.symm same, ↓reduceIte]
    exact read

/-- From PQ, the pass over the registry entries activates nobody. -/
private theorem actsKept_updateRegistryEntryElectra (pq : .pq ≤ fork) {activationEpoch : Epoch}
    {index : Nat}
    (computed : updateRegistryEntryElectra config activationEpoch state index = .ok after) :
    ActsKept state after := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, set⟩ := computed
    exact ActsKept.setValidatorAt found set rfl
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, exited⟩ := computed
    exact ActsKept.of_marks (marksKept_initiateValidatorExit exited)
  split at computed
  · rename_i eligible
    simp only [Bool.and_eq_true, decide_eq_true_eq] at eligible
    exact absurd eligible.1 (Nat.not_lt_of_le pq)
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ActsKept.refl _

/-- A move into the attesting set keeps the exit epochs. -/
private theorem oldExits_moveToAttestingSet {pq : .pq ≤ fork} {index : ValidatorIndex}
    {balance : Gwei} {epoch : Epoch}
    (computed : moveToAttestingSet config state pq index balance = .ok (after, epoch)) :
    OldExitsKept state after := by
  obtain ⟨-, -, -, each⟩ := moveToAttestingSet_activation computed
  intro i v read
  obtain ⟨w, later, rest, -⟩ := each i v read
  exact ⟨w, later, by rw [← rest]⟩

/-- From PQ, a pending deposit keeps the exit epochs of the validators it had.

A new validator that may not enter exits at once, at a new index. -/
private theorem oldExits_applyPendingDepositPq {pq : .pq ≤ fork} {d : PendingDeposit}
    (run : applyPendingDepositPq config checks state pq d = .ok after) :
    OldExitsKept state after := by
  unfold applyPendingDepositPq at run
  dsimp only at run
  split at run
  · simp only [bind_ok_iff, liftAccessor_ok] at run
    obtain ⟨_, _, top⟩ := run
    exact applyTopUp_of OldExitsKept (fun _ => .of_data) (fun a b => a.trans b)
      (fun h => .of_data (congrArg (·.data) (increaseBalance_validators h)))
      (fun h => oldExits_moveToAttestingSet h) (fun _ _ => .of_data) top
  obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp run
  cases creates
  · cases rest
    exact .of_data
  simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
  obtain ⟨index, indexOk, added, add, _, _, branch⟩ := rest
  intro i v read
  have lt := (Array.getElem?_eq_some_iff.mp read).1
  have atAdded : added.validators.data[i]? = some v := by
    rw [addValidatorToRegistry_validators_eq_push add, Array.getElem?_push_lt lt, ← read,
      Array.getElem?_eq_getElem lt]
  have noHit : index.toNat ≠ i := by rw [(getIndexForNewValidator_ok_iff.mp indexOk).2]; omega
  split at branch
  · simp only [pure, Except.pure, Except.ok.injEq] at branch
    subst branch
    exact ⟨v, atAdded, rfl⟩
  · simp only [bind_ok_iff, liftAccessor_ok] at branch
    obtain ⟨_, _, set⟩ := branch
    obtain ⟨_, rfl⟩ := setValidator_ok set
    exact ⟨v, by simpa [BeaconState.putValidator, noHit] using atAdded, rfl⟩

/-- From Electra, an epoch assigns an exit only to a validator activated by its start.

From PQ it may also exit an unseated entrant, which was never activated. Only the registry updates
assign exits to existing indices, and the later stages keep the exit epochs. -/
private theorem exitsOr_processEpochAltair {altair : .altair ≤ fork} (electra : .pectra ≤ fork)
    (ok : processEpochAltair config checks state altair = .ok after) : ExitsOr state after := by
  by_cases early : fork < .pq
  · exact fun i v w found read far assigned =>
      .inl ((blockKeeps_processEpochAltair early ok).2 electra i v w found read far assigned)
  have pq : .pq ≤ fork := Nat.le_of_not_lt early
  have late : ¬ fork < .hegota := Nat.not_lt_of_le (Nat.le_trans (by decide) pq)
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) pq
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨pre, post, preTrace, registry, tail⟩ := processEpoch_cut .registry
    ((processEpoch_of_altair altair).trans ok)
  -- The stages before the registry updates keep the activation epochs and start no exit.
  have head : BlockKeeps state pre ∧ ActsKept state pre := by
    apply preTrace.transport (fun a b => BlockKeeps a b ∧ ActsKept a b)
      (fun s => ⟨BlockKeeps.refl s, ActsKept.refl s⟩)
      (fun a b => ⟨a.1.trans b.1, a.2.trans b.2⟩)
    intro k member a b action
    have edge := EpochStage.action_cases.mp action
    change k ∈ [.justification, .inactivity, .rewards, .reserveRewards] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact ⟨blockKeeps_processJustificationAndFinalization edge, ActsKept.of_data
        (congrArg (·.data) (processJustificationAndFinalization_keeps edge).2.2.2.2.2.1)⟩
    · have inactive := (by simpa [EpochStage.Edge, altair] using edge :
        processInactivityUpdates config a altair = .ok b)
      refine ⟨blockKeeps_processInactivityUpdates inactive, ?_⟩
      unfold processInactivityUpdates at inactive
      split at inactive
      · simp only [pure, Except.pure, Except.ok.injEq] at inactive
        exact inactive ▸ ActsKept.refl _
      · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at inactive
        obtain ⟨_, _, _, _, rfl⟩ := inactive
        exact ActsKept.of_data
    · exact ⟨BlockKeeps.of_step (frame_processRewardsAndPenalties edge).registryGrows
        (activeStep_processRewardsAndPenalties edge)
        (congrArg (·.validators.data) (processRewardsAndPenalties_frame edge)),
        ActsKept.of_data (congrArg (·.validators.data) (processRewardsAndPenalties_frame edge))⟩
    · exact processReserveRewards_rel (fun a b => BlockKeeps a b ∧ ActsKept a b)
        (fun s => ⟨BlockKeeps.refl s, ActsKept.refl s⟩)
        (fun a b => ⟨a.1.trans b.1, a.2.trans b.2⟩)
        (fun h => ⟨blockKeeps_increaseBalance h,
          ActsKept.of_data (congrArg (·.data) (increaseBalance_validators h))⟩)
        (by simpa [EpochStage.Edge, pq] using edge)
  -- The registry updates prune the records, pass over the entries, seat, and exit the unseated.
  have edge : processRegistryUpdates config pre = .ok post := by
    simpa [EpochStage.Edge] using EpochStage.action_cases.mp registry
  unfold processRegistryUpdates at edge
  simp only [pq, ↓reduceDIte, bind_ok_iff, liftAccessor_ok] at edge
  obtain ⟨pruned, pruneOk, updated, passOk, seated, seatOk, exitOk⟩ := edge
  have prune : BlockKeeps pre pruned ∧ ActsKept pre pruned := by
    unfold pruneAttesterRecords at pruneOk
    obtain ⟨_, _, done⟩ := bind_ok_iff.mp pruneOk
    simp only [pure, Except.pure, Except.ok.injEq] at done
    subst done
    exact ⟨BlockKeeps.of_validators, ActsKept.of_data⟩
  have before : BlockKeeps state updated := head.1.trans <| prune.1.trans <|
    BlockKeeps.foldlM (fun _ _ _ step => blockKeeps_updateRegistryEntryElectra
      (fun h => absurd h early) step) passOk
  have acts : ActsKept state updated := head.2.trans <| prune.2.trans <|
    foldlM_ok_invariant (ActsKept pruned)
      (fun _ _ _ held step => held.trans (actsKept_updateRegistryEntryElectra pq step))
      (ActsKept.refl _) passOk
  have seats := processSeatUpdates_seatBooked seatOk
  have unseated := exitUnseatedEntrants_unactivated exitOk
  -- The later stages keep the exit epochs.
  have rest : OldExitsKept post after := by
    apply tail.transport OldExitsKept (fun _ => .of_data) (fun a b => a.trans b)
    intro k member a b action
    have edge := EpochStage.action_cases.mp action
    cases k <;> simp (config := { decide := true }) at member
    all_goals simp only [EpochStage.Edge, pq, electra, altair, capella, gloas, fulu, early,
      late, and_false, ↓reduceDIte] at edge
    case slashings => exact .of_data (congrArg (·.validators.data) (processSlashings_frame edge))
    case pendingDeposits =>
      simp only [processPendingDepositsAtFork, pq, ↓reduceDIte] at edge
      exact processPendingDeposits_of
        (applyOne := fun s => applyPendingDepositPq config checks s pq) OldExitsKept
        (fun _ => .of_data) (fun a b => a.trans b)
        (fun h => oldExits_applyPendingDepositPq h) (fun _ _ _ => .of_data) edge
    case pendingConsolidations =>
      -- From PQ the pass may raise an effective balance, and it keeps every exit.
      intro i v read
      obtain ⟨w, found, same⟩ := (processPendingConsolidations_kept edge).1.lookup read
      exact ⟨w, found, by simpa using congrArg Validator.exitEpoch same⟩
    case payments => rw [processBuilderPendingPayments_eq edge]; exact .of_data
    case effectiveBalances =>
      intro i v read
      have size := (frame_processEffectiveBalanceUpdates edge).registryGrows
      have h := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp read).1 size
      obtain ⟨v', read', eq⟩ :=
        exitsSame_processEffectiveBalanceUpdates edge i _ (Array.getElem?_eq_getElem h)
      cases Option.some.inj (read.symm.trans read')
      exact ⟨_, Array.getElem?_eq_getElem h, eq⟩
    case slashingsReset =>
      obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge; exact .of_data
    case randaoReset =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge; exact .of_data
    case history =>
      unfold processHistoricalSummariesUpdate at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact .of_data
    case proposerLookahead | ptcWindow =>
      first | unfold processProposerLookahead at edge | unfold processPtcWindow at edge
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge; exact .of_data
    all_goals subst b; exact .of_data
  intro i v w read last unset set
  have inside := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp read).1 before.1.1
  obtain ⟨z, atUpdated⟩ : ∃ z, updated.validators.data[i]? = some z :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  -- An exit by the pass over the entries is of an activated validator.
  refine (Decidable.em (z.exitEpoch = FAR_FUTURE_EPOCH)).elim (fun still => ?_)
    fun moved => .inl (before.2 electra i v z read atUpdated unset moved)
  -- The seat pass keeps the exit, and the exits of the unseated are of unactivated validators.
  obtain ⟨y, atSeated, kept, yAct⟩ := seats.2.2 i z atUpdated
  obtain ⟨p, atPost, -, pEq⟩ := unseated.2 i y atSeated
  obtain ⟨u, atAfter, uExit⟩ := rest i p atPost
  cases Option.some.inj (last.symm.trans atAfter)
  have yExit : y.exitEpoch = z.exitEpoch := by rw [← kept]
  rcases pEq with rfl | ⟨yFar, -⟩
  · exact absurd (uExit.trans (yExit.trans still)) set
  have zFar : z.activationEpoch = FAR_FUTURE_EPOCH := by
    rcases yAct with same | ⟨far, -⟩
    · exact same.symm.trans yFar
    · exact far
  obtain ⟨z', atZ, zAct⟩ := acts i v read
  cases Option.some.inj (atUpdated.symm.trans atZ)
  exact .inr ⟨pq, zAct.symm.trans zFar⟩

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

/-- From Electra, an upgrade that ends before PQ keeps the validators as the same sequence.

The upgrade to PQ assigns them as `upgradeToPq_validators` states. -/
theorem upgradeNext_validators_of_electra {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (electra : .pectra ≤ pre.fork) (computed : upgradeNext config checks pre = .ok post)
    (beforePq : post.val.fork < .pq) :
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

/-! ## Exits through a block at every fork -/

/-- A step of a block keeps the slot and the activation epochs, and assigns exits as `ExitsOr`
states. -/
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

/-- From Electra, a step that keeps activity and starts exits only of activated validators assigns
exits as `ExitsOr` states. -/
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

private theorem blockExits_processVoluntaryExitRequest {pq : .pq ≤ fork}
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

/-- A prefix of the upgrades due at a slot, including the empty prefix. -/
def DueUpgradePrefix (config : Config) (checks : SignatureChecks) :
    ForkedBeaconState preset → ForkedBeaconState preset → Prop :=
  Relation.ReflTransGen fun a b => upgradeDue config a = true ∧
    ∃ h : a.fork < b.fork, upgradeNext config checks a = .ok ⟨b, h⟩

/-- From Electra, a chain step assigns an exit to a validator in one of three ways.

The validator is activated by the start epoch of the step.

Or the slot advances and its due upgrades reach Heze. At the same index, the PQ upgrade assigns
the exiting role: the validator is not registered, and it is not an active validator with
execution credentials that is not exiting. Its exit is the earlier of the old exit and the upgrade
epoch.

Or from PQ the validator has no activation epoch, as an unseated entrant that exits has.

A validator not activated by the start epoch may still have an activation scheduled later. -/
private theorem ChainStep.exit_assigned_activated_cases {forked after : ForkedBeaconState preset}
    (electra : .pectra ≤ forked.fork) (step : ChainStep config checks forked after)
    {i : Nat} {v w : Validator} (before : forked.state.validators.data[i]? = some v)
    (later : after.state.validators.data[i]? = some w) (unset : v.exitEpoch = FAR_FUTURE_EPOCH)
    (set : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    v.activationEpoch ≤ getCurrentEpoch forked.state ∨
      (∃ (advanced : BeaconState preset forked.fork) (heze : BeaconState preset .hegota)
          (upgraded : BeaconState preset .pq) (u : Validator),
        advanceSlot config checks forked.state = .ok advanced ∧
          DueUpgradePrefix config checks ⟨forked.fork, advanced⟩ ⟨.hegota, heze⟩ ∧
          upgradeDue config ⟨.hegota, heze⟩ = true ∧
          forked.fork < .pq ∧ after = ⟨.pq, upgraded⟩ ∧ upgradeToPq config heze = .ok upgraded ∧
          heze.validators.data[i]? = some u ∧ u.exitEpoch = FAR_FUTURE_EPOCH ∧
          (pqRegisteredIndices heze).contains i = false ∧
          (isActiveValidator u (getCurrentEpoch heze) && u.exitEpoch == FAR_FUTURE_EPOCH &&
            hasExecutionWithdrawalCredential u) = false ∧
          w.exitEpoch = min u.exitEpoch (getCurrentEpoch heze)) ∨
      (.pq ≤ forked.fork ∧ v.activationEpoch = FAR_FUTURE_EPOCH) := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    have starts := exitsOr_advanceSlot electra advancedOk
    -- Before PQ the upgrades keep the registry; the upgrade to PQ is the last one.
    have reached := processUpgrades_induction_due
      (property := fun upgraded =>
        (forked.fork ≤ upgraded.fork ∧ .pectra ≤ upgraded.fork ∧
          upgraded.state.validators.data = advanced.validators.data ∧
          DueUpgradePrefix config checks ⟨forked.fork, advanced⟩ upgraded) ∨
        ∃ (heze : BeaconState preset .hegota) (post : BeaconState preset .pq),
          forked.fork ≤ .hegota ∧ upgraded = ⟨.pq, post⟩ ∧ upgradeToPq config heze = .ok post ∧
            heze.validators.data = advanced.validators.data ∧
            DueUpgradePrefix config checks ⟨forked.fork, advanced⟩ ⟨.hegota, heze⟩ ∧
            upgradeDue config ⟨.hegota, heze⟩ = true)
      (fun {pre post} due holds stepOk => by
        rcases holds with ⟨grows, kept, validators, path⟩ | ⟨_, _, _, rfl, -, -⟩
        · by_cases beforePq : post.val.fork < .pq
          · exact .inl ⟨Nat.le_trans grows (Nat.le_of_lt post.2),
              Nat.le_trans kept (Nat.le_of_lt post.2),
              (upgradeNext_validators_of_electra kept stepOk beforePq).trans validators,
              Relation.ReflTransGen.tail path ⟨due, post.property, stepOk⟩⟩
          · obtain ⟨heze, done, rfl, reachedEq, ok⟩ :=
              upgradeNext_pq_cases stepOk (Nat.le_of_not_lt beforePq)
            exact .inr ⟨heze, done, grows, reachedEq, ok, validators, path, due⟩
        · simp only [upgradeNext] at stepOk
          cases stepOk)
      (forked := (⟨_, advanced⟩ : ForkedBeaconState preset))
      (.inl ⟨Nat.le_refl _, electra, rfl, Relation.ReflTransGen.refl⟩) upgraded
    rcases reached with ⟨-, -, validators, -⟩ | ⟨heze, post, early, rfl, ok, validators, path, due⟩
    · -- The registry is that of the advanced state, whose exits start from activity.
      rw [validators] at later
      exact (starts i v w before later unset set).elim .inl
        fun unactivated => .inr (.inr unactivated)
    -- The upgrade to PQ gives each index the record of its role.
    have computedOk := upgradeToPq_validators ok
    obtain ⟨size, roles⟩ := computeValidators_spec computedOk
    have outside : i < post.validators.data.size := (Array.getElem?_eq_some_iff.mp later).1
    have inside : i < heze.validators.data.size := size ▸ outside
    have wEq : post.validators.data[i] = w := (Array.getElem?_eq_some_iff.mp later).2
    have role := roles i inside (by simpa using outside)
    have read : advanced.validators.data[i]? = some heze.validators.data[i] := by
      rw [← validators]
      exact Array.getElem?_eq_getElem inside
    by_cases still : heze.validators.data[i].exitEpoch = FAR_FUTURE_EPOCH
    · -- Only an unregistered validator outside the kept roles gets an exit.
      have written := upgradePqValidator_eq role
      rw [wEq] at written
      refine .inr (.inl ⟨advanced, heze, post, _, advancedOk, path, due,
        Nat.lt_of_le_of_lt early (by decide), rfl, ok, Array.getElem?_eq_getElem inside, still, ?_⟩)
      split at written
      · split at written <;> exact absurd (written ▸ still) set
      split at written
      · exact absurd (written ▸ still) set
      rename_i registered kept
      exact ⟨by simpa using registered, by simpa using kept,
        congrArg Validator.exitEpoch written⟩
    · exact (starts i v _ before read unset still).elim .inl fun unactivated =>
        absurd unactivated.1 (Nat.not_le_of_lt (Nat.lt_of_le_of_lt early (by decide)))
  | block engine signed validateResult computed =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps computed
    rcases (blockExits_processBlock electra run.processedOk).exits i v w before later unset set
      with le | ⟨pq, far⟩
    · exact .inl le
    · exact .inr (.inr ⟨pq, far⟩)


/-- From Electra, a chain step assigns an exit only to a validator activated by its start epoch,
or, once the step reaches PQ, outside the exit queue.

Outside the queue, the upgrade to PQ lowers the exit to the PQ fork epoch, so the validator after
the step is a `PqUnqueuedExit`. Or an epoch exits an unseated entrant, and the validator before the
step was never activated. -/
theorem ChainStep.exit_assigned_activated {forked after : ForkedBeaconState preset}
    (electra : .pectra ≤ forked.fork) (step : ChainStep config checks forked after)
    {i : Nat} {v w : Validator} (before : forked.state.validators.data[i]? = some v)
    (later : after.state.validators.data[i]? = some w) (unset : v.exitEpoch = FAR_FUTURE_EPOCH)
    (set : w.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    v.activationEpoch ≤ getCurrentEpoch forked.state ∨
      (.pq ≤ after.fork ∧
        (PqUnqueuedExit config w ∨ v.activationEpoch = FAR_FUTURE_EPOCH)) := by
  rcases step.exit_assigned_activated_cases electra before later unset set with activated |
    ⟨_, heze, _, u, -, -, due, -, rfl, -, -, far, -, -, lowered⟩ | ⟨pq, unactivated⟩
  · exact .inl activated
  · -- The upgrade to PQ is due at the first slot of the PQ fork epoch.
    have epoch : getCurrentEpoch heze = config.PQ_FORK_EPOCH := by
      simp only [upgradeDue, Config.nextFork, Option.any_some,
        Bool.and_eq_true, beq_iff_eq] at due
      exact due.2
    refine .inr ⟨Nat.le_refl _, .inl (.inr ?_)⟩
    -- The earlier of the far future and the PQ fork epoch is the PQ fork epoch.
    rw [lowered, far, epoch, UInt64.min_def]
    split
    · rename_i high
      apply UInt64.toNat_inj.mp
      have low := config.PQ_FORK_EPOCH.toNat_lt
      have := UInt64.le_iff_toNat_le.mp high
      change 18446744073709551615 ≤ _ at this
      change 18446744073709551615 = _
      omega
    · rfl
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

/-- From PQ, a voluntary exit request keeps the slot and activity.

It keeps the state or starts an ordinary exit. -/
theorem activeStep_processVoluntaryExitRequest {pq : .pq ≤ fork} {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    ActiveStep state after := by
  rcases voluntaryExitRequest_cases_atFork computed with rfl | ⟨_, _, _, _, exited⟩
  · exact ActiveStep.refl _
  · exact (stepKeeps_initiateValidatorExit exited).2

end EthLib.Consensus
