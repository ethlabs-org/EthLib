module

public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Transition.PqRegistrations
import Std.Data.TreeSet.Lemmas

/-!
# Proofs: a registered validator has not started to exit

From Heze and before PQ, a PQ registration names a validator whose exit epoch is
`FAR_FUTURE_EPOCH`.

A registration request admits only such a validator, and the two steps that start an exit,
`initiateValidatorExit` and `queueConsolidation`, remove the registration before PQ.

Every other step keeps the registrations and each exit epoch that is `FAR_FUTURE_EPOCH`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- From Heze and before PQ, each registered validator has not started to exit. -/
def RegistrationsUnexited (state : BeaconState preset fork) : Prop :=
  ∀ (heze : .hegota ≤ fork), fork < .pq →
    ∀ r ∈ (state.validatorPqRegistrations heze).data, ∃ v,
      state.validators.data[r.validatorIndex.toNat]? = some v ∧
        v.exitEpoch = FAR_FUTURE_EPOCH

/-- Outside Heze the invariant holds of every state. -/
theorem RegistrationsUnexited.of_not_heze (outside : ¬(.hegota ≤ fork ∧ fork < .pq))
    (state : BeaconState preset fork) : RegistrationsUnexited state :=
  fun heze early => absurd ⟨heze, early⟩ outside

namespace RegistrationsUnexited

/-- A step that keeps the invariant. -/
def Kept (state after : BeaconState preset fork) : Prop :=
  RegistrationsUnexited state → RegistrationsUnexited after

theorem Kept.refl (state : BeaconState preset fork) : Kept state state := id

theorem Kept.trans {first second third : BeaconState preset fork} (one : Kept first second)
    (two : Kept second third) : Kept first third := two ∘ one

theorem Kept.of_not_heze (outside : ¬(.hegota ≤ fork ∧ fork < .pq)) : Kept state after :=
  fun _ => _root_.EthLib.Consensus.RegistrationsUnexited.of_not_heze outside after

/-- A step that drops no registration it did not have, and keeps each unstarted exit. -/
def Frame (state after : BeaconState preset fork) : Prop :=
  (∀ (heze : .hegota ≤ fork), ∀ r ∈ (after.validatorPqRegistrations heze).data,
      r ∈ (state.validatorPqRegistrations heze).data) ∧
    ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
      v.exitEpoch = FAR_FUTURE_EPOCH →
        ∃ w, after.validators.data[i]? = some w ∧ w.exitEpoch = FAR_FUTURE_EPOCH

theorem Frame.refl (state : BeaconState preset fork) : Frame state state :=
  ⟨fun _ _ m => m, fun _ v found far => ⟨v, found, far⟩⟩

theorem Frame.trans {first second third : BeaconState preset fork} (one : Frame first second)
    (two : Frame second third) : Frame first third := by
  refine ⟨fun heze r m => one.1 heze r (two.1 heze r m), fun i v found far => ?_⟩
  obtain ⟨u, middle, far'⟩ := one.2 i v found far
  exact two.2 i u middle far'

theorem Frame.kept (frame : Frame state after) : Kept state after := by
  intro holds heze early r member
  obtain ⟨v, found, far⟩ := holds heze early r (frame.1 heze r member)
  exact frame.2 _ v found far

theorem Frame.of_eq
    (registrations : after.validatorPqRegistrations = state.validatorPqRegistrations := by rfl)
    (validators : after.validators.data = state.validators.data := by rfl) : Frame state after :=
  ⟨fun _ r m => by rw [registrations] at m; exact m,
    fun _ v found far => ⟨v, by rw [validators]; exact found, far⟩⟩

theorem Frame.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s x s', step s x = .ok s' → Frame s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : Frame state after :=
  foldlM_ok_invariant (Frame state) (fun _ _ _ before ok => before.trans (keeps _ _ _ ok))
    (Frame.refl state) computed

theorem Kept.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s x s', step s x = .ok s' → Kept s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : Kept state after :=
  foldlM_ok_invariant (Kept state) (fun _ _ _ before ok => before.trans (keeps _ _ _ ok))
    (Kept.refl state) computed

/-- A write of a validator that keeps its exit epoch. -/
theorem Frame.setValidatorAt {position : Nat} {old new : Validator}
    (found : getValidatorAt state position = .ok old)
    (set : state.setValidatorAt position new = .ok after)
    (exit : new.exitEpoch = old.exitEpoch) : Frame state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : state.validators.data[position] = old := by
    simpa [getValidatorAt, inside] using found
  refine ⟨fun _ r m => m, fun j v read far => ?_⟩
  by_cases same : j = position
  · subst same
    obtain rfl : v = old := by simpa [Array.getElem?_eq_getElem inside, oldEq] using read.symm
    exact ⟨new, by
      simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside],
      exit.trans far⟩
  · refine ⟨v, ?_, far⟩
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, Ne.symm same, ↓reduceIte]
    exact read

theorem Frame.setValidator {index : ValidatorIndex} {old new : Validator}
    (found : getValidator state index = .ok old)
    (set : state.setValidator index new = .ok after)
    (exit : new.exitEpoch = old.exitEpoch) : Frame state after :=
  Frame.setValidatorAt (by rwa [← getValidator_eq_getValidatorAt])
    (by rwa [← setValidator_eq_setValidatorAt]) exit

/-- An append to the registry. -/
theorem Frame.push {validator : Validator}
    (added : after.validators.data = state.validators.data.push validator)
    (registrations : after.validatorPqRegistrations = state.validatorPqRegistrations := by rfl) :
    Frame state after := by
  refine ⟨fun _ r m => by rw [registrations] at m; exact m, fun j v before far => ?_⟩
  have inside := (Array.getElem?_eq_some_iff.mp before).1
  refine ⟨v, ?_, far⟩
  rw [added, Array.getElem?_push_lt inside, ← Array.getElem?_eq_getElem inside]
  exact before

theorem Frame.increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : Frame state after := by
  obtain ⟨_, set⟩ := increaseBalance_ok computed
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact .of_eq

theorem Frame.decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : Frame state after := by
  obtain ⟨_, set⟩ := decreaseBalance_ok computed
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact .of_eq

/-! ## The writers -/

/-- Before PQ, starting an exit removes the registration of the validator. -/
theorem kept_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) : Kept state after := by
  intro holds
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · exact holds
  obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  intro heze early r member
  have notPq : ¬Fork.pq ≤ fork := Nat.not_le_of_lt early
  simp only [BeaconState.putValidator, notPq, ↓reduceIte, Array.mem_filter, bne_iff_ne,
    ne_eq] at member
  obtain ⟨member, other⟩ := member
  obtain ⟨v, found, far⟩ := holds heze early r member
  refine ⟨v, ?_, far⟩
  have apart : r.validatorIndex.toNat ≠ index.toNat := fun same => other (UInt64.toNat_inj.mp same)
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set, Ne.symm apart, ↓reduceIte]
  exact found

private theorem kept_with {state : BeaconState preset fork}
    (heze : .hegota ≤ fork) (holds : RegistrationsUnexited state) {v : UInt64}
    (index : v.toNat < state.validators.data.size)
    (far : state.validators.data[v.toNat].exitEpoch = FAR_FUTURE_EPOCH)
    {regs : Array ValidatorPQRegistration}
    (sub : ∀ r ∈ regs, r ∈ (state.validatorPqRegistrations heze).data ∨ r.validatorIndex = v) :
    RegistrationsUnexited { state with validatorPqRegistrations := fun _ => ⟨regs⟩ } := by
  intro heze' early r member
  rcases sub r member with old | rfl
  · exact holds heze' early r old
  · exact ⟨_, Array.getElem?_eq_getElem index, far⟩

/-- A registration request admits only a validator that has not started to exit. -/
theorem kept_processValidatorPqRegistrationRequest {heze : .hegota ≤ fork}
    {request : ValidatorPQRegistrationRequest}
    (computed : processValidatorPqRegistrationRequest state heze request = .ok after) :
    Kept state after := by
  intro holds
  unfold processValidatorPqRegistrationRequest at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' split at computed
  all_goals try (cases computed; exact holds)
  all_goals try (cases computed; done)
  case h_1 =>
    rename_i _ position _ _ v conv far _ _ _ _ _ _
    have index : v.toNat = position.val := by
      cases h : Uint64.ofNatChecked position.val with
      | error e => simp [liftAccessor, liftArith, Except.mapError, h] at conv
      | ok k =>
        simp [liftAccessor, liftArith, Except.mapError, h] at conv
        subst conv
        exact (Uint64.ofNatChecked_ok_iff.mp h).2
    have inside : v.toNat < state.validators.data.size := index ▸ position.isLt
    have far' : state.validators.data[v.toNat].exitEpoch = FAR_FUTURE_EPOCH := by
      simp only [index]
      simpa using far
    cases computed
    apply kept_with heze holds inside far'
    intro r member
    exact (Array.mem_or_eq_of_mem_set member).imp id (fun eq => by rw [eq])
  case h_2 =>
    rename_i _ position _ _ v conv far _ _ _ _ _
    have index : v.toNat = position.val := by
      cases h : Uint64.ofNatChecked position.val with
      | error e => simp [liftAccessor, liftArith, Except.mapError, h] at conv
      | ok k =>
        simp [liftAccessor, liftArith, Except.mapError, h] at conv
        subst conv
        exact (Uint64.ofNatChecked_ok_iff.mp h).2
    have inside : v.toNat < state.validators.data.size := index ▸ position.isLt
    have far' : state.validators.data[v.toNat].exitEpoch = FAR_FUTURE_EPOCH := by
      simp only [index]
      simpa using far
    cases computed
    apply kept_with heze holds inside far'
    intro r member
    rw [Array.mem_push] at member
    exact member.imp id (fun eq => by rw [eq])

end RegistrationsUnexited

end EthLib.Consensus
