module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Cancellation
import Mathlib.Data.List.Nodup

/-!
# Positions in the validator PQ registration list, from Heze until PQ

See heze/beacon-chain.md:318–325 and 725–792 at ad64fb622.

Admission and Cancellation give membership only; this file gives positions.

An accepted request of a source with no entry appends its entry at the end (`request_appends`).

An accepted request of a source with an entry overwrites it in place (`request_overwrites`).

That entry keeps its position, and its slot becomes the current slot.

A request that a guard rejects returns the state itself (`request_ok_cases`).

Removing a validator's entry copies the last entry into its position (`cancel_eq_set_pop`).

It then drops the last position; without an entry the list stays (`cancel_eq_self`).

`removeValidatorPqRegistration_registrations` (Cancellation) reads the removal as `cancel`.

So a removal moves the last entry forward.

Removing the entry of a third party can then swap two sources of one target (`cancel_reorders`).

These statements cover only these handlers, and say nothing of other writers of the list.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base

variable {entries : Array ValidatorPQRegistration} {item : ValidatorPQRegistration}

/-! ## A write -/

/-- A write for an owner with no entry appends the item at the end. -/
theorem store_eq_push (fresh : ∀ r ∈ entries, r.validatorIndex ≠ item.validatorIndex) :
    store entries item = entries.push item := by
  unfold store
  split
  · rename_i found hit
    exact (fresh _ (Array.getElem_mem found.isLt)
      (by simpa using (Array.findFinIdx?_eq_some_iff.mp hit).1)).elim
  · rfl

/-- A write for an owner whose first entry stands at `i` overwrites that entry in place. -/
theorem store_eq_set {i : Nat} (inside : i < entries.size)
    (owner : entries[i].validatorIndex = item.validatorIndex)
    (first : ∀ j (below : j < i), entries[j].validatorIndex ≠ item.validatorIndex) :
    store entries item = entries.set i item inside := by
  have hit : entries.findFinIdx? (·.validatorIndex == item.validatorIndex) = some ⟨i, inside⟩ :=
    Array.findFinIdx?_eq_some_iff.mpr ⟨by simpa using owner, fun j below => by
      simpa using first j below⟩
  unfold store
  rw [hit]

/-- With distinct owners, a write for an owner with an entry at `i` overwrites it in place. -/
theorem store_eq_set_of_nodup (distinct : (entries.toList.map (·.validatorIndex)).Nodup)
    {i : Nat} (inside : i < entries.size)
    (owner : entries[i].validatorIndex = item.validatorIndex) :
    store entries item = entries.set i item inside := by
  refine store_eq_set inside owner fun j below same => ?_
  have key : (entries.toList.map (·.validatorIndex))[j]'(by simp; omega) =
      (entries.toList.map (·.validatorIndex))[i]'(by simpa using inside) := by
    simp only [List.getElem_map, Array.getElem_toList]
    rw [same, owner]
  exact Nat.ne_of_lt below ((List.Nodup.getElem_inj_iff distinct).mp key)

/-- A rejected request keeps every position. -/
theorem step_rejected {pending : Bool} {source target : ValidatorIndex}
    {pqData : Vector UInt8 72} {threshold : UInt16} {slot : Slot}
    (rejected : admits entries pending source target pqData threshold = false) :
    step entries pending source target pqData threshold slot = entries := by
  simp [step, rejected]

/-! ## A request -/

variable {preset : Preset} {fork : Fork}
  {state : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}
  {request : ValidatorPQRegistrationRequest} {source target : ValidatorIndex}

/-- An accepted request of a source with no entry appends its entry, with the current slot.

Every earlier entry keeps its position. -/
theorem request_appends (checked : SourceChecked state request source target)
    (accepted : admits (state.validatorPqRegistrations heze).data
      (pendingTarget state heze source) source target request.pqData
      request.sweepThreshold = true)
    (fresh : ∀ r ∈ (state.validatorPqRegistrations heze).data, r.validatorIndex ≠ source) :
    ∃ after, processValidatorPqRegistrationRequest state heze request = .ok after ∧
      (after.validatorPqRegistrations heze).data = (state.validatorPqRegistrations heze).data.push
        ⟨source, target, request.pqData, request.sweepThreshold, state.slot⟩ := by
  refine ⟨_, request_eq checked, ?_⟩
  rw [admitted_registrations]
  simp only [step, accepted, ↓reduceIte]
  exact store_eq_push fresh

/-- With distinct owners, an accepted request of a source whose entry stands at `i` overwrites it.

The entry keeps position `i`, its slot becomes `state.slot`, and every other position stays. -/
theorem request_overwrites (checked : SourceChecked state request source target)
    (distinct : ((state.validatorPqRegistrations heze).data.toList.map (·.validatorIndex)).Nodup)
    (accepted : admits (state.validatorPqRegistrations heze).data
      (pendingTarget state heze source) source target request.pqData
      request.sweepThreshold = true)
    {i : Nat} (inside : i < (state.validatorPqRegistrations heze).data.size)
    (owner : (state.validatorPqRegistrations heze).data[i].validatorIndex = source) :
    ∃ after, processValidatorPqRegistrationRequest state heze request = .ok after ∧
      (after.validatorPqRegistrations heze).data = (state.validatorPqRegistrations heze).data.set i
        ⟨source, target, request.pqData, request.sweepThreshold, state.slot⟩ inside := by
  refine ⟨_, request_eq checked, ?_⟩
  rw [admitted_registrations]
  simp only [step, accepted, ↓reduceIte]
  exact store_eq_set_of_nodup distinct inside owner

/-- A request that succeeds either keeps the state or is checked, admitted and written.

Each failing guard of the request returns the state itself.

So a rejected request keeps every position of the list. -/
theorem request_ok_cases {after : BeaconState preset fork}
    (ok : processValidatorPqRegistrationRequest state heze request = .ok after) :
    after = state ∨ ∃ s t, SourceChecked state request s t ∧
      admits (state.validatorPqRegistrations heze).data (pendingTarget state heze s) s t
        request.pqData request.sweepThreshold = true ∧
      after = admitted state heze request s t := by
  by_cases checked : ∃ s t, SourceChecked state request s t
  · obtain ⟨s, t, checked⟩ := checked
    rw [request_eq checked] at ok
    cases ok
    by_cases accepted : admits (state.validatorPqRegistrations heze).data
        (pendingTarget state heze s) s t request.pqData request.sweepThreshold = true
    · exact .inr ⟨s, t, checked, accepted, rfl⟩
    · exact .inl (by simp [admitted, accepted])
  · left
    unfold processValidatorPqRegistrationRequest at ok
    rcases src : findValidatorByPubkey state request.sourcePubkey with _ | p
    · simp only [src, pure, Except.pure, Except.ok.injEq] at ok
      exact ok.symm
    rcases tgt : findValidatorByPubkey state request.targetPubkey with _ | q
    · simp only [src, tgt, pure, Except.pure, Except.ok.injEq] at ok
      exact ok.symm
    rcases sIndex : Uint64.ofNatChecked p.val with _ | s
    · simp [src, tgt, sIndex, liftAccessor, liftArith, Except.mapError, bind, Except.bind] at ok
    rcases tIndex : Uint64.ofNatChecked q.val with _ | t
    · simp [src, tgt, sIndex, tIndex, liftAccessor, liftArith, Except.mapError, bind,
        Except.bind] at ok
    by_cases live : state.validators.data[p.val].exitEpoch = FAR_FUTURE_EPOCH
    · by_cases execution : hasExecutionWithdrawalCredential state.validators.data[p.val] = true
      · by_cases sender : credentialAddress state.validators.data[p.val].withdrawalCredentials =
            request.sourceAddress
        · exact (checked ⟨s, t, p, q, src, tgt, sIndex, tIndex, live, execution, sender⟩).elim
        · simp [src, tgt, sIndex, tIndex, live, execution, sender, liftAccessor, liftArith,
            Except.mapError, bind, Except.bind, pure, Except.pure] at ok
          exact ok.symm
      · simp [src, tgt, sIndex, tIndex, live, execution, liftAccessor, liftArith,
          Except.mapError, bind, Except.bind, pure, Except.pure] at ok
        exact ok.symm
    · simp [src, tgt, sIndex, tIndex, live, liftAccessor, liftArith, Except.mapError, bind,
        Except.bind, pure, Except.pure] at ok
      exact ok.symm

/-! ## A removal -/

variable {v : ValidatorIndex}

/-- Removing the entry of `v`, whose first entry stands at `i`, copies the last entry to `i`.

It then drops the last position, as `remove_validator_pq_registration` does. -/
theorem cancel_eq_set_pop {i : Nat} (inside : i < entries.size)
    (owner : entries[i].validatorIndex = v)
    (first : ∀ j (below : j < i), entries[j].validatorIndex ≠ v) :
    cancel entries v = (entries.set i (entries[entries.size - 1]'(by omega)) inside).pop := by
  have hit : entries.findFinIdx? (·.validatorIndex == v) = some ⟨i, inside⟩ :=
    Array.findFinIdx?_eq_some_iff.mpr ⟨by simpa using owner, fun j below => by
      simpa using first j below⟩
  unfold cancel swapRemoveRegistration
  rw [hit]
  apply Array.ext (by simp)
  intro k bound _
  have short : k < entries.size - 1 := by simpa using bound
  simp only [Array.getElem_pop, Array.getElem_swap, Array.getElem_set]
  by_cases at_i : k = i
  · subst at_i
    simp
  · simp [at_i, Ne.symm at_i, Nat.ne_of_lt short]

/-- With distinct owners, removing the entry of `v` at `i` copies the last entry to `i`. -/
theorem cancel_eq_set_pop_of_nodup (distinct : (entries.toList.map (·.validatorIndex)).Nodup)
    {i : Nat} (inside : i < entries.size) (owner : entries[i].validatorIndex = v) :
    cancel entries v = (entries.set i (entries[entries.size - 1]'(by omega)) inside).pop := by
  refine cancel_eq_set_pop inside owner fun j below same => ?_
  have key : (entries.toList.map (·.validatorIndex))[j]'(by simp; omega) =
      (entries.toList.map (·.validatorIndex))[i]'(by simpa using inside) := by
    simp only [List.getElem_map, Array.getElem_toList]
    rw [same, owner]
  exact Nat.ne_of_lt below ((List.Nodup.getElem_inj_iff distinct).mp key)

/-- Removing the entry of a validator with no entry keeps the list. -/
theorem cancel_eq_self (absent : ∀ r ∈ entries, r.validatorIndex ≠ v) :
    cancel entries v = entries := by
  unfold cancel swapRemoveRegistration
  have miss : entries.findFinIdx? (·.validatorIndex == v) = none :=
    Array.findFinIdx?_eq_none_iff.mpr fun r member => by simpa using absent r member
  rw [miss]

/-- After removing the entry of `v` at `i`, position `i` holds the old last entry.

Every other position below the old last one keeps its entry. -/
theorem getElem_cancel {i : Nat} (inside : i < entries.size)
    (owner : entries[i].validatorIndex = v)
    (first : ∀ j (below : j < i), entries[j].validatorIndex ≠ v)
    {k : Nat} (bound : k < (cancel entries v).size) :
    (cancel entries v)[k] = if k = i then entries[entries.size - 1]'(by omega)
      else entries[k]'(by
        rw [cancel_eq_set_pop inside owner first] at bound
        simp at bound
        omega) := by
  simp only [cancel_eq_set_pop inside owner first, Array.getElem_pop, Array.getElem_set,
    eq_comm (a := i)]

/-- Removing the entry of `v` at `i` drops one position. -/
theorem size_cancel {i : Nat} (inside : i < entries.size)
    (owner : entries[i].validatorIndex = v)
    (first : ∀ j (below : j < i), entries[j].validatorIndex ≠ v) :
    (cancel entries v).size = entries.size - 1 := by
  simp [cancel_eq_set_pop inside owner first]

/-! ## A removal reorders the sources of one target -/

/-- The PQ data of the target in `cancel_reorders`: zeroed, so its consolidations send it too. -/
def reorderTargetData : Vector UInt8 72 := Vector.replicate 72 0

/-- The PQ data of the third party in `cancel_reorders`. -/
def reorderThirdData : Vector UInt8 72 := Vector.replicate 72 1

/-- The registrations after four accepted requests, from empty registrations, in slot 5.

Target 0 and third party 1 self-register, then sources 2 and 3 consolidate into 0. -/
def reorderEntries : Array ValidatorPQRegistration :=
  step (step (step (step #[] false 0 0 reorderTargetData 0 5) false 1 1 reorderThirdData 0 5)
    false 2 0 reorderTargetData 0 5) false 3 0 reorderTargetData 0 5

/-- Removing the entry of an unrelated third party can swap two sources of one target.

From empty registrations, target 0 and third party 1 self-register, and the guards admit each.

Then sources 2 and 3 consolidate into 0, both admitted, so 2 stands before 3.

Validator 1 is neither source nor the target, and its entry names itself.

Removing its entry moves the last entry, that of 3, into its position, ahead of 2.

So a removal unrelated to the target changes the order in which its sources stand. -/
theorem cancel_reorders :
    admits #[] false 0 0 reorderTargetData 0 = true ∧
      admits (step #[] false 0 0 reorderTargetData 0 5) false 1 1 reorderThirdData 0 = true ∧
      admits (step (step #[] false 0 0 reorderTargetData 0 5) false 1 1 reorderThirdData 0 5)
        false 2 0 reorderTargetData 0 = true ∧
      admits (step (step (step #[] false 0 0 reorderTargetData 0 5) false 1 1 reorderThirdData
        0 5) false 2 0 reorderTargetData 0 5) false 3 0 reorderTargetData 0 = true ∧
      reorderEntries.map (·.validatorIndex) = #[0, 1, 2, 3] ∧
      reorderEntries.map (·.targetIndex) = #[0, 1, 0, 0] ∧
      reorderEntries.findIdx? (·.validatorIndex == 2) = some 2 ∧
      reorderEntries.findIdx? (·.validatorIndex == 3) = some 3 ∧
      (cancel reorderEntries 1).map (·.validatorIndex) = #[0, 3, 2] ∧
      (cancel reorderEntries 1).map (·.targetIndex) = #[0, 0, 0] ∧
      (cancel reorderEntries 1).findIdx? (·.validatorIndex == 2) = some 2 ∧
      (cancel reorderEntries 1).findIdx? (·.validatorIndex == 3) = some 1 := by
  have key : pqKey reorderTargetData ≠ pqKey reorderThirdData := by
    intro same
    have first := congrArg (·[0]) same
    simp [pqKey, reorderTargetData, reorderThirdData] at first
  have a0 : admits #[] false 0 0 reorderTargetData 0 = true := by simp [admits]
  have s0 : step #[] false 0 0 reorderTargetData 0 5 = #[⟨0, 0, reorderTargetData, 0, 5⟩] := by
    simp [step, admits, store]
  have a1 : admits #[⟨0, 0, reorderTargetData, 0, 5⟩] false 1 1 reorderThirdData 0 = true := by
    simp [admits, isConsolidationEntry, key]
  have s1 : step #[⟨0, 0, reorderTargetData, 0, 5⟩] false 1 1 reorderThirdData 0 5 =
      #[⟨0, 0, reorderTargetData, 0, 5⟩, ⟨1, 1, reorderThirdData, 0, 5⟩] := by
    simp only [step, a1, ↓reduceIte]
    rw [store_eq_push (by simp)]
    rfl
  have a2 : admits #[⟨0, 0, reorderTargetData, 0, 5⟩, ⟨1, 1, reorderThirdData, 0, 5⟩] false 2 0
      reorderTargetData 0 = true := by
    simp [admits, reorderTargetData]
  have s2 : step #[⟨0, 0, reorderTargetData, 0, 5⟩, ⟨1, 1, reorderThirdData, 0, 5⟩] false 2 0
      reorderTargetData 0 5 = #[⟨0, 0, reorderTargetData, 0, 5⟩, ⟨1, 1, reorderThirdData, 0, 5⟩,
        ⟨2, 0, reorderTargetData, 0, 5⟩] := by
    simp only [step, a2, ↓reduceIte]
    rw [store_eq_push (by simp)]
    rfl
  have a3 : admits #[⟨0, 0, reorderTargetData, 0, 5⟩, ⟨1, 1, reorderThirdData, 0, 5⟩,
      ⟨2, 0, reorderTargetData, 0, 5⟩] false 3 0 reorderTargetData 0 = true := by
    simp [admits, reorderTargetData]
  have s3 : step #[⟨0, 0, reorderTargetData, 0, 5⟩, ⟨1, 1, reorderThirdData, 0, 5⟩,
      ⟨2, 0, reorderTargetData, 0, 5⟩] false 3 0 reorderTargetData 0 5 =
      #[⟨0, 0, reorderTargetData, 0, 5⟩, ⟨1, 1, reorderThirdData, 0, 5⟩,
        ⟨2, 0, reorderTargetData, 0, 5⟩, ⟨3, 0, reorderTargetData, 0, 5⟩] := by
    simp only [step, a3, ↓reduceIte]
    rw [store_eq_push (by simp)]
    rfl
  have entries : reorderEntries = #[⟨0, 0, reorderTargetData, 0, 5⟩,
      ⟨1, 1, reorderThirdData, 0, 5⟩, ⟨2, 0, reorderTargetData, 0, 5⟩,
      ⟨3, 0, reorderTargetData, 0, 5⟩] := by
    rw [reorderEntries, s0, s1, s2, s3]
  have removed : cancel #[⟨0, 0, reorderTargetData, 0, 5⟩, ⟨1, 1, reorderThirdData, 0, 5⟩,
      ⟨2, 0, reorderTargetData, 0, 5⟩, ⟨3, 0, reorderTargetData, 0, 5⟩] 1 =
      #[⟨0, 0, reorderTargetData, 0, 5⟩, ⟨3, 0, reorderTargetData, 0, 5⟩,
        ⟨2, 0, reorderTargetData, 0, 5⟩] :=
    (cancel_eq_set_pop (v := 1) (i := 1) (by simp) (by rfl) fun j below => by
      obtain rfl : j = 0 := by omega
      simp).trans rfl
  refine ⟨a0, by rw [s0]; exact a1, by rw [s0, s1]; exact a2, by rw [s0, s1, s2]; exact a3,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [entries, removed] <;> simp <;> decide

end EthLib.Consensus.MassConsolidation.Ranked
