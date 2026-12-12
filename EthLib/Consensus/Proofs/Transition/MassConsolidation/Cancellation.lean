module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Admission
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Transition.Requests

/-!
# Cancellation of a registration, from Heze until PQ

An overwrite, an exit, a slashing or a queued consolidation changes only the entry of its owner.

See heze/beacon-chain.md:315–400 and 725–792 at d6491af02.

An overwrite replaces that entry exactly (`store`, from Admission).

A queued consolidation swap-removes it (`cancel`).

An exit or a slashing swap-removes it only when the validator's exit epoch was `FAR_FUTURE_EPOCH`.

A validator already exiting keeps every entry.

Every entry of another owner stays, including each consolidation entry that names the owner.

So a consolidation entry goes stale when its target writes other data, or starts to exit.

A slashing starts an exit too, unless the target was already exiting.

Nothing marks it. An admitted self-write of the same data and threshold by the target restores it.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base

/-- Swap-remove the entry of `index`, as an exit, a slashing or a queued consolidation does. -/
def cancel (entries : Array ValidatorPQRegistration) (index : ValidatorIndex) :
    Array ValidatorPQRegistration :=
  swapRemoveRegistration entries (·.validatorIndex == index)

/-- Whether a self-registration of the entry's target has the entry's data and threshold.

This is the Heze consolidation guard for a source other than its target and no pending blocker.

It is not the PQ merge test, which also drops a self-entry whose key is a legacy key.

With repeated self-entries, the merge also takes the last eligible one. -/
def matched (entries : Array ValidatorPQRegistration) (r : ValidatorPQRegistration) : Bool :=
  entries.any fun s => s.validatorIndex == r.targetIndex && s.targetIndex == r.targetIndex &&
    s.pqData == r.pqData && s.sweepThreshold == r.sweepThreshold

variable {entries : Array ValidatorPQRegistration} {r item : ValidatorPQRegistration}
  {index : ValidatorIndex}

/-! ## Exact cancellation -/

/-- With distinct owners, cancelling removes exactly the entry of its owner. -/
theorem mem_cancel (distinct : (entries.toList.map (·.validatorIndex)).Nodup) :
    r ∈ cancel entries index ↔ r ∈ entries ∧ r.validatorIndex ≠ index := by
  unfold cancel
  exact ⟨fun member => mem_swapRemoveRegistration (keys := fun s : ValidatorPQRegistration =>
      s.validatorIndex) distinct member,
    fun ⟨member, other⟩ => mem_swapRemoveRegistration_of_ne
      (keys := fun s : ValidatorPQRegistration => s.validatorIndex) member other⟩

/-- Cancelling keeps every entry of another owner, even when owners repeat. -/
theorem cancel_keeps (member : r ∈ entries) (other : r.validatorIndex ≠ index) :
    r ∈ cancel entries index := by
  unfold cancel
  exact mem_swapRemoveRegistration_of_ne (keys := fun s : ValidatorPQRegistration =>
    s.validatorIndex) member other

/-- Cancelling keeps the owners distinct. -/
theorem cancel_nodup (distinct : (entries.toList.map (·.validatorIndex)).Nodup) :
    ((cancel entries index).toList.map (·.validatorIndex)).Nodup :=
  swapRemoveRegistration_nodup distinct

/-- Cancelling keeps distinct owners and the strict ranking of the stored consolidations. -/
theorem rankedRegistrations_cancel (held : RankedRegistrations entries) (index : ValidatorIndex) :
    RankedRegistrations (cancel entries index) :=
  ⟨cancel_nodup held.1, held.2.remove fun _ _ ⟨r, member, edge⟩ =>
    ⟨r, ((mem_cancel held.1).mp member).1, edge⟩⟩

/-! ## Exact replacement -/

/-- An overwrite keeps every entry of another owner, even when owners repeat. -/
theorem store_keeps (member : r ∈ entries) (other : r.validatorIndex ≠ item.validatorIndex) :
    r ∈ store entries item := by
  unfold store
  split
  · rename_i found hit
    have owner : entries[found.val].validatorIndex = item.validatorIndex :=
      beq_iff_eq.mp (Array.findFinIdx?_eq_some_iff.mp hit).1
    obtain ⟨j, inside, rfl⟩ := Array.mem_iff_getElem.mp member
    refine Array.mem_iff_getElem.mpr ⟨j, by simpa using inside, ?_⟩
    rw [Array.getElem_set]
    split
    · rename_i same
      subst same
      exact absurd owner other
    · rfl
  · exact Array.mem_push_of_mem _ member

/-- With distinct owners, an overwrite drops every other entry of its owner. -/
theorem store_replaces (distinct : (entries.toList.map (·.validatorIndex)).Nodup)
    (owner : r.validatorIndex = item.validatorIndex) (changed : r ≠ item) :
    r ∉ store entries item := by
  rw [mem_store distinct]
  rintro (same | ⟨_, other⟩)
  · exact changed same
  · exact other owner

/-! ## Staleness is not permanent -/

/-- For a consolidation entry, the consolidation guard without a pending target is the match. -/
theorem admits_eq_matched (apart : r.validatorIndex ≠ r.targetIndex) :
    admits entries false r.validatorIndex r.targetIndex r.pqData r.sweepThreshold =
      matched entries r := by
  simp [admits, matched, apart]

/-- A target's self-write with other data or threshold keeps an incoming entry, now unmatched. -/
theorem store_stale (distinct : (entries.toList.map (·.validatorIndex)).Nodup)
    (member : r ∈ entries) (apart : r.validatorIndex ≠ r.targetIndex)
    {pqData : Vector UInt8 72} {threshold : UInt16} {slot : Slot}
    (differs : pqData ≠ r.pqData ∨ threshold ≠ r.sweepThreshold) :
    r ∈ store entries ⟨r.targetIndex, r.targetIndex, pqData, threshold, slot⟩ ∧
      matched (store entries ⟨r.targetIndex, r.targetIndex, pqData, threshold, slot⟩) r =
        false := by
  refine ⟨store_keeps member apart, ?_⟩
  cases hit : matched (store entries ⟨r.targetIndex, r.targetIndex, pqData, threshold, slot⟩) r
  · rfl
  · simp only [matched, Array.any_eq_true', Bool.and_eq_true, beq_iff_eq] at hit
    obtain ⟨s, inside, ⟨⟨owner, _⟩, data⟩, same⟩ := hit
    rcases (mem_store distinct).mp inside with rfl | ⟨_, other⟩
    · rcases differs with d | t
      · exact absurd data d
      · exact absurd same t
    · exact absurd owner other

/-- A target's self-write with the entry's data and threshold keeps it and makes it match again.

The entry's own owner sends nothing. -/
theorem store_restore (member : r ∈ entries) (apart : r.validatorIndex ≠ r.targetIndex)
    (slot : Slot) :
    r ∈ store entries ⟨r.targetIndex, r.targetIndex, r.pqData, r.sweepThreshold, slot⟩ ∧
      matched (store entries ⟨r.targetIndex, r.targetIndex, r.pqData, r.sweepThreshold, slot⟩)
        r = true := by
  exact ⟨store_keeps member apart, Array.any_eq_true'.mpr ⟨_, mem_store_self, by simp⟩⟩

/-- A stale entry matches again once its target's self-write is admitted with the old tuple. -/
theorem step_restore (member : r ∈ entries) (apart : r.validatorIndex ≠ r.targetIndex)
    {pending : Bool}    {slot : Slot}
    (admitted : admits entries pending r.targetIndex r.targetIndex r.pqData r.sweepThreshold =
      true) :
    let after := step entries pending r.targetIndex r.targetIndex r.pqData r.sweepThreshold slot
    r ∈ after ∧ matched after r = true := by
  simp only [step, admitted, ↓reduceIte]
  exact store_restore member apart slot

/-- Two stored writes by the target, other data and then the old tuple, make the entry match again.

These are writes of `store`, not accepted requests: `step_restore` needs the second one admitted.

The target's request can fail, since another self-owner may hold its old key, or it may exit. -/
theorem stale_then_restore (distinct : (entries.toList.map (·.validatorIndex)).Nodup)
    (member : r ∈ entries) (apart : r.validatorIndex ≠ r.targetIndex)
    {pqData : Vector UInt8 72} {threshold : UInt16} {slot later : Slot}
    (differs : pqData ≠ r.pqData ∨ threshold ≠ r.sweepThreshold) :
    let stale := store entries ⟨r.targetIndex, r.targetIndex, pqData, threshold, slot⟩
    matched stale r = false ∧
      r ∈ store stale ⟨r.targetIndex, r.targetIndex, r.pqData, r.sweepThreshold, later⟩ ∧
      matched (store stale ⟨r.targetIndex, r.targetIndex, r.pqData, r.sweepThreshold, later⟩) r =
        true := by
  obtain ⟨kept, unmatched⟩ := store_stale distinct member apart (slot := slot) differs
  exact ⟨unmatched, store_restore kept apart later⟩

/-- Cancelling a target keeps each incoming entry, now unmatched. -/
theorem cancel_stale (distinct : (entries.toList.map (·.validatorIndex)).Nodup)
    (member : r ∈ entries) (apart : r.validatorIndex ≠ r.targetIndex) :
    r ∈ cancel entries r.targetIndex ∧ matched (cancel entries r.targetIndex) r = false := by
  refine ⟨cancel_keeps member apart, ?_⟩
  cases hit : matched (cancel entries r.targetIndex) r
  · rfl
  · simp only [matched, Array.any_eq_true', Bool.and_eq_true, beq_iff_eq] at hit
    obtain ⟨s, inside, ⟨⟨owner, _⟩, _⟩, _⟩ := hit
    exact absurd owner ((mem_cancel distinct).mp inside).2

/-! ## The steps that cancel -/

variable {preset : Preset} {fork : Fork} {config : Config} {state after : BeaconState preset fork}
  {heze : .hegota ≤ fork ∧ fork < .pq}

/-- Before PQ, removing the registration of a validator is `cancel`. -/
theorem removeValidatorPqRegistration_registrations :
    ((removeValidatorPqRegistration state index).validatorPqRegistrations heze).data =
      cancel (state.validatorPqRegistrations heze).data index := by
  have pq : ¬.pq ≤ fork := fun h => absurd heze.2 (Nat.not_lt_of_le h)
  simp only [pq, ↓reduceIte, cancel]

/-- Before PQ, an exit cancels the validator's entry exactly when it has not started to exit.

A validator that already exits keeps every entry, as `initiate_validator_exit` returns early. -/
theorem initiateValidatorExit_registrations
    (computed : initiateValidatorExit config state index = .ok after) :
    ∃ v, state.validators.data[index.toNat]? = some v ∧
      (after.validatorPqRegistrations heze).data =
        if v.exitEpoch = FAR_FUTURE_EPOCH then
          cancel (state.validatorPqRegistrations heze).data index
        else (state.validatorPqRegistrations heze).data := by
  obtain ⟨v, found, ⟨exiting, rfl⟩ | ⟨live, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact ⟨v, getValidator_eq_ok_iff.mp found, by simp [exiting]⟩
  obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
  obtain ⟨_, rfl⟩ := setValidator_ok set
  exact ⟨v, getValidator_eq_ok_iff.mp found, by
    simp only [live, ↓reduceIte]
    exact removeValidatorPqRegistration_registrations⟩

/-- Before PQ, slashing cancels exactly as its exit does; its other writes keep the entries.

So it cancels the validator's entry exactly when the validator had not started to exit. -/
theorem slashValidator_registrations {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config state index whistleblower = .ok after) :
    ∃ v, state.validators.data[index.toNat]? = some v ∧
      (after.validatorPqRegistrations heze).data =
        if v.exitEpoch = FAR_FUTURE_EPOCH then
          cancel (state.validatorPqRegistrations heze).data index
        else (state.validatorPqRegistrations heze).data := by
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  have exited := initiateValidatorExit_registrations (heze := heze) run.exitedOk
  have write := run.markedOk
  rw [setValidator_eq_setValidatorAt] at write
  obtain ⟨_, marked⟩ := setValidatorAt_ok write
  obtain ⟨_, set⟩ := decreaseBalance_ok run.loweredOk
  obtain ⟨_, lowered⟩ := setBalance_ok set
  obtain ⟨_, set⟩ := increaseBalance_ok run.raisedOk
  obtain ⟨_, raised⟩ := setBalance_ok set
  obtain ⟨_, set⟩ := increaseBalance_ok run.lastOk
  obtain ⟨_, last⟩ := setBalance_ok set
  have same : (run.result.validatorPqRegistrations heze).data =
      (run.exited.validatorPqRegistrations heze).data := by
    rw [run.result_writes, last]
    change (run.raised.validatorPqRegistrations heze).data = _
    rw [raised]
    change (run.lowered.validatorPqRegistrations heze).data = _
    rw [lowered]
    change (run.marked.validatorPqRegistrations heze).data = _
    rw [marked]
    rfl
  rw [same]
  exact exited

/-- Before PQ, queueing a consolidation cancels the source's entry and keeps every other one. -/
theorem queueConsolidation_registrations {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (ok : queueConsolidation config state electra sourceIndex source targetIndex = .ok after) :
    (after.validatorPqRegistrations heze).data =
      cancel (state.validatorPqRegistrations heze).data sourceIndex := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  obtain ⟨_, written⟩ := setValidator_ok run.writtenOk
  have base : (run.written.validatorPqRegistrations heze).data =
      (state.validatorPqRegistrations heze).data := by
    rw [written]
    rfl
  rw [ConsolidationRun.result, removeValidatorPqRegistration_registrations]
  exact congrArg (cancel · sourceIndex) base

end EthLib.Consensus.MassConsolidation.Ranked
