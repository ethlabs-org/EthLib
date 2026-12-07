module

public import EthLib.Consensus.Proofs.Transition.PqDepartedCounts
public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
public import EthLib.Consensus.Proofs.Transition.EpochPending
public import EthLib.Consensus.Proofs.Transition.EpochRewards
public import EthLib.Consensus.Proofs.Transition.EpochUpdates
public import EthLib.Consensus.Proofs.Transition.EpochJustification
public import EthLib.Consensus.Proofs.Transition.BuilderPayments
public import EthLib.Consensus.Proofs.Transition.Requests
public import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# Proofs: an epoch keeps the validators that have an exit epoch

At every fork a successful epoch keeps the exit epoch of each validator that has one, at its index.

It never raises the activation epoch of such a validator.

Every write of an epoch is to a validator with no exit epoch, or keeps both epochs.
-/

@[expose] public section

namespace EthLib.Consensus.PqDepartedCounts

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## Writes to the registry -/

/-- A write keeps the exited validators when it keeps both epochs of one that has an exit epoch.
-/
theorem exitedKept_putValidator {state : BeaconState preset fork} {i : Nat}
    (inside : i < state.validators.data.size) {w : Validator}
    (entry : state.validators.data[i].exitEpoch ≠ FAR_FUTURE_EPOCH →
      w.exitEpoch = state.validators.data[i].exitEpoch ∧
        w.activationEpoch ≤ state.validators.data[i].activationEpoch) :
    ExitedKept state (state.putValidator i inside w) := by
  intro j v found assigned
  have data : (state.putValidator i inside w).validators.data =
      state.validators.data.set i w inside := rfl
  by_cases here : j = i
  · subst here
    rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at found
    subst found
    obtain ⟨exit, activation⟩ := entry assigned
    exact ⟨w, by rw [data]; simp, exit, activation⟩
  · exact ⟨v, by rw [data, Array.getElem?_set_ne inside (Ne.symm here)]; exact found, rfl,
      UInt64.le_refl _⟩

/-- A write that keeps the exited validators of a first state, against that first state. -/
theorem ExitedKept.putValidator {other : Fork} {start : BeaconState preset other}
    {state : BeaconState preset fork} (kept : ExitedKept start state) {i : Nat}
    (inside : i < state.validators.data.size) {w : Validator}
    (entry : ∀ v, start.validators.data[i]? = some v → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      w.exitEpoch = v.exitEpoch ∧ w.activationEpoch ≤ v.activationEpoch) :
    ExitedKept start (state.putValidator i inside w) := by
  intro j v found assigned
  have data : (state.putValidator i inside w).validators.data =
      state.validators.data.set i w inside := rfl
  by_cases here : j = i
  · subst here
    obtain ⟨exit, activation⟩ := entry v found assigned
    exact ⟨w, by rw [data]; simp, exit, activation⟩
  · obtain ⟨u, read, exit, activation⟩ := kept j v found assigned
    exact ⟨u, by rw [data, Array.getElem?_set_ne inside (Ne.symm here)]; exact read, exit,
      activation⟩

/-- A step that keeps the registry keeps the exited validators of a first state. -/
theorem ExitedKept.of_data {other second : Fork} {start : BeaconState preset other}
    {state : BeaconState preset fork} {after : BeaconState preset second}
    (kept : ExitedKept start state) (same : after.validators.data = state.validators.data) :
    ExitedKept start after :=
  kept.trans (ExitedKept.of_validators same)

/-- An append to the registry keeps the exited validators of a first state. -/
theorem ExitedKept.push {other : Fork} {start : BeaconState preset other}
    {state after : BeaconState preset fork} (kept : ExitedKept start state) {x : Validator}
    (added : after.validators.data = state.validators.data.push x) : ExitedKept start after := by
  intro j v found assigned
  obtain ⟨u, read, exit, activation⟩ := kept j v found assigned
  refine ⟨u, ?_, exit, activation⟩
  rw [added, Array.getElem?_push]
  have := (Array.getElem?_eq_some_iff.mp read).1
  simp [show j ≠ state.validators.data.size by omega, read]

/-- A write at a validator index, with the condition read on the validator there. -/
theorem exitedKept_setValidator {state after : BeaconState preset fork} {index : ValidatorIndex}
    {old w : Validator} (found : getValidator state index = .ok old)
    (set : state.setValidator index w = .ok after)
    (entry : old.exitEpoch ≠ FAR_FUTURE_EPOCH →
      w.exitEpoch = old.exitEpoch ∧ w.activationEpoch ≤ old.activationEpoch) :
    ExitedKept state after := by
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  have read : state.validators.data[index.toNat] = old := by
    simpa [getValidator, Array.getElem?_eq_getElem inside] using found
  exact exitedKept_putValidator inside (read ▸ entry)

/-- A write at a position, with the condition read on the validator there. -/
theorem exitedKept_setValidatorAt {state after : BeaconState preset fork} {i : Nat}
    {old w : Validator} (found : getValidatorAt state i = .ok old)
    (set : state.setValidatorAt i w = .ok after)
    (entry : old.exitEpoch ≠ FAR_FUTURE_EPOCH →
      w.exitEpoch = old.exitEpoch ∧ w.activationEpoch ≤ old.activationEpoch) :
    ExitedKept state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have read : state.validators.data[i] = old := by
    simpa [getValidatorAt, Array.getElem?_eq_getElem inside] using found
  exact exitedKept_putValidator inside (read ▸ entry)

/-- Every epoch is at most the far future. -/
private theorem le_far (e : Epoch) : e ≤ FAR_FUTURE_EPOCH :=
  UInt64.le_iff_toNat_le.mpr (by have := e.toNat_lt; change _ ≤ 18446744073709551615; omega)

/-- An exit writes only a validator that has no exit epoch yet. -/
theorem exitedKept_initiateValidatorExit {state after : BeaconState preset fork}
    {index : ValidatorIndex} (computed : initiateValidatorExit config state index = .ok after) :
    ExitedKept state after := by
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨far, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · exact ExitedKept.of_validators rfl
  · have same := (exitQueue_validators_removed queue).1
    exact (ExitedKept.of_validators (by rw [same])).trans
      (exitedKept_setValidator ((getValidator_of_validators_eq same index).trans found) set
        fun assigned => absurd far assigned)

/-- A write in the registry of a later state keeps the exited validators of a first state.

The written validator must keep both epochs of a first validator there that has an exit epoch. -/
theorem ExitedKept.set {other : Fork} {start : BeaconState preset other}
    {state after : BeaconState preset fork} (kept : ExitedKept start state) {i : Nat}
    (inside : i < state.validators.data.size) {w : Validator}
    (written : after.validators.data = state.validators.data.set i w inside)
    (entry : ∀ v, start.validators.data[i]? = some v → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      w.exitEpoch = v.exitEpoch ∧ w.activationEpoch ≤ v.activationEpoch) :
    ExitedKept start after := by
  intro j v found assigned
  by_cases here : j = i
  · subst here
    obtain ⟨exit, activation⟩ := entry v found assigned
    exact ⟨w, by rw [written]; simp, exit, activation⟩
  · obtain ⟨u, read, exit, activation⟩ := kept j v found assigned
    exact ⟨u, by rw [written, Array.getElem?_set_ne inside (Ne.symm here)]; exact read, exit,
      activation⟩

/-- A write at a position where the first state has no validator with an exit epoch. -/
theorem ExitedKept.set_of_far {other : Fork} {start : BeaconState preset other}
    {state after : BeaconState preset fork} (kept : ExitedKept start state) {i : Nat}
    (inside : i < state.validators.data.size) {w : Validator}
    (written : after.validators.data = state.validators.data.set i w inside)
    (far : ∀ v, start.validators.data[i]? = some v → v.exitEpoch = FAR_FUTURE_EPOCH) :
    ExitedKept start after :=
  kept.set inside written fun v found assigned => absurd (far v found) assigned

/-! ## Registry updates -/

/-- A validator eligible for activation has no activation epoch yet. -/
private theorem activationEpoch_of_eligible {state : BeaconState preset fork}
    {validator : Validator}
    (eligible : isEligibleForActivation state validator = true) :
    validator.activationEpoch = FAR_FUTURE_EPOCH := by
  simp only [isEligibleForActivation, Bool.and_eq_true, beq_iff_eq] at eligible
  exact eligible.2

/-- From Electra, the registry update of one validator keeps the exited validators. -/
theorem exitedKept_updateRegistryEntryElectra {state after : BeaconState preset fork}
    {activationEpoch : Epoch} {index : Nat}
    (computed : updateRegistryEntryElectra config activationEpoch state index = .ok after) :
    ExitedKept state after := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, computed⟩ := computed
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, set⟩ := computed
    exact exitedKept_setValidatorAt found set fun _ => ⟨rfl, UInt64.le_refl _⟩
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, exited⟩ := computed
    exact exitedKept_initiateValidatorExit exited
  split at computed
  · rename_i eligible
    rw [liftAccessor_ok] at computed
    have far := activationEpoch_of_eligible (Bool.and_eq_true_iff.mp eligible).2
    exact exitedKept_setValidatorAt found computed fun _ => ⟨rfl, far ▸ le_far _⟩
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact ExitedKept.of_validators (by rw [computed])

/-- Before Electra, the first pass of the registry over one validator keeps the exited validators.
-/
theorem exitedKept_updateRegistryEntry {state after : BeaconState preset fork} {index : Nat}
    (computed : updateRegistryEntry config state index = .ok after) : ExitedKept state after := by
  simp only [updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, queued, queuedOk, marked, markedOk, computed⟩ := computed
  -- Joining the activation queue changes only the eligibility epoch.
  have same : queued.exitEpoch = validator.exitEpoch ∧
      queued.activationEpoch = validator.activationEpoch := by
    unfold queueForActivation at queuedOk
    split at queuedOk
    · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at queuedOk
      obtain ⟨_, _, rfl⟩ := queuedOk
      exact ⟨rfl, rfl⟩
    · simp only [pure, Except.pure, Except.ok.injEq] at queuedOk
      exact queuedOk ▸ ⟨rfl, rfl⟩
  have set := exitedKept_setValidatorAt found markedOk fun _ =>
    ⟨same.1, same.2 ▸ UInt64.le_refl _⟩
  split at computed
  · simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, exited⟩ := computed
    exact set.trans (exitedKept_initiateValidatorExit exited)
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ set

/-- Each index in the activation queue names a validator eligible for activation. -/
private theorem mem_activationQueue' {state : BeaconState preset fork} {index : ValidatorIndex}
    (member : index ∈ activationQueue state) :
    ∃ (position : Nat) (validator : Validator), position.toUInt64 = index ∧
      state.validators.data[position]? = some validator ∧
      isEligibleForActivation state validator = true := by
  simp only [activationQueue, List.mem_map, List.mem_mergeSort] at member
  obtain ⟨⟨eligibleEpoch, queuedIndex⟩, member, equal⟩ := member
  simp only [List.mem_filterMap] at member
  obtain ⟨⟨validator, position⟩, positionOk, selected⟩ := member
  split at selected
  · rename_i eligible
    simp only [Option.some.injEq, Prod.mk.injEq] at selected
    obtain ⟨_, rfl⟩ := selected
    refine ⟨position, validator, equal, ?_, eligible⟩
    simpa only [Array.getElem?_toList] using (List.mem_zipIdx_iff_getElem?.mp positionOk)
  · cases selected

/-- An activation of a queued validator keeps the exited validators of the state of the queue.

The registry of that state must be below `2^64`, so that an index names one position. -/
private theorem ExitedKept.activate {start state after : BeaconState preset fork}
    (kept : ExitedKept start state) (small : start.validators.data.size < 2 ^ 64)
    {index : ValidatorIndex} (member : index ∈ activationQueue start)
    (computed : activateValidator state index = .ok after) : ExitedKept start after := by
  obtain ⟨position, queued, equal, located, eligible⟩ := mem_activationQueue' member
  have inside := (Array.getElem?_eq_some_iff.mp located).1
  have exact : index.toNat = position := by
    rw [← equal, Uint64.toNat_toUInt64 (by omega)]
  simp only [EthLib.Consensus.activateValidator, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨entrant, found, _, _, set⟩ := computed
  obtain ⟨inPlace, rfl⟩ := setValidator_ok set
  have read : state.validators.data[index.toNat]? = some entrant := by
    unfold getValidator at found
    split at found
    · rename_i got
      cases found
      exact got
    · cases found
  refine kept.set inPlace rfl fun v atStart assigned => ?_
  rw [exact] at atStart
  obtain rfl := Option.some.inj (located.symm.trans atStart)
  obtain ⟨u, now, exit, -⟩ := kept index.toNat queued (exact ▸ located) assigned
  obtain rfl := Option.some.inj (read.symm.trans now)
  exact ⟨exit, (activationEpoch_of_eligible eligible) ▸ le_far _⟩

/-- A refill entry is a validator of the state at its position, with no exit epoch. -/
private theorem mem_refillEntries {state : BeaconState preset fork} {v : Validator} {i : Nat}
    (member : (v, i) ∈ PqDeposits.refillEntries config state) :
    state.validators.data[i]? = some v ∧ v.exitEpoch = FAR_FUTURE_EPOCH := by
  unfold PqDeposits.refillEntries at member
  dsimp only at member
  split at member
  · simp at member
  have ranked := List.mem_mergeSort.mp (List.mem_of_mem_take member)
  obtain ⟨located, passes⟩ := List.mem_filter.mp ranked
  refine ⟨by simpa using List.mem_zipIdx_iff_getElem?.mp located, ?_⟩
  have candidate := (Bool.and_eq_true_iff.mp passes).1
  unfold PqDeposits.refillCandidate at candidate
  split at candidate
  · simp only [Bool.and_eq_true, beq_iff_eq] at candidate
    exact candidate.1
  · unfold isRefillCandidate at candidate
    split at candidate
    · cases candidate
    · rename_i assigned
      simpa using assigned

/-- Moving a validator to the active set writes only that validator. -/
private theorem moveToActiveValidator_data {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {perEpoch amount : Gwei} {index : ValidatorIndex}
    {forkEpoch epoch : Epoch}
    (computed : PqDeposits.moveToActiveValidator perEpoch state electra index amount forkEpoch =
      .ok (after, epoch)) :
    ∃ (inside : index.toNat < state.validators.data.size) (w : Validator),
      after.validators.data = state.validators.data.set index.toNat w inside := by
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨_, -, ⟨_, _⟩, -, _, -, _, set, rfl, -⟩ := computed
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  exact ⟨inside, _, rfl⟩

/-- From PQ, refilling the open seats keeps the exited validators. -/
theorem exitedKept_refill {state after : BeaconState preset fork} {perEpoch : Gwei}
    {electra : .pectra ≤ fork}
    (computed : PqDeposits.refill config perEpoch state electra = .ok after) :
    ExitedKept state after := by
  unfold PqDeposits.refill at computed
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ ExitedKept.of_validators rfl
  refine Base.foldlM_ok_invariant_of_mem (ExitedKept state) ?_ (ExitedKept.of_validators rfl)
    computed
  rintro s ⟨v, i⟩ t member kept step
  obtain ⟨located, far⟩ := mem_refillEntries member
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨index, indexOk, ⟨moved, epoch⟩, movedOk, rfl⟩ := step
  have exact : index.toNat = i := by
    simp only [liftArith, Except.mapError] at indexOk
    split at indexOk
    · cases indexOk
    · rename_i converted
      cases indexOk
      exact (ofNatChecked_ok_iff.mp converted).2
  obtain ⟨inside, w, written⟩ := moveToActiveValidator_data movedOk
  exact kept.set_of_far inside written fun u found => by
    rw [exact] at found
    obtain rfl := Option.some.inj (located.symm.trans found)
    exact far

/-- The registry updates keep the exited validators, at every fork. -/
theorem exitedKept_processRegistryUpdates {state after : BeaconState preset fork}
    (computed : processRegistryUpdates config state = .ok after) : ExitedKept state after := by
  unfold processRegistryUpdates at computed
  split at computed
  · -- From PQ, one pass over the validators, then the refill of open seats.
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨updated, updatedOk, _, _, refilled⟩ := computed
    exact (Base.foldlM_ok_invariant (ExitedKept state)
      (fun _ _ _ kept step => kept.trans (exitedKept_updateRegistryEntryElectra step))
      (ExitedKept.of_validators rfl) updatedOk).trans (exitedKept_refill refilled)
  split at computed
  · -- From Electra, one pass over the validators.
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, updatedOk⟩ := computed
    exact Base.foldlM_ok_invariant (ExitedKept state)
      (fun _ _ _ kept step => kept.trans (exitedKept_updateRegistryEntryElectra step))
      (ExitedKept.of_validators rfl) updatedOk
  · -- Before Electra, one pass over the validators, then the activation of a queue prefix.
    rename_i notPq electra
    have before : fork < .glamsterdam := Nat.lt_trans (Nat.lt_of_not_le electra) (by decide)
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨updated, updatedOk, limit, -, activated⟩ := computed
    have small : updated.validators.data.size < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (updated.validators.bound before) (UInt64.toNat_lt _)
    have first := Base.foldlM_ok_invariant (ExitedKept state)
      (fun _ _ _ kept step => kept.trans (exitedKept_updateRegistryEntry step))
      (ExitedKept.of_validators rfl) updatedOk
    exact first.trans (Base.foldlM_ok_invariant_of_mem (ExitedKept updated)
      (fun _ index _ member kept step =>
        kept.activate small (List.mem_of_mem_take member) step)
      (ExitedKept.of_validators rfl) activated)

/-! ## Pending deposits -/

/-- A fold that keeps its value or replaces it by the entry chooses a value of its list or start.
-/
private theorem foldl_choice {α : Type} (f : Option α → α → Option α)
    (choice : ∀ best entry, f best entry = best ∨ f best entry = some entry) (P : α → Prop) :
    ∀ (l : List α) (init : Option α), (∀ e ∈ l, P e) → (∀ e, init = some e → P e) →
      ∀ e, l.foldl f init = some e → P e
  | [], _, _, start, e, got => start e got
  | x :: l, init, holds, start, e, got => by
    refine foldl_choice f choice P l (f init x) (fun y member => holds y (by simp [member]))
      ?_ e got
    intro y chosen
    rcases choice init x with same | picked
    · exact start y (same ▸ chosen)
    · rw [picked] at chosen
      obtain rfl := Option.some.inj chosen
      exact holds x (by simp)

/-- The validator that a replacement targets is the one at its position. -/
private theorem replacementTarget_mem {validators : Array Validator} {epoch : Epoch}
    {amount : Gwei} {old : Validator} {i : Nat}
    (got : PqDeposits.replacementTarget validators epoch amount = some (old, i)) :
    validators[i]? = some old := by
  simp only [PqDeposits.replacementTarget, Option.bind_eq_bind, Option.bind_eq_some_iff] at got
  obtain ⟨smallest, found, picked⟩ := got
  split at picked
  · obtain rfl := Option.some.inj picked
    refine foldl_choice _ ?_ (fun e : Validator × Nat => validators[e.2]? = some e.1)
      validators.toList.zipIdx none
      (fun e member => by simpa using List.mem_zipIdx_iff_getElem?.mp member)
      (fun _ none => by cases none) _ found
    intro best entry
    split
    · split
      · exact .inr rfl
      · split
        · exact .inr rfl
        · exact .inl rfl
    · exact .inl rfl
  · cases picked

/-- A refill candidate has no exit epoch. -/
private theorem refillCandidate_far {forkEpoch : Epoch} {state : BeaconState preset fork}
    {v : Validator} (candidate : PqDeposits.refillCandidate forkEpoch state v = true) :
    v.exitEpoch = FAR_FUTURE_EPOCH := by
  unfold PqDeposits.refillCandidate at candidate
  split at candidate
  · simp only [Bool.and_eq_true, beq_iff_eq] at candidate
    exact candidate.1
  · unfold isRefillCandidate at candidate
    split at candidate
    · cases candidate
    · rename_i assigned
      simpa using assigned

/-- Scheduling an entrant with no exit epoch keeps the exited validators of a first state. -/
private theorem ExitedKept.schedule {other : Fork} {start : BeaconState preset other}
    {state after : BeaconState preset fork} (kept : ExitedKept start state)
    {perEpoch amount : Gwei} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {path : PqDeposits.Admission} {forkEpoch epoch : Epoch}
    (far : ∀ v, start.validators.data[index.toNat]? = some v → v.exitEpoch = FAR_FUTURE_EPOCH)
    (computed : PqDeposits.schedule perEpoch state electra index amount path forkEpoch =
      .ok (after, epoch)) : ExitedKept start after := by
  simp only [PqDeposits.schedule, bind_ok_iff] at computed
  obtain ⟨⟨moved, _⟩, movedOk, computed⟩ := computed
  obtain ⟨inside, w, written⟩ := moveToActiveValidator_data movedOk
  have keptMoved := kept.set_of_far inside written far
  cases path with
  | fromReserve =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    exact computed.1 ▸ keptMoved
  | newValidator =>
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, -, _, -, _, set, rfl, -⟩ := computed
    obtain ⟨inMoved, rfl⟩ := setValidator_ok set
    exact keptMoved.set_of_far inMoved rfl far

/-- A replacement of the smallest validator keeps the exited validators of a first state.

The state must hold each validator of the first state at its position. -/
private theorem ExitedKept.replaceSmallest {other : Fork} {start : BeaconState preset other}
    {state after : BeaconState preset fork} (kept : ExitedKept start state)
    (prefixed : ∀ (j : Nat) (v : Validator), start.validators.data[j]? = some v →
      state.validators.data[j]? = some v)
    {perEpoch amount : Gwei} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {path : PqDeposits.Admission} {forkEpoch : Epoch} {won : Bool}
    (far : ∀ v, start.validators.data[index.toNat]? = some v → v.exitEpoch = FAR_FUTURE_EPOCH)
    (computed : PqDeposits.replaceSmallest perEpoch state electra index amount path forkEpoch =
      .ok (after, won)) : ExitedKept start after := by
  unfold PqDeposits.replaceSmallest at computed
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    exact computed.1 ▸ kept
  split at computed
  · rename_i old i target
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨⟨entered, _⟩, enteredOk, _, set, rfl, -⟩ := computed
    have keptEntered := kept.schedule far enteredOk
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
    -- The replaced validator keeps both epochs: only its eligibility epoch changes.
    refine keptEntered.set inside rfl fun v found _ => ?_
    obtain rfl := Option.some.inj ((prefixed i v found).symm.trans (replacementTarget_mem target))
    exact ⟨rfl, UInt64.le_refl _⟩
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    exact computed.1 ▸ kept

/-- From PQ, a top-up keeps the exited validators. -/
private theorem exitedKept_applyTopUp {state after : BeaconState preset fork}
    {forkEpoch : Epoch} {churn : BeaconState preset fork → Except AccessorError Gwei}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {amount : Gwei}
    (computed : PqDeposits.applyTopUp forkEpoch churn state electra index amount = .ok after) :
    ExitedKept state after := by
  simp only [PqDeposits.applyTopUp, bind_ok_iff] at computed
  obtain ⟨credited, creditedOk, v, found, computed⟩ := computed
  have same := increaseBalance_validators creditedOk
  have keptCredited : ExitedKept state credited := ExitedKept.of_validators (by rw [same])
  split at computed
  · rename_i candidate
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, -, _, -, ⟨replaced, _⟩, replacedOk, rfl⟩ := computed
    refine keptCredited.replaceSmallest (fun j u found => by rw [same]; exact found) ?_
      replacedOk
    intro u located
    have read : credited.validators.data[index.toNat]? = some v := by
      unfold getValidator at found
      split at found
      · rename_i got
        cases found
        exact got
      · cases found
    rw [same] at read
    obtain rfl := Option.some.inj (located.symm.trans read)
    exact refillCandidate_far (by simpa using candidate)
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ keptCredited

/-- From PQ, applying one pending deposit keeps the exited validators. -/
theorem exitedKept_applyPendingDepositPq {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {deposit : PendingDeposit}
    (computed : applyPendingDepositPq config checks state pq deposit = .ok after) :
    ExitedKept state after := by
  unfold applyPendingDepositPq at computed
  split at computed
  · -- A known key: a top-up, which may return a replaced signer.
    simp only [liftAccessor_ok, bind_ok_iff] at computed
    obtain ⟨_, -, topped⟩ := computed
    exact exitedKept_applyTopUp topped
  simp only [bind_ok_iff] at computed
  obtain ⟨creates, -, computed⟩ := computed
  split at computed
  · -- A new key: the validator is appended, then it enters or is set to exit.
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨index, indexOk, added, addedOk, v, -, computed⟩ := computed
    have exact : index.toNat = state.validators.data.size := by
      simp only [getIndexForNewValidator, liftArith, Except.mapError] at indexOk
      split at indexOk
      · cases indexOk
      · rename_i converted
        cases indexOk
        exact (ofNatChecked_ok_iff.mp converted).2
    have pushed := addValidatorToRegistry_validators_eq_push addedOk
    have keptAdded : ExitedKept state added := (ExitedKept.of_validators rfl).push pushed
    have prefixed : ∀ (j : Nat) (u : Validator), state.validators.data[j]? = some u →
        added.validators.data[j]? = some u := by
      intro j u found
      have := (Array.getElem?_eq_some_iff.mp found).1
      rw [pushed, Array.getElem?_push]
      simp [show j ≠ state.validators.data.size by omega, found]
    -- The first state has no validator at the new position.
    have far : ∀ u, state.validators.data[index.toNat]? = some u →
        u.exitEpoch = FAR_FUTURE_EPOCH := by
      intro u found
      rw [exact, Array.getElem?_eq_none (Nat.le_refl _)] at found
      cases found
    have reject : ∀ (w : Validator) (t : BeaconState preset fork),
        added.setValidator index w = .ok t → ExitedKept state t := by
      intro w t set
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      exact keptAdded.set_of_far inside rfl far
    split at computed
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨_, -, ⟨scheduled, won⟩, scheduledOk, computed⟩ := computed
      split at computed
      · simp only [pure, Except.pure, Except.ok.injEq] at computed
        subst computed
        exact (keptAdded.replaceSmallest prefixed far scheduledOk).of_data rfl
      · simp only [bind_ok_iff, liftAccessor_ok] at computed
        obtain ⟨_, -, set⟩ := computed
        exact reject _ _ set
    · simp only [bind_ok_iff, liftAccessor_ok] at computed
      obtain ⟨_, -, set⟩ := computed
      exact reject _ _ set
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ ExitedKept.of_validators rfl

/-- Before PQ, applying one pending deposit keeps the exited validators. -/
theorem exitedKept_applyPendingDeposit {state after : BeaconState preset fork}
    {deposit : PendingDeposit}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    ExitedKept state after := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨-, added⟩
  · exact ExitedKept.of_validators rfl
  · exact ExitedKept.of_validators (by rw [increaseBalance_validators raised])
  · exact (ExitedKept.of_validators rfl).push (addValidatorToRegistry_validators_eq_push added)

/-- From Electra, the pending deposits keep the exited validators, at every fork. -/
theorem exitedKept_processPendingDepositsAtFork {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork}
    (computed : processPendingDepositsAtFork config checks state electra = .ok after) :
    ExitedKept state after := by
  unfold processPendingDepositsAtFork at computed
  split at computed
  · exact processPendingDeposits_of ExitedKept (fun _ => ExitedKept.of_validators rfl)
      (fun one two => one.trans two) (fun ok => exitedKept_applyPendingDepositPq ok)
      (fun _ _ _ => ExitedKept.of_validators rfl) computed
  · exact processPendingDeposits_of ExitedKept (fun _ => ExitedKept.of_validators rfl)
      (fun one two => one.trans two) (fun ok => exitedKept_applyPendingDeposit ok)
      (fun _ _ _ => ExitedKept.of_validators rfl) computed

/-! ## The epoch -/

/-- The update of the effective balances keeps the exited validators. -/
theorem exitedKept_processEffectiveBalanceUpdates {state after : BeaconState preset fork}
    (computed : processEffectiveBalanceUpdates state = .ok after) : ExitedKept state after := by
  refine processEffectiveBalanceUpdates_induction (ExitedKept state)
    (fun _ _ _ kept step => kept.trans ?_) (ExitedKept.of_validators rfl) computed
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨_, found, _, _, _, _, set⟩ := step
  exact exitedKept_setValidatorAt found set fun _ => ⟨rfl, UInt64.le_refl _⟩

/-- Each epoch stage keeps the exited validators. -/
theorem EpochStage.Edge.exitedKept {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t) : ExitedKept s t := by
  cases stage <;> simp only [EpochStage.Edge] at edge
  case registry => exact exitedKept_processRegistryUpdates edge
  case effectiveBalances => exact exitedKept_processEffectiveBalanceUpdates edge
  case pendingDeposits =>
    split at edge
    · exact exitedKept_processPendingDepositsAtFork edge
    · exact edge ▸ ExitedKept.of_validators rfl
  -- Every other stage keeps the registry.
  all_goals apply ExitedKept.of_validators
  case justification =>
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
    · rfl
    · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
      rw [← rest]
  case inactivity =>
    split at edge
    · rw [processInactivityUpdates_frame edge]
    · rw [edge]
  case rewards => rw [processRewardsAndPenalties_frame edge]
  case reserveRewards =>
    split at edge
    · exact processReserveRewards_rel (fun a b => b.validators.data = a.validators.data)
        (fun _ => rfl) (fun one two => two.trans one)
        (fun raised => by rw [increaseBalance_validators raised]) edge
    · rw [edge]
  case slashings => rw [processSlashings_frame edge]
  case eth1Reset =>
    split at edge
    · rw [processEth1DataReset_frame edge]
    · rw [edge]
  case pendingConsolidations =>
    split at edge
    · rw [(processPendingConsolidations_kept edge).1]
    · rw [edge]
  case payments =>
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
    · rw [edge]
  case slashingsReset =>
    obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    rfl
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    rfl
  case history =>
    split at edge
    · unfold processHistoricalSummariesUpdate at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals rfl
    · unfold processHistoricalRootsUpdate at edge
      simp only [bind_ok_iff, liftAccessor_ok] at edge
      obtain ⟨_, _, edge⟩ := edge
      split at edge
      · simp only [bind_ok_iff, liftSsz_ok, pure, Except.pure, Except.ok.injEq] at edge
        obtain ⟨_, _, _, _, rfl⟩ := edge
        rfl
      · cases edge; rfl
  case participation =>
    split at edge
    · subst edge
      rfl
    · rename_i early
      obtain ⟨u, computed, _, _, restored⟩ :=
        processParticipationRecordUpdates_eq (state := s) (Nat.lt_of_not_le early)
      obtain rfl := Except.ok.inj (computed.symm.trans edge)
      exact congrArg (·.validators.data) restored
  case syncCommittees =>
    split at edge
    · unfold processSyncCommitteeUpdates at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals rfl
    · rw [edge]
  case proposerLookahead =>
    split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      rfl
    · rw [edge]
  case ptcWindow =>
    split at edge
    · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      rfl
    · rw [edge]
  case preregistrationExpiry =>
    split at edge
    · subst edge
      rfl
    · rw [edge]

/-- A successful epoch keeps the exited validators, at every fork. -/
theorem exitedKept_processEpoch {state after : BeaconState preset fork}
    (computed : processEpoch config checks state = .ok after) : ExitedKept state after := by
  apply (processEpoch_trace computed).transport ExitedKept (fun _ => ExitedKept.of_validators rfl)
    (fun one two => one.trans two)
  intro k _ a b ok
  exact EpochStage.Edge.exitedKept (EpochStage.action_cases.mp ok)

/-- A slot keeps the exited validators from the state with the slot cached to its result.

The slot increment after the epoch keeps the registry. -/
theorem exitedKept_advanceSlotRun {state : BeaconState preset fork}
    (run : AdvanceSlotRun config checks state) : ExitedKept run.cached run.result := by
  have epoched : ExitedKept run.cached run.epoched := by
    have computed := run.epochedOk
    unfold epochIfLast at computed
    split at computed
    · exact exitedKept_processEpoch computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      exact computed ▸ ExitedKept.of_validators rfl
  exact epoched.of_data rfl

/-- At the epoch boundary of a slot, the count of departures grows by those that leave.

The first epoch of the count must be at most the epoch that ends, at every fork. -/
theorem departedSince_add_departingAt_le_advanceSlotRun {state : BeaconState preset fork}
    (run : AdvanceSlotRun config checks state)
    (next : (getCurrentEpoch run.result).toNat = (getCurrentEpoch run.cached).toNat + 1)
    {first : Nat} (started : first ≤ (getCurrentEpoch run.cached).toNat) :
    departedSince run.cached first + departingAt run.cached (getCurrentEpoch run.cached).toNat ≤
      departedSince run.result first :=
  departedSince_add_departingAt_le_of_exitedKept (exitedKept_advanceSlotRun run) next started

end EthLib.Consensus.PqDepartedCounts
