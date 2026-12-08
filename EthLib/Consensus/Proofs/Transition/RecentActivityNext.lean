module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.PendingDepositActivity
import EthLib.Consensus.Proofs.Transition.PqDeposits
import EthLib.Consensus.Proofs.Time
import Batteries.Data.UInt

/-!
# Proofs: an epoch boundary can change the active indices of the next epoch

From PQ, an activated validator with no eligibility epoch leaves the next active indices.

The state before the step is arbitrary: no reachable state with such a validator is shown.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork} {epoch : Epoch} {i : Nat}

/-- In the epoch, the validator at the position is activated and has no eligibility epoch. -/
private def Unqueued (epoch : Epoch) (i : Nat) (s : BeaconState preset fork) : Prop :=
  getCurrentEpoch s = epoch ∧ ∃ v, s.validators.data[i]? = some v ∧ v.activationEpoch ≤ epoch ∧
    v.activationEligibilityEpoch = FAR_FUTURE_EPOCH ∧
    preset.MIN_ACTIVATION_BALANCE ≤ v.effectiveBalance

/-- In the epoch, the validator at the position is activated and eligible at the next epoch. -/
private def Marked (epoch : Epoch) (i : Nat) (s : BeaconState preset fork) : Prop :=
  getCurrentEpoch s = epoch ∧ ∃ v, s.validators.data[i]? = some v ∧ v.activationEpoch ≤ epoch ∧
    v.activationEligibilityEpoch.toNat = epoch.toNat + 1

private theorem epoch_eq_of_slot {s t : BeaconState preset fork} (slot : t.slot = s.slot) :
    getCurrentEpoch t = getCurrentEpoch s := by
  simp only [getCurrentEpoch, slot]

private theorem Unqueued.of_at {s t : BeaconState preset fork} (slot : t.slot = s.slot)
    (same : t.validators.data[i]? = s.validators.data[i]?) (held : Unqueued epoch i s) :
    Unqueued epoch i t := by
  obtain ⟨current, rest⟩ := held
  exact ⟨(epoch_eq_of_slot slot).trans current, by rw [same]; exact rest⟩

private theorem Marked.of_at {s t : BeaconState preset fork} (slot : t.slot = s.slot)
    (same : t.validators.data[i]? = s.validators.data[i]?) (held : Marked epoch i s) :
    Marked epoch i t := by
  obtain ⟨current, rest⟩ := held
  exact ⟨(epoch_eq_of_slot slot).trans current, by rw [same]; exact rest⟩

/-- An unqueued validator passes the test of the activation queue. -/
private theorem Unqueued.eligible (pq : .pq ≤ fork) {s : BeaconState preset fork} {v : Validator}
    (held : Unqueued epoch i s) (read : s.validators.data[i]? = some v) :
    isEligibleForActivationQueue preset fork v = true := by
  obtain ⟨_, w, found, _, far, funded⟩ := held
  cases Option.some.inj (read.symm.trans found)
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  simp [isEligibleForActivationQueue, far, electra, funded]

/-- A marked validator counts as replaced, so neither refill nor a replacement selects it. -/
private theorem Marked.ne {s : BeaconState preset fork} {j : Nat} {u : Validator}
    {forkEpoch target : Epoch} (held : Marked epoch i s) (read : s.validators.data[j]? = some u)
    (taken : PqDeposits.refillCandidate forkEpoch s u = true ∨
      PqDeposits.replaceable target u = true) : j ≠ i := by
  rintro rfl
  obtain ⟨current, v, found, activated, marked⟩ := held
  cases Option.some.inj (read.symm.trans found)
  have low := UInt64.le_iff_toNat_le.mp activated
  have replaced : PqDeposits.replaced u = true := by
    simp only [PqDeposits.replaced, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
    omega
  have late : ¬ u.activationEligibilityEpoch < getCurrentEpoch s := by
    rw [current, UInt64.lt_iff_toNat_lt]
    omega
  simp [PqDeposits.refillCandidate, PqDeposits.replaceable, replaced, late] at taken

/-- A booking writes only the position of the entrant. -/
private theorem moveToActiveValidator_frame {perEpoch amount : Gwei} {forkEpoch booked : Epoch}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (moved : PqDeposits.moveToActiveValidator perEpoch s electra index amount forkEpoch =
      .ok (t, booked)) :
    t.slot = s.slot ∧ ∀ p, p ≠ index.toNat → t.validators.data[p]? = s.validators.data[p]? := by
  refine ⟨?_, fun p other => (PqDeposits.moveToActiveValidator_other other moved).1⟩
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, liftArith, mapError_ok_iff, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at moved
  obtain ⟨_, _, ⟨_, _⟩, _, _, _, _, set, rfl, _⟩ := moved
  obtain ⟨_, rfl⟩ := setValidator_ok set
  rfl

/-- Scheduling an entrant writes only the position of the entrant. -/
private theorem schedule_frame {perEpoch amount : Gwei} {forkEpoch booked : Epoch}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {path : PqDeposits.Admission}
    (scheduled : PqDeposits.schedule perEpoch s electra index amount path forkEpoch =
      .ok (t, booked)) :
    t.slot = s.slot ∧ ∀ p, p ≠ index.toNat → t.validators.data[p]? = s.validators.data[p]? := by
  unfold PqDeposits.schedule at scheduled
  obtain ⟨⟨mid, _⟩, moved, rest⟩ := bind_ok_iff.mp scheduled
  obtain ⟨midSlot, midOther⟩ := moveToActiveValidator_frame moved
  cases path with
  | fromReserve =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨rfl, rfl⟩ := rest
    exact ⟨midSlot, midOther⟩
  | newValidator =>
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨_, _, _, _, _, set, rfl, rfl⟩ := rest
    obtain ⟨_, rfl⟩ := setValidator_ok set
    exact ⟨midSlot, fun p other => by
      simp [BeaconState.putValidator, Ne.symm other, midOther p other]⟩

/-- A replacement keeps the mark when the entrant is at another position. -/
private theorem replaceSmallest_marked {perEpoch amount : Gwei} {forkEpoch : Epoch}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {path : PqDeposits.Admission} {won : Bool} (entrant : index.toNat ≠ i)
    (replaced : PqDeposits.replaceSmallest perEpoch s electra index amount path forkEpoch =
      .ok (t, won))
    (held : Marked epoch i s) : Marked epoch i t := by
  cases won
  · -- Without a win the state stays.
    unfold PqDeposits.replaceSmallest at replaced
    split at replaced
    · cases replaced; exact held
    split at replaced
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at replaced
      obtain ⟨_, _, _, _, _, ⟨⟩⟩ := replaced
    · cases replaced; exact held
  obtain ⟨_, j, mid, _, _, chosen, _, scheduled, _, _, set⟩ :=
    PqDeposits.replaceSmallest_handover replaced
  obtain ⟨found, eligible, _⟩ := PqDeposits.replacementTarget_best chosen
  -- The outgoing validator is replaceable, so it is not the marked one.
  have outgoing := held.ne (forkEpoch := 0) found (.inr eligible)
  obtain ⟨slot, other⟩ := schedule_frame scheduled
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  exact Marked.of_at slot (by
    simp [BeaconState.putValidator, outgoing, other i (Ne.symm entrant)]) held

/-- From PQ, a pending deposit keeps the mark. -/
private theorem deposit_marked {s t : BeaconState preset fork} {pq : .pq ≤ fork}
    {d : PendingDeposit} (run : applyPendingDepositPq config checks s pq d = .ok t)
    (held : Marked epoch i s) : Marked epoch i t := by
  unfold applyPendingDepositPq at run
  dsimp only at run
  split at run
  · -- A known key: a top-up, then possibly a return from the reserve.
    simp only [bind_ok_iff, liftAccessor_ok] at run
    obtain ⟨index, _, top⟩ := run
    unfold PqDeposits.applyTopUp at top
    obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp top
    have first : Marked epoch i credited :=
      Marked.of_at (by obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp credit; rfl)
        (by rw [increaseBalance_validators credit]) held
    obtain ⟨v, found, rest⟩ := bind_ok_iff.mp rest
    dsimp only at rest
    split at rest
    · rename_i candidate
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨_, _, _, _, ⟨_, _⟩, replaced, rfl⟩ := rest
      have read : credited.validators.data[index.toNat]? = some v :=
        getValidator_eq_ok_iff.mp found
      have entrant := first.ne (target := 0) read (.inl (by simpa using candidate))
      exact replaceSmallest_marked entrant replaced first
    · cases rest
      exact first
  · -- A new key.
    obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp run
    cases creates
    · cases rest; exact held
    simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
    obtain ⟨index, indexOk, added, add, v, found, branch⟩ := rest
    have size := (getIndexForNewValidator_ok_iff.mp indexOk).2
    have pushed := addValidatorToRegistry_validators_eq_push add
    have inside : i < s.validators.data.size := by
      obtain ⟨_, _, read, _⟩ := held
      exact (Array.getElem?_eq_some_iff.mp read).1
    have entrant : index.toNat ≠ i := by omega
    -- The new validator joins at the end, after the marked one.
    have first : Marked epoch i added :=
      Marked.of_at (addValidatorToRegistry_slot add)
        (by rw [pushed, Array.getElem?_push]; simp [Nat.ne_of_lt inside]) held
    -- An immediate exit writes only the new validator.
    have exitMarked {u : BeaconState preset fork} {w : Validator}
        (set : added.setValidator index w = .ok u) : Marked epoch i u := by
      obtain ⟨_, rfl⟩ := setValidator_ok set
      exact Marked.of_at (s := added) rfl (by simp [BeaconState.putValidator, entrant]) first
    split at branch
    · simp only [bind_ok_iff, liftAccessor_ok] at branch
      obtain ⟨_, _, ⟨_, won⟩, replaced, finish⟩ := branch
      have second := replaceSmallest_marked entrant replaced first
      cases won
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff, liftAccessor_ok] at finish
        obtain ⟨_, _, set⟩ := finish
        exact exitMarked set
      · simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at finish
        subst finish
        -- Registering the PQ data writes only the registrations.
        exact Marked.of_at rfl rfl second
    · simp only [bind_ok_iff, liftAccessor_ok] at branch
      obtain ⟨_, _, set⟩ := branch
      exact exitMarked set

/-- An exit writes only its own position, and keeps the activation and eligibility epochs. -/
private theorem exit_frame {s t : BeaconState preset fork} {index : ValidatorIndex}
    (step : initiateValidatorExit config s index = .ok t) :
    t.slot = s.slot ∧
      (∀ p, p ≠ index.toNat → t.validators.data[p]? = s.validators.data[p]?) ∧
      ∀ v, s.validators.data[index.toNat]? = some v → ∃ w,
        t.validators.data[index.toNat]? = some w ∧ w.activationEpoch = v.activationEpoch ∧
          w.activationEligibilityEpoch = v.activationEligibilityEpoch := by
  obtain ⟨v, found, ⟨_, rfl⟩ | ⟨_, queued, exitEpoch, withdrawable, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok step
  · exact ⟨rfl, fun _ _ => rfl, fun u read => ⟨u, read, rfl, rfl⟩⟩
  obtain ⟨_, _, rfl⟩ := exitQueue_eq queue
  obtain ⟨_, rfl⟩ := setValidator_ok set
  have read : s.validators.data[index.toNat]? = some v := getValidator_eq_ok_iff.mp found
  refine ⟨rfl, fun p other => by simp [BeaconState.putValidator, Ne.symm other],
    fun u there => ?_⟩
  cases Option.some.inj (there.symm.trans read)
  exact ⟨{ v with exitEpoch, withdrawableEpoch := withdrawable },
    by simp [BeaconState.putValidator], rfl, rfl⟩

/-- One registry update writes only its own position.

There it marks an unqueued validator, and it keeps a mark. -/
private theorem registry_entry (pq : .pq ≤ fork) {s t : BeaconState preset fork} {j : Nat}
    (step : updateRegistryEntryElectra config 0 s j = .ok t) :
    (j ≠ i → t.slot = s.slot ∧ t.validators.data[i]? = s.validators.data[i]?) ∧
      (j = i → Unqueued epoch i s ∨ Marked epoch i s → Marked epoch i t) := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨v, found, step⟩ := step
  have read := getValidatorAt_eq_ok_iff.mp found
  split at step
  · -- The validator joins the activation queue at the next epoch.
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at step
    obtain ⟨next, added, set⟩ := step
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    refine ⟨fun other => ⟨rfl, by simp [BeaconState.putValidator, other]⟩, ?_⟩
    rintro rfl held
    have value := (addChecked_ok_iff.mp added).2
    obtain ⟨current, activated⟩ : getCurrentEpoch s = epoch ∧ v.activationEpoch ≤ epoch := by
      rcases held with ⟨current, w, there, activated, _⟩ | ⟨current, w, there, activated, _⟩ <;>
      · cases Option.some.inj (read.symm.trans there)
        exact ⟨current, activated⟩
    refine ⟨current, { v with activationEligibilityEpoch := next },
      by simp [BeaconState.putValidator], activated, ?_⟩
    change next.toNat = _
    rw [value, current]
    rfl
  rename_i notQueued
  -- The validator is not unqueued, so it is marked.
  have marked (held : Unqueued epoch i s ∨ Marked epoch i s) (same : j = i) : Marked epoch i s := by
    subst same
    exact held.resolve_left fun unqueued => notQueued (unqueued.eligible pq read)
  split at step
  · -- An ejection writes only the exit of the validator.
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at step
    obtain ⟨index, converted, exited⟩ := step
    have position := (ofNatChecked_ok_iff.mp converted).2
    obtain ⟨slot, other, kept⟩ := exit_frame exited
    refine ⟨fun differ => ⟨slot, other i (by omega)⟩, fun same held => ?_⟩
    obtain ⟨current, w, there, activated, mark⟩ := marked held same
    subst same
    rw [← position] at there
    obtain ⟨u, now, keptActivation, keptMark⟩ := kept w there
    rw [position] at now
    exact ⟨(epoch_eq_of_slot slot).trans current, u, now, keptActivation ▸ activated,
      keptMark ▸ mark⟩
  split at step
  · rename_i eligible
    exact False.elim ((Nat.not_lt_of_ge pq)
      (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp eligible).1))
  · cases step
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun same held => marked held same⟩

/-- Refill keeps the mark: refill moves only candidates, and the marked validator is not one. -/
private theorem refill_marked {churn : Gwei} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} (filled : PqDeposits.refill config churn s electra = .ok t)
    (held : Marked epoch i s) : Marked epoch i t := by
  unfold PqDeposits.refill at filled
  split at filled
  · cases filled; exact held
  apply foldlM_ok_invariant_of_visits (Marked epoch i) _ held filled
  intro b entry next visit kept step
  obtain ⟨v, j⟩ := entry
  obtain ⟨read, eligible⟩ := PqDeposits.refill_candidate_at_visit config visit
  simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨index, converted, ⟨_, _⟩, moved, rfl⟩ := step
  have position := (ofNatChecked_ok_iff.mp converted).2
  have other : i ≠ index.toNat := by
    rw [position]
    exact Ne.symm (kept.ne (target := 0) read (.inl eligible))
  obtain ⟨slot, frame⟩ := moveToActiveValidator_frame moved
  exact Marked.of_at slot (frame i other) kept

/-- From PQ, the registry updates mark an unqueued validator. -/
private theorem registry_marked (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (step : processRegistryUpdates config s = .ok t) (held : Unqueued epoch i s) :
    Marked epoch i t := by
  obtain ⟨updated, _, pass, _, refill⟩ := processRegistryUpdates_ok_of_pq pq step
  refine refill_marked refill ?_
  have ⟨_, _, read, _⟩ := held
  have inside : i ∈ List.range s.validators.data.size :=
    List.mem_range.mpr (Array.getElem?_eq_some_iff.mp read).1
  obtain ⟨pre, post, cut⟩ := List.append_of_mem inside
  rw [cut, List.foldlM_append, bind_ok_iff] at pass
  obtain ⟨before, first, rest⟩ := pass
  rw [List.foldlM_cons, bind_ok_iff] at rest
  obtain ⟨mid, visit, rest⟩ := rest
  -- Before its own update, the validator stays unqueued or marked.
  have early : Unqueued epoch i before ∨ Marked epoch i before := by
    refine foldlM_ok_invariant (fun b => Unqueued epoch i b ∨ Marked epoch i b) ?_ (.inl held)
      first
    intro b j b' kept entry
    by_cases same : j = i
    · exact .inr ((registry_entry pq entry).2 same kept)
    · obtain ⟨slot, data⟩ := (registry_entry (epoch := epoch) pq entry).1 same
      exact kept.imp (Unqueued.of_at slot data) (Marked.of_at slot data)
  refine foldlM_ok_invariant (Marked epoch i) ?_ ((registry_entry pq visit).2 rfl early) rest
  intro b j b' kept entry
  by_cases same : j = i
  · exact (registry_entry pq entry).2 same (.inr kept)
  · obtain ⟨slot, data⟩ := (registry_entry (epoch := epoch) pq entry).1 same
    exact Marked.of_at slot data kept

/-- The slot and the registry stay. -/
private def Same (s t : BeaconState preset fork) : Prop :=
  t.slot = s.slot ∧ t.validators.data = s.validators.data

private theorem Same.trans {s m t : BeaconState preset fork} (one : Same s m) (two : Same m t) :
    Same s t :=
  ⟨two.1.trans one.1, two.2.trans one.2⟩

/-- The stages before the registry updates keep the slot and the registry. -/
private theorem stagesBefore_registry (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks) (EpochStage.stagesBefore .registry) s t) :
    Same s t := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  apply trace.transport Same (fun _ => ⟨rfl, rfl⟩) Same.trans
  intro k member a b action
  have edge := EpochStage.action_cases.mp action
  cases k <;> try exact absurd member (by decide)
  all_goals simp only [EpochStage.Edge, pq, altair, ↓reduceDIte] at edge
  case justification =>
    exact ⟨processJustificationAndFinalization_slot edge,
      congrArg (·.data) (processJustificationAndFinalization_keeps edge).2.2.2.2.2.1⟩
  case inactivity => rw [processInactivityUpdates_frame edge]; exact ⟨rfl, rfl⟩
  case rewards => rw [processRewardsAndPenalties_frame edge]; exact ⟨rfl, rfl⟩
  case reserveRewards =>
    apply processReserveRewards_rel Same (fun _ => ⟨rfl, rfl⟩) Same.trans _ edge
    intro _ _ _ _ inc
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
    exact ⟨rfl, rfl⟩

private theorem Marked.of_data {s t : BeaconState preset fork} (slot : t.slot = s.slot)
    (same : t.validators.data = s.validators.data) (held : Marked epoch i s) : Marked epoch i t :=
  Marked.of_at slot (by rw [same]) held

/-- The stages after the registry updates keep the mark. -/
private theorem stagesAfter_registry (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks) (EpochStage.stagesAfter .registry) s t)
    (held : Marked epoch i s) : Marked epoch i t := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) pq
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) pq
  have early : ¬ fork < .pq := Nat.not_lt_of_ge pq
  have late : ¬ fork < .hegota := Nat.not_lt_of_ge (Nat.le_trans (by decide) pq)
  refine trace.transport (fun a b => Marked epoch i a → Marked epoch i b) (fun _ h => h)
    (fun one two h => two (one h)) ?_ held
  intro k member a b action
  have edge := EpochStage.action_cases.mp action
  cases k <;> try exact absurd member (by decide)
  all_goals simp only [EpochStage.Edge, pq, electra, altair, capella, gloas, fulu, early,
    late, and_false, ↓reduceDIte] at edge
  case slashings => rw [processSlashings_frame edge]; exact Marked.of_data rfl rfl
  case pendingDeposits =>
    simp only [processPendingDepositsAtFork, pq, ↓reduceDIte] at edge
    exact processPendingDeposits_of (fun a b => Marked epoch i a → Marked epoch i b)
      (fun _ h => h) (fun one two h => two (one h)) (fun run => deposit_marked run)
      (fun _ _ _ => Marked.of_data rfl rfl) edge
  case pendingConsolidations =>
    exact Marked.of_data (frame_processPendingConsolidations edge).slot
      (congrArg (·.data) (processPendingConsolidations_kept edge).1)
  case payments => rw [processBuilderPendingPayments_eq edge]; exact Marked.of_data rfl rfl
  case effectiveBalances =>
    intro start
    apply processEffectiveBalanceUpdates_induction (Marked epoch i) _ start edge
    intro current j next prior update
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at update
    obtain ⟨v, found, _, _, effectiveBalance, _, set⟩ := update
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    obtain ⟨current, w, read, activated, mark⟩ := prior
    refine ⟨current, ?_⟩
    by_cases same : j = i
    · subst same
      cases Option.some.inj ((getValidatorAt_eq_ok_iff.mp found).symm.trans read)
      exact ⟨{ v with effectiveBalance }, by simp [BeaconState.putValidator], activated, mark⟩
    · exact ⟨w, by simp [BeaconState.putValidator, same, read], activated, mark⟩
  case slashingsReset =>
    obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    exact Marked.of_data rfl rfl
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    exact Marked.of_data rfl rfl
  case history =>
    unfold processHistoricalSummariesUpdate at edge
    simp only [bind, Except.bind, pure, Except.pure] at edge
    repeat' (split at edge <;> try cases edge)
    all_goals exact Marked.of_data rfl rfl
  case proposerLookahead | ptcWindow =>
    first | unfold processProposerLookahead at edge | unfold processPtcWindow at edge
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
    obtain ⟨_, _, _, _, rfl⟩ := edge; exact Marked.of_data rfl rfl
  all_goals subst b; exact Marked.of_data rfl rfl

/-- From PQ, the epoch transition marks an unqueued validator. -/
private theorem epoch_marked (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (step : processEpoch config checks s = .ok t) (held : Unqueued epoch i s) :
    Marked epoch i t := by
  have trace := processEpoch_trace step
  rw [EpochStage.epochStages_eq_cut .registry] at trace
  obtain ⟨a, b, head, registry, tail⟩ := EpochTrace.cut.mp trace
  obtain ⟨slot, same⟩ := stagesBefore_registry pq head
  have edge := EpochStage.action_cases.mp registry
  simp only [EpochStage.Edge] at edge
  exact stagesAfter_registry pq tail
    (registry_marked pq edge (Unqueued.of_at slot (by rw [same]) held))

/-- From PQ, an activated validator with no eligibility epoch leaves the next active indices.

The state before the step is arbitrary. -/
theorem isActiveAtFork_next_of_unqueued (pq : .pq ≤ fork)
    (computed : advanceSlot config checks state = .ok after)
    (boundary : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    {v : Validator} (read : state.validators.data[i]? = some v)
    (activated : v.activationEpoch ≤ getCurrentEpoch state)
    (unqueued : v.activationEligibilityEpoch = FAR_FUTURE_EPOCH)
    (funded : preset.MIN_ACTIVATION_BALANCE ≤ v.effectiveBalance)
    {next : Epoch} (succ : next.toNat = (getCurrentEpoch state).toNat + 1)
    (exits : next < v.exitEpoch) :
    getCurrentEpoch after = next ∧ isActiveAtFork state next i = true ∧
      isActiveAtFork after next i = false := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨w, cached⟩ := processSlot_ok run.cachedOk
  have nextValue := run.next_toNat
  obtain ⟨crossing, crossed⟩ := (epochIfLast_cases run.epochedOk).resolve_right fun ⟨inside, _⟩ =>
    inside (UInt64.toNat_inj.mp (by rw [UInt64.toNat_mod, nextValue, boundary]; rfl))
  have low := UInt64.le_iff_toNat_le.mp activated
  have bound := UInt64.lt_iff_toNat_lt.mp exits
  refine ⟨?_, ?_, ?_⟩
  · apply UInt64.toNat_inj.mp
    rw [getCurrentEpoch_toNat, succ, getCurrentEpoch_toNat]
    exact nextSlot_epoch_of_boundary nextValue crossing
  · -- Before the step the validator is active at the next epoch.
    have notFar : ¬ FAR_FUTURE_EPOCH ≤ next := by
      rw [UInt64.le_iff_toNat_le]
      have := v.exitEpoch.toNat_lt
      change ¬ 2 ^ 64 - 1 ≤ _
      omega
    have started : v.activationEpoch ≤ next := by rw [UInt64.le_iff_toNat_le]; omega
    simp [isActiveAtFork, read, isActiveValidatorAtFork, pq, isActiveValidator, unqueued, notFar,
      started, exits]
  · -- The registry updates test the eligibility epoch and the effective balance, as EIP-7251
    -- specifies from Electra, and not the activation epoch.
    --
    -- So they set the eligibility epoch to the next epoch, which reads as a replacement there.
    have start : Unqueued (getCurrentEpoch state) i run.cached := by
      rw [cached]
      exact ⟨rfl, v, read, activated, unqueued, funded⟩
    obtain ⟨_, u, found, started, mark⟩ := epoch_marked pq crossed start
    have lowU := UInt64.le_iff_toNat_le.mp started
    have handover : u.activationEpoch < u.activationEligibilityEpoch := by
      rw [UInt64.lt_iff_toNat_lt]; omega
    have due : u.activationEligibilityEpoch ≤ next := by rw [UInt64.le_iff_toNat_le]; omega
    change (run.epoched.validators.data[i]?.map (isActiveValidatorAtFork fork · next)).getD false =
      false
    simp [found, isActiveValidatorAtFork, pq, handover, due]

end EthLib.Consensus
