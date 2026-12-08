module

public import EthLib.Consensus.Proofs.Transition.ConsolidationSplit
public import EthLib.Consensus.Proofs.Transition.EligibilityAppended
public import EthLib.Consensus.Proofs.Transition.LookaheadActive
public import EthLib.Consensus.Proofs.Transition.RecentActivity
public import EthLib.Consensus.Proofs.Transition.Totality.EpochExits
import EthLib.Consensus.Proofs.Transition.NearExitRun
import EthLib.Consensus.Proofs.Transition.PendingDepositActivity
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.PqDeposits
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Time
import Batteries.Data.UInt

/-!
# Proofs: Q along a run, and activity at the next epoch (positive M1)

Q says that every validator with an activation epoch also has an eligibility epoch.

Along a run from genesis Q holds at every state, when the PQ part of the run keeps the end of the
consolidation queue below `FAR_FUTURE_EPOCH` (`PqRunCeiling`).

From PQ a slot whose start has Q keeps membership in the active indices up to the epoch after the
current epoch of its start. A PQ run under a ceiling below `FAR_FUTURE_EPOCH` keeps it too.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## Q along a run from genesis -/


/-- The queue end never moves back along a PQ run, so a last state below FAR bounds each earlier
PQ state.

A private copy of `ne_far_of_run` in `LookaheadActive`, which keeps it private. -/
private theorem ne_far_of_run {epochCharge : Nat}
    (law : EpochCharged preset config checks epochCharge) {y x : ForkedBeaconState preset}
    (pqy : .pq ≤ y.fork) (tail : Run config checks y x)
    (final : ∀ pq : .pq ≤ x.fork,
      x.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH) :
    y.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pqy) ≠ FAR_FUTURE_EPOCH := by
  have charged := Run.runCharged law pqy tail
  have le := charged.le
  have farX := final charged.pq
  unfold queueEnd at le
  have electraY : Fork.pectra ≤ y.fork := Nat.le_trans (by decide) pqy
  have electraX : Fork.pectra ≤ x.fork := Nat.le_trans (by decide) charged.pq
  simp only [electraY, electraX, ↓reduceDIte] at le
  intro far
  rw [far] at le
  have := (x.state.earliestConsolidationEpoch (Nat.le_trans (by decide) charged.pq)).toNat_lt
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  exact farX (UInt64.toNat_inj.mp (by omega))

/-- A fork at or after PQ is PQ.

A private copy of `eq_pq_of_pq_le` in `LookaheadActive`, which keeps it private. -/
private theorem eq_pq_of_pq_le {fork : Base.Fork} (late : .pq ≤ fork) : fork = .pq := by
  cases fork <;> first | rfl | exact absurd late (by decide)

/-- Each PQ state of a run from genesis has Q, when a later state of the run has its queue end
below FAR and the PQ fork epoch is below FAR. -/
private theorem Run.activatedEligible_pq {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g)
    (inputs : .pq ≤ x.fork → config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH ∧
      (∃ epochCharge, EpochCharged preset config checks epochCharge) ∧
      ∀ pq : .pq ≤ x.fork,
        x.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH) :
    ∀ {y : ForkedBeaconState preset}, Run config checks g y → Run config checks y x →
      .pq ≤ y.fork → ActivatedEligible y.state := by
  intro y run
  induction run with
  | nil =>
    intro _ pq
    exact absurd pq (Nat.not_le_of_lt (Nat.lt_trans genesis.before (by decide)))
  | @snoc middle last pre step ih =>
    intro tail pqLast
    by_cases beforePq : middle.fork < .pq
    · exact pre.activatedEligible_firstPq genesis beforePq step
    have pqMid : .pq ≤ middle.fork := Nat.le_of_not_lt beforePq
    have eligible := ih ((Run.nil.snoc step).append tail) pqMid
    have pqX : .pq ≤ x.fork :=
      (Run.runCharged epochCharged_epochConsolidationCharge pqLast tail).pq
    obtain ⟨live, ⟨_, law⟩, final⟩ := inputs pqX
    have lastBelow := ne_far_of_run law pqLast tail final
    cases step with
    | block engine signed _ ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact activatedEligible_processBlock pqMid blockRun.processedOk eligible
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
      -- From PQ no upgrade follows the slot.
      have reached := processUpgrades_induction (config := config) (checks := checks)
        (forked := ⟨middle.fork, advanced⟩)
        (property := fun u => middle.fork ≤ u.fork ∧
          (u.fork = middle.fork → u = ⟨middle.fork, advanced⟩))
        (fun {_ post} ⟨le, _⟩ _ => ⟨Nat.le_trans le (Nat.le_of_lt post.property),
          fun same => by
            have crossed := Nat.lt_of_le_of_lt le post.property
            rw [same] at crossed
            exact absurd crossed (Nat.lt_irrefl _)⟩)
        ⟨Nat.le_refl _, fun _ => rfl⟩ upgraded
      obtain rfl := reached.2 ((eq_pq_of_pq_le pqLast).trans (eq_pq_of_pq_le pqMid).symm)
      exact activatedEligible_advanceSlot pqMid live advancedOk lastBelow eligible

/-- Along a run from genesis, every validator with an activation epoch has an eligibility epoch.

From PQ the run must meet `PqRunCeiling`, which keeps each booking below FAR. -/
theorem Run.activatedEligible {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x)
    (ceiling : .pq ≤ x.fork → PqRunCeiling config checks g x) : ActivatedEligible x.state := by
  by_cases before : x.fork < .pq
  · exact run.activatedEligible_prePq genesis before
  refine Run.activatedEligible_pq genesis (fun pqX => ?_) run .nil (Nat.le_of_not_lt before)
  obtain ⟨live, epochCharge, law, y, p, pre, step, suffix, early, pqp, below⟩ := ceiling pqX
  obtain ⟨fork, b⟩ := x
  exact ⟨live, ⟨epochCharge, law⟩, fun pq =>
    (Run.split_ne_far law pre genesis early step pqp pq suffix below).2.2⟩

/-! ## Activity at the next epoch -/

section
variable {fork : Base.Fork}

/-- An epoch at most one after the current epoch is within the fixed epoch of activity. -/
private theorem le_fixed {state : BeaconState preset fork} {epoch : Epoch}
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (near : epoch.toNat ≤ (getCurrentEpoch state).toNat + 1) :
    epoch ≤ activityFixedEpoch state := by
  rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
  have := epoch.toNat_lt
  omega


/-- The slot stays, and membership at `e` is kept when `e` is the epoch after the current one. -/
private def NextKept (e : Epoch) (s t : BeaconState preset fork) : Prop :=
  t.slot = s.slot ∧ (e.toNat = (getCurrentEpoch s).toNat + 1 → ForkActiveAt e s t)

namespace NextKept

private theorem refl (e : Epoch) (s : BeaconState preset fork) : NextKept e s s :=
  ⟨rfl, fun _ _ => rfl⟩

private theorem trans {e : Epoch} {s m t : BeaconState preset fork}
    (one : NextKept e s m) (two : NextKept e m t) : NextKept e s t := by
  have epochEq : getCurrentEpoch m = getCurrentEpoch s := by
    simp only [getCurrentEpoch, one.1]
  refine ⟨two.1.trans one.1, fun next p => ?_⟩
  exact (two.2 (by rw [epochEq]; exact next) p).trans (one.2 next p)

private theorem of_data {e : Epoch} {s t : BeaconState preset fork} (slot : t.slot = s.slot)
    (same : t.validators.data = s.validators.data) : NextKept e s t :=
  ⟨slot, fun _ p => by simp only [isActiveAtFork, same]⟩

/-- A write of one position whose activity at `e` stays is in the relation. -/
private theorem setAt {e : Epoch} {s t : BeaconState preset fork} {i : Nat} {v w : Validator}
    (read : s.validators.data[i]? = some v)
    (activity : e.toNat = (getCurrentEpoch s).toNat + 1 →
      isActiveValidatorAtFork fork w e = isActiveValidatorAtFork fork v e)
    (set : s.setValidatorAt i w = .ok t) : NextKept e s t := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  refine ⟨rfl, fun next j => ?_⟩
  by_cases same : i = j
  · subst j
    simpa [isActiveAtFork, BeaconState.putValidator, Array.getElem?_set, read] using
      activity next
  · simp [isActiveAtFork, BeaconState.putValidator, same]

end NextKept

/-- A validator activated after an epoch is not active at it. -/
private theorem inactive_of_lt {v : Validator} {epoch : Epoch}
    (later : epoch < v.activationEpoch) : isActiveValidatorAtFork fork v epoch = false := by
  have inactive : isActiveValidator v epoch = false := by
    simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact .inl (UInt64.not_le.mpr later)
  unfold isActiveValidatorAtFork
  split <;> simp [inactive]

/-- A refill candidate is not active at the epoch after the current one, from PQ. -/
private theorem inactive_next_of_candidate (pq : .pq ≤ fork) {forkEpoch e : Epoch}
    {s : BeaconState preset fork} {v : Validator}
    (next : e.toNat = (getCurrentEpoch s).toNat + 1)
    (candidate : PqDeposits.refillCandidate forkEpoch s v = true) :
    isActiveValidatorAtFork fork v e = false := by
  unfold PqDeposits.refillCandidate at candidate
  split at candidate
  · rename_i old
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at candidate
    simp only [PqDeposits.replaced, decide_eq_true_eq] at old
    have handed : v.activationEligibilityEpoch ≤ e := by
      have := UInt64.lt_iff_toNat_lt.mp candidate.2
      exact UInt64.le_iff_toNat_le.mpr (by omega)
    simp [isActiveValidatorAtFork, pq, old, handed]
  · simp only [isRefillCandidate, isEligibleForActivation, bne_iff_ne, ne_eq] at candidate
    split at candidate
    · cases candidate
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at candidate
      exact active_false_of_far candidate.1.2

/-- A booking lands at least `1 + MAX_SEED_LOOKAHEAD` epochs after the current epoch. -/
private theorem moveToActiveValidator_late {perEpoch amount forkEpoch : Gwei}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {epoch : Epoch}
    (moved : PqDeposits.moveToActiveValidator perEpoch s electra index amount forkEpoch =
      .ok (t, epoch)) :
    (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ epoch.toNat := by
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, liftArith, mapError_ok_iff, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at moved
  obtain ⟨first, firstOk, ⟨atEpoch, left⟩, queued, _, _, _, _, rfl, rfl⟩ := moved
  have firstValue := (computeActivationExitEpoch_ok_iff.mp firstOk).2
  have later := (churnQueue_spend queued).1
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_max] at later
  change _ ≤ atEpoch.toNat
  omega

/-- A refill booking keeps membership at the next epoch: the candidate is not active there, and
its new activation epoch is later. -/
private theorem nextKept_move (pq : .pq ≤ fork)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {churn amount : Gwei} {marker booked e : Epoch} {idx : ValidatorIndex}
    {electra : .pectra ≤ fork} {v : Validator} {s t : BeaconState preset fork}
    (read : s.validators.data[idx.toNat]? = some v)
    (eligible : PqDeposits.refillCandidate marker s v = true)
    (moved : PqDeposits.moveToActiveValidator churn s electra idx amount marker =
      .ok (t, booked)) : NextKept e s t := by
  have late := moveToActiveValidator_late moved
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, liftArith, mapError_ok_iff, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at moved
  obtain ⟨first, firstOk, ⟨atEpoch, left⟩, queue, old, found, _, set, rfl, rfl⟩ := moved
  have found' := getValidator_eq_ok_iff.mp found
  change s.validators.data[idx.toNat]? = some old at found'
  cases Option.some.inj (read.symm.trans found')
  rw [setValidator_eq_setValidatorAt] at set
  refine NextKept.trans ?_ (NextKept.setAt (set := set) (by exact read) fun next => ?_)
  · exact .of_data rfl rfl
  rw [inactive_next_of_candidate pq (by exact next) eligible]
  exact inactive_of_lt (UInt64.lt_iff_toNat_lt.mpr (by
    change e.toNat < atEpoch.toNat
    have next' : e.toNat = (getCurrentEpoch s).toNat + 1 := by exact next
    have late' : (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
        atEpoch.toNat := late
    omega))

/-- A refill keeps membership at the next epoch. -/
private theorem nextKept_refill (pq : .pq ≤ fork)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {churn : Gwei} {electra : .pectra ≤ fork} {e : Epoch} {s t : BeaconState preset fork}
    (filled : PqDeposits.refill config churn s electra = .ok t) : NextKept e s t := by
  unfold PqDeposits.refill at filled
  split at filled
  · cases filled; exact .refl _ _
  apply foldlM_ok_invariant_of_visits (NextKept e s) _ (.refl _ _) filled
  intro u entry next visit kept step
  obtain ⟨v, i⟩ := entry
  obtain ⟨read, eligible⟩ := PqDeposits.refill_candidate_at_visit config visit
  simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨idx, converted, ⟨_, _⟩, moved, rfl⟩ := step
  exact kept.trans (nextKept_move pq maxLookahead
    (by rwa [(ofNatChecked_ok_iff.mp converted).2]) eligible moved)

/-- An exit keeps membership at the next epoch: it lands after the fixed epoch. -/
private theorem nextKept_exit (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {idx : ValidatorIndex} {e : Epoch} {s t : BeaconState preset fork}
    (step : initiateValidatorExit config s idx = .ok t) : NextKept e s t := by
  obtain ⟨v, found, ⟨_, rfl⟩ | ⟨far, queued, exitEpoch, withdrawable, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok step
  · exact .refl _ _
  have later := exitQueue_lt_removed queue
  obtain ⟨_, _, queuedEq⟩ := exitQueue_eq queue
  have first : NextKept e s queued := by rw [queuedEq]; exact .of_data rfl rfl
  have read : getValidator queued idx = .ok v := by rw [queuedEq]; exact found
  rw [setValidator_eq_setValidatorAt] at set
  refine first.trans (NextKept.setAt (getValidator_eq_ok_iff.mp read) (fun next => ?_) set)
  have epoch : getCurrentEpoch queued = getCurrentEpoch s :=
    congrArg (computeEpochAtSlot preset) first.1
  rw [epoch] at next
  have ordinary := isActiveValidator_eq_of_exit (old := v) (epoch := e)
    (validator := { v with exitEpoch, withdrawableEpoch := withdrawable })
    rfl far (activityFixedEpoch_lt_of_toNat_lt later)
    (le_fixed maxLookahead (by omega))
  unfold isActiveValidatorAtFork
  split <;> simp only [ordinary]

/-- From PQ, the registry pass keeps membership at the next epoch, when its input has Q.

The queue write removes an activated validator whose eligibility epoch is unset from the next
epoch's active set. Q excludes it, so the write only touches validators with no activation. -/
private theorem nextKept_registry (pq : .pq ≤ fork)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {e : Epoch} {s t : BeaconState preset fork} (held : ActivatedEligible s)
    (step : processRegistryUpdates config s = .ok t) : NextKept e s t := by
  obtain ⟨updated, _, pass, _, refill⟩ := processRegistryUpdates_ok_of_pq pq step
  refine NextKept.trans (m := updated) ?_ (nextKept_refill pq maxLookahead refill)
  -- Q carries through the pass, since each entry keeps it and the registry keeps its size.
  let Rel (a b : BeaconState preset fork) : Prop :=
    ActivatedEligible a → ActivatedEligible b ∧ NextKept e a b
  suffices Rel s updated from (this held).2
  apply foldlM_ok_rel Rel (fun _ q => ⟨q, .refl _ _⟩)
    (fun one two q => ⟨(two (one q).1).1, (one q).2.trans (two (one q).1).2⟩) _ pass
  intro a i b action q
  have kept := eligibleKept_updateRegistryEntryElectra pq action
  refine ⟨?_, ?_⟩
  · refine q.of_kept kept (.of_size ?_)
    simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at action
    obtain ⟨v, _, action⟩ := action
    split at action
    · simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at action
      obtain ⟨_, _, set⟩ := action
      exact Nat.le_of_eq (sameSizes_setValidatorAt set).1
    split at action
    · obtain ⟨_, _, exited⟩ := bind_ok_iff.mp action
      exact Nat.le_of_eq (sameSizes_initiateValidatorExit (liftAccessor_ok.mp exited)).1
    split at action
    · exact Nat.le_of_eq (sameSizes_setValidatorAt (liftAccessor_ok.mp action)).1
    · cases action; exact Nat.le_refl _
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at action
  obtain ⟨v, found, action⟩ := action
  split at action
  · rename_i eligible
    simp only [isEligibleForActivationQueue, Bool.and_eq_true, beq_iff_eq] at eligible
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at action
    obtain ⟨next, added, set⟩ := action
    have read := getValidatorAt_eq_ok_iff.mp found
    -- Q: with no eligibility epoch, the validator has no activation epoch either.
    have unactivated : v.activationEpoch = FAR_FUTURE_EPOCH := by
      by_contra activated
      exact q i v read activated eligible.1
    refine NextKept.setAt read (fun _ => ?_) set
    rw [active_false_of_far (v := { v with activationEligibilityEpoch := next }) unactivated,
      active_false_of_far unactivated]
  split at action
  · obtain ⟨_, _, exited⟩ := bind_ok_iff.mp action
    exact nextKept_exit maxLookahead (liftAccessor_ok.mp exited)
  split at action
  · rename_i eligible
    exact False.elim ((Nat.not_lt_of_ge pq)
      (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp eligible).1))
  · cases action; exact .refl _ _

/-- Scheduling an entrant changes only its position, where it is activated at least
`1 + MAX_SEED_LOOKAHEAD` epochs after the current epoch. -/
private theorem schedule_late {perEpoch amount forkEpoch : Gwei} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {path : PqDeposits.Admission}
    {epoch : Epoch}
    (booked : PqDeposits.schedule perEpoch s electra index amount path forkEpoch = .ok (t, epoch)) :
    t.slot = s.slot ∧
      (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ epoch.toNat ∧
      (∀ p, p ≠ index.toNat → t.validators.data[p]? = s.validators.data[p]?) ∧
      ∀ w, t.validators.data[index.toNat]? = some w → w.activationEpoch = epoch := by
  unfold PqDeposits.schedule at booked
  obtain ⟨⟨mid, a⟩, moved, rest⟩ := bind_ok_iff.mp booked
  have after := moveToActiveValidator_late moved
  obtain ⟨_, entered, _, enteredOk, assigned, _⟩ := PqDeposits.moveToActiveValidator_entry moved
  have midSlot : mid.slot = s.slot := by
    simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, liftArith, mapError_ok_iff, pure,
      Except.pure, Except.ok.injEq, Prod.mk.injEq] at moved
    obtain ⟨_, _, ⟨_, _⟩, _, _, _, _, set, rfl, _⟩ := moved
    obtain ⟨_, rfl⟩ := setValidator_ok set
    rfl
  have midOther (p : Nat) (other : p ≠ index.toNat) :
      mid.validators.data[p]? = s.validators.data[p]? :=
    (PqDeposits.moveToActiveValidator_other other moved).1
  cases path with
  | fromReserve =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨rfl, rfl⟩ := rest
    refine ⟨midSlot, after, midOther, fun w read => ?_⟩
    rw [getValidator_eq_ok_iff.mp enteredOk] at read
    cases read
    exact assigned
  | newValidator =>
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨v, found, _, _, final, set, rfl, rfl⟩ := rest
    have v_eq : v = entered := Except.ok.inj (found.symm.trans enteredOk)
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    refine ⟨midSlot, after, fun p other => ?_, fun w read => ?_⟩
    · simp [BeaconState.putValidator, Ne.symm other, midOther p other]
    · simp [BeaconState.putValidator] at read
      subst read
      simpa [v_eq] using assigned

/-- From PQ, a replacement keeps membership at the next epoch when the entrant is not active there.

The handover of the outgoing validator lands after the next epoch, and so does the entrant's
activation. -/
private theorem nextKept_replaceSmallest (pq : .pq ≤ fork)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) {perEpoch amount forkEpoch : Gwei}
    {e : Epoch} {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {path : PqDeposits.Admission} {won : Bool} {v : Validator}
    (found : getValidator s index = .ok v)
    (inactive : e.toNat = (getCurrentEpoch s).toNat + 1 →
      isActiveValidatorAtFork fork v e = false)
    (replaced : PqDeposits.replaceSmallest perEpoch s electra index amount path forkEpoch =
      .ok (t, won)) :
    NextKept e s t := by
  cases won
  · unfold PqDeposits.replaceSmallest at replaced
    split at replaced
    · cases replaced; exact .refl _ _
    split at replaced
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at replaced
      obtain ⟨_, _, _, _, _, ⟨⟩⟩ := replaced
    · cases replaced; exact .refl _ _
  obtain ⟨old, i, mid, activation, _, chosen, _, scheduled, _, _, set⟩ :=
    PqDeposits.replaceSmallest_handover replaced
  obtain ⟨atOld, eligible, _⟩ := PqDeposits.replacementTarget_best chosen
  obtain ⟨slot, after, other, atIndex⟩ := schedule_late scheduled
  have read := getValidator_eq_ok_iff.mp found
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨slot, fun next p => ?_⟩
  have later : e < activation := UInt64.lt_iff_toNat_lt.mpr (by omega)
  simp only [isActiveAtFork, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set]
  by_cases atI : i = p
  · subst p
    -- Not replaced before, and the handover is after the next epoch, so the test is the same.
    have notReplaced : ¬ old.activationEpoch < old.activationEligibilityEpoch := by
      simp only [PqDeposits.replaceable, PqDeposits.replaced, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at eligible
      exact eligible.2
    have kept : isActiveValidatorAtFork fork { old with activationEligibilityEpoch := activation }
        e = isActiveValidatorAtFork fork old e := by
      simp [isActiveValidatorAtFork, pq, notReplaced, UInt64.not_le.mpr later, isActiveValidator]
    simp [atOld, kept]
  · simp only [atI, ite_false]
    by_cases atEntrant : p = index.toNat
    · subst p
      rw [read]
      cases h : mid.validators.data[index.toNat]? with
      | none => simp [inactive next]
      | some w => simp [inactive_of_lt ((atIndex w h).symm ▸ later), inactive next]
    · rw [other p atEntrant]

/-- From PQ, a pending deposit keeps membership at the next epoch. -/
private theorem nextKept_applyPendingDepositPq (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {e : Epoch} {s t : BeaconState preset fork} {pq : .pq ≤ fork} {d : PendingDeposit}
    (run : applyPendingDepositPq config checks s pq d = .ok t) : NextKept e s t := by
  unfold applyPendingDepositPq at run
  dsimp only at run
  split at run
  · -- A known key: a top-up, then possibly a return from the reserve.
    simp only [bind_ok_iff, liftAccessor_ok] at run
    obtain ⟨index, _, top⟩ := run
    unfold PqDeposits.applyTopUp at top
    obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp top
    have first : NextKept e s credited :=
      .of_data (by obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp credit; rfl)
        (congrArg (·.data) (increaseBalance_validators credit))
    have epochEq : getCurrentEpoch credited = getCurrentEpoch s := by
      simp only [getCurrentEpoch, first.1]
    obtain ⟨v, found, rest⟩ := bind_ok_iff.mp rest
    dsimp only at rest
    split at rest
    · rename_i candidate
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨_, _, _, _, ⟨_, _⟩, replaced, rfl⟩ := rest
      exact first.trans (nextKept_replaceSmallest pq maxLookahead found
        (fun next => inactive_next_of_candidate pq next (by simpa using candidate)) replaced)
    · cases rest
      exact first
  · -- A new key.
    obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp run
    cases creates
    · cases rest; exact .refl _ _
    simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
    obtain ⟨index, indexOk, added, add, v, found, branch⟩ := rest
    have size := (getIndexForNewValidator_ok_iff.mp indexOk).2
    have pushed := addValidatorToRegistry_validators_eq_push add
    have addedSlot := addValidatorToRegistry_slot add
    have read := getValidator_eq_ok_iff.mp found
    rw [pushed, size, Array.getElem?_push_size] at read
    obtain rfl := Option.some.inj read
    have newInactive {epoch : Epoch} := active_false_of_far (fork := fork) (epoch := epoch)
      (v := getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials d.amount) rfl
    -- The new validator joins at the end, where no validator was, and it is not active.
    have first : NextKept e s added := by
      refine ⟨addedSlot, fun _ p => ?_⟩
      unfold isActiveAtFork
      rw [pushed, Array.getElem?_push]
      by_cases atEnd : p = s.validators.data.size
      · subst atEnd
        simp [newInactive]
      · simp [atEnd]
    -- An immediate exit writes the exit of the new validator, which is still not active.
    have exitSame {u : BeaconState preset fork} (exit : (do
        let w ← liftAccessor (liftArith (addChecked (getCurrentEpoch s)
          config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
        liftAccessor (added.setValidator index
          { getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials d.amount with
            exitEpoch := getCurrentEpoch s, withdrawableEpoch := w })) = .ok u) :
        NextKept e s u := by
      simp only [bind_ok_iff, liftAccessor_ok] at exit
      obtain ⟨_, _, set⟩ := exit
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      refine first.trans ⟨rfl, fun _ p => ?_⟩
      simp only [isActiveAtFork, BeaconState.putValidator,
        Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set]
      by_cases atIndex : index.toNat = p
      · subst atIndex
        rw [pushed, size, Array.getElem?_push_size]
        simp [newInactive, active_false_of_far (fork := fork) (epoch := e)
          (v := { getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials d.amount with
            exitEpoch := getCurrentEpoch s, withdrawableEpoch := ‹_› }) rfl]
      · simp [atIndex]
    split at branch
    · simp only [bind_ok_iff, liftAccessor_ok] at branch
      obtain ⟨_, _, ⟨scheduled, won⟩, replaced, finish⟩ := branch
      have second := nextKept_replaceSmallest (e := e) pq maxLookahead found
        (fun _ => newInactive) replaced
      cases won
      · exact exitSame finish
      · cases finish
        exact (first.trans second).trans (.of_data rfl rfl)
    · exact exitSame branch

/-- From PQ, each epoch stage keeps membership at the next epoch; the registry stage needs Q. -/
private theorem nextKept_stage (pq : .pq ≤ fork)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {e : Epoch} {k : EpochStage} {s t : BeaconState preset fork}
    (eligible : k = .registry → ActivatedEligible s)
    (action : EpochStage.action config checks k s = .ok t) : NextKept e s t := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) pq
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) pq
  have early : ¬ fork < .pq := Nat.not_lt_of_ge pq
  have late : ¬ fork < .hegota := Nat.not_lt_of_ge (Nat.le_trans (by decide) pq)
  have edge := EpochStage.action_cases.mp action
  cases k <;> simp only [EpochStage.Edge, pq, electra, altair, capella, gloas, fulu, early,
    late, and_false, ↓reduceDIte] at edge
  case justification =>
    exact .of_data (processJustificationAndFinalization_slot edge)
      (congrArg (·.data) (processJustificationAndFinalization_keeps edge).2.2.2.2.2.1)
  case inactivity => rw [processInactivityUpdates_frame edge]; exact .of_data rfl rfl
  case rewards => rw [processRewardsAndPenalties_frame edge]; exact .of_data rfl rfl
  case reserveRewards =>
    apply processReserveRewards_rel (NextKept e) (fun _ => .refl _ _)
      (fun a b => a.trans b) _ edge
    intro _ _ _ _ inc
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
    exact .of_data rfl rfl
  case registry => exact nextKept_registry pq maxLookahead (eligible rfl) edge
  case slashings => rw [processSlashings_frame edge]; exact .of_data rfl rfl
  case pendingDeposits =>
    simp only [processPendingDepositsAtFork, pq, ↓reduceDIte] at edge
    exact processPendingDeposits_of (NextKept e) (fun _ => .refl _ _) (fun a b => a.trans b)
      (fun h => nextKept_applyPendingDepositPq maxLookahead h) (fun _ _ _ => .of_data rfl rfl)
      edge
  case pendingConsolidations =>
    exact .of_data (frame_processPendingConsolidations edge).slot
      (congrArg (·.data) (processPendingConsolidations_kept edge).1)
  case payments => rw [processBuilderPendingPayments_eq edge]; exact .of_data rfl rfl
  case effectiveBalances =>
    apply processEffectiveBalanceUpdates_induction (NextKept e s) _ (.refl _ _) edge
    intro current i next prior update
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at update
    obtain ⟨v, found, _, _, effectiveBalance, _, set⟩ := update
    exact prior.trans (NextKept.setAt (w := { v with effectiveBalance })
      (getValidatorAt_eq_ok_iff.mp found) (fun _ => rfl) set)
  case slashingsReset =>
    obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    exact .of_data rfl rfl
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    exact .of_data rfl rfl
  case history =>
    unfold processHistoricalSummariesUpdate at edge
    simp only [bind, Except.bind, pure, Except.pure] at edge
    repeat' (split at edge <;> try cases edge)
    all_goals exact .of_data rfl rfl
  case proposerLookahead | ptcWindow =>
    first | unfold processProposerLookahead at edge | unfold processPtcWindow at edge
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
    obtain ⟨_, _, _, _, rfl⟩ := edge; exact .of_data rfl rfl
  all_goals subst t; exact .of_data rfl rfl

/-- The stages before the registry keep the registry. -/
private theorem registry_eq_before_registry (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks) (EpochStage.stagesBefore .registry) s t) :
    t.validators.data = s.validators.data := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  refine (trace.transport (fun a b => a.validators.data = b.validators.data) (fun _ => rfl)
    (fun {a b c} (one : a.validators.data = b.validators.data)
      (two : b.validators.data = c.validators.data) => one.trans two) ?_).symm
  intro k member a b action
  have edge := EpochStage.action_cases.mp action
  change k ∈ [.justification, .inactivity, .rewards, .reserveRewards] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;>
    simp only [EpochStage.Edge, pq, altair, ↓reduceDIte] at edge
  · exact (congrArg (·.data) (processJustificationAndFinalization_keeps edge).2.2.2.2.2.1).symm
  · rw [processInactivityUpdates_frame edge]
  · rw [processRewardsAndPenalties_frame edge]
  · apply processReserveRewards_rel (fun a b => a.validators.data = b.validators.data)
      (fun _ => rfl) (fun one two => one.trans two) _ edge
    intro _ _ _ _ inc
    exact (congrArg (·.data) (increaseBalance_validators inc)).symm

/-- From PQ, an epoch keeps membership at the next epoch, when its input has Q. -/
private theorem nextKept_processEpoch (pq : .pq ≤ fork)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) {e : Epoch}
    {s t : BeaconState preset fork} (held : ActivatedEligible s)
    (computed : processEpoch config checks s = .ok t) : NextKept e s t := by
  obtain ⟨before, next, head, registry, tail⟩ := processEpoch_cut .registry computed
  have same := registry_eq_before_registry pq head
  have first : NextKept e s before := by
    refine head.transport (NextKept e) (fun _ => .refl _ _) (fun a b => a.trans b) ?_
    intro k member a b action
    refine nextKept_stage pq maxLookahead (fun atRegistry => ?_) action
    subst atRegistry
    exact absurd member (by decide)
  have heldBefore : ActivatedEligible before := fun i v read =>
    held i v (by rw [← same]; exact read)
  refine first.trans ((nextKept_stage pq maxLookahead (fun _ => heldBefore) registry).trans ?_)
  refine tail.transport (NextKept e) (fun _ => .refl _ _) (fun a b => a.trans b) ?_
  intro k member a b action
  refine nextKept_stage pq maxLookahead (fun atRegistry => ?_) action
  subst atRegistry
  exact absurd member (by decide)

/-- Positive M1: from PQ, a slot keeps membership at every epoch from the previous epoch of its
end up to the epoch after the current epoch of its start, when the start has Q and
`MAX_SEED_LOOKAHEAD` is at least one. -/
theorem forkActiveAt_advanceSlot_next (pq : .pq ≤ fork)
    (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {state after : BeaconState preset fork} (held : ActivatedEligible state)
    (computed : advanceSlot config checks state = .ok after) {epoch : Epoch}
    (low : getPreviousEpoch after ≤ epoch)
    (high : epoch.toNat ≤ (getCurrentEpoch state).toNat + 1) :
    ForkActiveAt epoch state after := by
  by_cases current : epoch ≤ getCurrentEpoch state
  · exact forkActiveAt_advanceSlot computed low current
  have next : epoch.toNat = (getCurrentEpoch state).toNat + 1 := by
    have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp current)
    omega
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨w, cached⟩ := processSlot_ok run.cachedOk
  obtain ⟨_, crossed⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
  · have heldCached : ActivatedEligible run.cached := by
      rw [cached]; exact held
    have kept := (nextKept_processEpoch pq maxLookahead heldCached crossed).2
      (by rw [cached]; exact next)
    rw [cached] at kept
    exact kept
  · intro i
    change isActiveAtFork run.epoched epoch i = _
    rw [same, cached]
    rfl

/-- Along a PQ run, each state has Q and keeps membership with the start at every epoch from the
previous epoch of that state up to the epoch after the current epoch of the start.

The ceiling of the run is read at its last state, which bounds the queue end of every earlier state.
-/
private theorem Run.nextHolds (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {x y : ForkedBeaconState preset}
    (pqx : .pq ≤ x.fork) (held : ActivatedEligible x.state)
    (final : ∀ pq : .pq ≤ y.fork,
      y.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH) :
    ∀ {z : ForkedBeaconState preset}, Run config checks x z → Run config checks z y →
      .pq ≤ z.fork ∧ ActivatedEligible z.state ∧ ∀ epoch : Epoch,
        getPreviousEpoch z.state ≤ epoch →
        epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 1 → ForkActiveAt epoch x.state z.state := by
  have law : EpochCharged preset config checks (epochConsolidationCharge preset config) :=
    epochCharged_epochConsolidationCharge
  intro z run
  induction run with
  | nil => exact fun _ => ⟨pqx, held, fun _ _ _ _ => rfl⟩
  | @snoc middle last pre step ih =>
    intro tail
    obtain ⟨pqMid, eligible, kept⟩ := ih ((Run.nil.snoc step).append tail)
    have pqLast : .pq ≤ last.fork := Nat.le_trans pqMid step.chainStep.fork_le
    -- The current epoch never moves back, so neither does the previous one.
    have startLe := (Run.runCharged law pqx pre).epochs
    have stepLe := (Run.runCharged law pqMid (Run.nil.snoc step)).epochs
    unfold epochOf at startLe stepLe
    have prevLe : getPreviousEpoch middle.state ≤ getPreviousEpoch last.state := by
      rw [UInt64.le_iff_toNat_le, getPreviousEpoch_toNat, getPreviousEpoch_toNat]
      omega
    have compose (stepKept : ∀ epoch : Epoch, getPreviousEpoch last.state ≤ epoch →
        epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 1 →
        ForkActiveAt epoch middle.state last.state) (epoch : Epoch)
        (low : getPreviousEpoch last.state ≤ epoch)
        (high : epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 1) :
        ForkActiveAt epoch x.state last.state := fun i =>
      (stepKept epoch low high i).trans (kept epoch (UInt64.le_trans prevLe low) high i)
    cases step with
    | block engine signed _ ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      refine ⟨pqLast, activatedEligible_processBlock pqMid blockRun.processedOk eligible,
        compose fun epoch _ high => ?_⟩
      exact forkActiveKept_processBlock blockRun.processedOk epoch
        (le_fixed maxLookahead (by dsimp only at startLe; omega))
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
      -- From PQ no upgrade follows the slot.
      have reached := processUpgrades_induction (config := config) (checks := checks)
        (forked := ⟨middle.fork, advanced⟩)
        (property := fun u => middle.fork ≤ u.fork ∧
          (u.fork = middle.fork → u = ⟨middle.fork, advanced⟩))
        (fun {_ post} ⟨le, _⟩ _ => ⟨Nat.le_trans le (Nat.le_of_lt post.property),
          fun same => by
            have crossed := Nat.lt_of_le_of_lt le post.property
            rw [same] at crossed
            exact absurd crossed (Nat.lt_irrefl _)⟩)
        ⟨Nat.le_refl _, fun _ => rfl⟩ upgraded
      obtain rfl := reached.2 ((eq_pq_of_pq_le pqLast).trans (eq_pq_of_pq_le pqMid).symm)
      have below := ne_far_of_run law pqLast tail final
      refine ⟨pqLast, activatedEligible_advanceSlot pqMid live advancedOk below eligible,
        compose fun epoch low high => ?_⟩
      exact forkActiveAt_advanceSlot_next pqMid maxLookahead eligible advancedOk low
        (by omega)

/-- From PQ, a run keeps membership in the active indices at every epoch from the previous epoch
of its end up to the epoch after the current epoch of its start, and its end has Q.

The start must have Q, the PQ fork epoch must be below `FAR_FUTURE_EPOCH`, and the ceiling of the
run must be below `FAR_FUTURE_EPOCH`, which bounds the queue end of each state of the run. -/
theorem Run.forkActiveAt_next (maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH) {x : ForkedBeaconState preset}
    {fork : Base.Fork} {y : BeaconState preset fork} (pqx : .pq ≤ x.fork) (pq : .pq ≤ fork)
    (held : ActivatedEligible x.state) (run : Run config checks x ⟨fork, y⟩)
    (below : runCeiling (epochConsolidationCharge preset config) run.blocks x ⟨fork, y⟩ <
      FAR_FUTURE_EPOCH.toNat)
    {epoch : Epoch} (low : getPreviousEpoch y ≤ epoch)
    (high : epoch.toNat ≤ (getCurrentEpoch x.state).toNat + 1) :
    ActivatedEligible y ∧ ForkActiveAt epoch x.state y := by
  have law : EpochCharged preset config checks (epochConsolidationCharge preset config) :=
    epochCharged_epochConsolidationCharge
  have final := (Run.earliestConsolidationEpoch_ne_far law pqx pq run below).2
  obtain ⟨_, eligible, kept⟩ := Run.nextHolds maxLookahead live pqx held
    (y := ⟨fork, y⟩) (fun _ => final) run .nil
  exact ⟨eligible, kept epoch low high⟩

end

end EthLib.Consensus
