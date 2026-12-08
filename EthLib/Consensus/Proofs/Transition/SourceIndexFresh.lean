module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.PqDeposits
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.Operations
import Batteries.Data.UInt

/-!
# Proofs: slots and blocks raise no activity up to the fixed epoch

Within one fork, a slot or a block makes no validator newly active up to a fixed epoch.

That epoch is the fixed epoch of the state before the step.

So a validator appended after a state is not active at any such epoch, at every later state.

The fixed epoch saturates at `2^64 - 1`, where no validator is active.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- Two states of one fork, the second at the same or a later epoch.

Up to the fixed epoch of the first, a position active in the second is active in the first. -/
structure ActivityNotRaised (state after : BeaconState preset fork) : Prop where
  later : getCurrentEpoch state ≤ getCurrentEpoch after
  active : ∀ epoch ≤ activityFixedEpoch state, ∀ position,
    isActiveAt after epoch position = true → isActiveAt state epoch position = true

theorem ActivityNotRaised.refl (state : BeaconState preset fork) :
    ActivityNotRaised state state :=
  ⟨UInt64.le_refl _, fun _ _ _ => id⟩

theorem ActivityNotRaised.trans {first second third : BeaconState preset fork}
    (one : ActivityNotRaised first second) (two : ActivityNotRaised second third) :
    ActivityNotRaised first third where
  later := UInt64.le_trans one.later two.later
  active epoch fixed position active :=
    one.active epoch fixed position (two.active epoch
      (UInt64.le_trans fixed (activityFixedEpoch_mono one.later)) position active)

/-- A state with the same activity up to the fixed epoch, and a later epoch, raises none. -/
theorem ActivityNotRaised.of_activeKept
    (later : getCurrentEpoch state ≤ getCurrentEpoch after)
    (kept : ActiveKept (activityFixedEpoch state) state after) : ActivityNotRaised state after :=
  ⟨later, fun epoch fixed position active => (kept epoch fixed position).symm ▸ active⟩

/-- A position past the registry of the first state is not active in the second state.

That holds at each epoch up to the fixed epoch of the first state. -/
theorem ActivityNotRaised.not_active_of_size_le (kept : ActivityNotRaised state after)
    {epoch : Epoch} (fixed : epoch ≤ activityFixedEpoch state) {position : Nat}
    (appended : state.validators.data.size ≤ position) :
    isActiveAt after epoch position = false := by
  cases active : isActiveAt after epoch position
  · rfl
  have before := kept.active epoch fixed position active
  simp [isActiveAt, Array.getElem?_eq_none appended] at before

/-! ## One stage at a time -/

/-- The slot stays, and no position becomes active up to the fixed epoch. -/
private def NoNew (s t : BeaconState preset fork) : Prop :=
  t.slot = s.slot ∧ ∀ epoch ≤ activityFixedEpoch s, ∀ position,
    isActiveAt t epoch position = true → isActiveAt s epoch position = true

private theorem NoNew.refl (s : BeaconState preset fork) : NoNew s s :=
  ⟨rfl, fun _ _ _ => id⟩

private theorem NoNew.trans {s m t : BeaconState preset fork} (one : NoNew s m)
    (two : NoNew m t) : NoNew s t := by
  have fixed : activityFixedEpoch m = activityFixedEpoch s := activityFixedEpoch_eq_of_slot one.1
  exact ⟨two.1.trans one.1, fun epoch le position active =>
    one.2 epoch le position (two.2 epoch (fixed ▸ le) position active)⟩

private theorem NoNew.of_data {s t : BeaconState preset fork} (slot : t.slot = s.slot)
    (same : t.validators.data = s.validators.data) : NoNew s t :=
  ⟨slot, fun _ _ _ active => by simpa only [isActiveAt, same] using active⟩

/-- A write keeps the slot and raises no activity if the new validator raises none. -/
private theorem NoNew.setAt {s t : BeaconState preset fork} {i : Nat} {v w : Validator}
    (read : s.validators.data[i]? = some v)
    (one : ∀ epoch ≤ activityFixedEpoch s,
      isActiveValidator w epoch = true → isActiveValidator v epoch = true)
    (set : s.setValidatorAt i w = .ok t) : NoNew s t := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  refine ⟨rfl, fun epoch le j active => ?_⟩
  by_cases same : i = j
  · subst j
    simp only [isActiveAt, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set_self (Array.getElem?_eq_some_iff.mp read).1, read, Option.map_some,
      Option.getD_some] at active ⊢
    exact one epoch le active
  · simpa [isActiveAt, BeaconState.putValidator, same] using active

/-- A validator with no activation epoch is active at no epoch. -/
private theorem not_active_of_far {v : Validator} (far : v.activationEpoch = FAR_FUTURE_EPOCH)
    (epoch : Epoch) : isActiveValidator v epoch = false := by
  have bound := v.exitEpoch.toNat_lt
  simp only [isActiveValidator, far, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  by_cases le : FAR_FUTURE_EPOCH ≤ epoch
  · right
    intro lt
    have h1 := UInt64.le_iff_toNat_le.mp le
    have h2 := UInt64.lt_iff_toNat_lt.mp lt
    change 18446744073709551615 ≤ _ at h1
    omega
  · exact .inl le

/-- A validator activated after an epoch is not active at it. -/
private theorem not_active_of_lt {v : Validator} {epoch : Epoch}
    (later : epoch < v.activationEpoch) : isActiveValidator v epoch = false := by
  simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact .inl (UInt64.not_le.mpr later)

/-- An exit set on a validator with no exit makes it active at no new epoch. -/
private theorem active_of_exit {v w : Validator}
    (activation : w.activationEpoch = v.activationEpoch)
    (far : v.exitEpoch = FAR_FUTURE_EPOCH) {epoch : Epoch}
    (active : isActiveValidator w epoch = true) : isActiveValidator v epoch = true := by
  have bound := w.exitEpoch.toNat_lt
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, activation, far] at active ⊢
  refine ⟨active.1, ?_⟩
  have := UInt64.lt_iff_toNat_lt.mp active.2
  rw [UInt64.lt_iff_toNat_lt]
  change _ < 18446744073709551615
  omega

/-- A booking activates its validator after the fixed epoch. -/
private theorem moveToActiveValidator_after_fixed {perEpoch amount forkEpoch : Gwei}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {epoch : Epoch}
    (moved : PqDeposits.moveToActiveValidator perEpoch s electra index amount forkEpoch =
      .ok (t, epoch)) :
    activityFixedEpoch s < epoch := by
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, liftArith, mapError_ok_iff, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at moved
  obtain ⟨first, firstOk, ⟨atEpoch, left⟩, queued, _, _, _, _, rfl, rfl⟩ := moved
  have firstValue := (computeActivationExitEpoch_ok_iff.mp firstOk).2
  have later := (churnQueue_spend queued).1
  change activityFixedEpoch s < atEpoch
  rw [UInt64.lt_iff_toNat_lt, activityFixedEpoch_toNat]
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_max] at later
  omega

private theorem noNew_move {churn amount : Gwei} {marker booked : Epoch} {idx : ValidatorIndex}
    {electra : .pectra ≤ fork}
    (moved : PqDeposits.moveToActiveValidator churn state electra idx amount marker =
      .ok (after, booked)) : NoNew state after := by
  have later := moveToActiveValidator_after_fixed moved
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, liftArith, mapError_ok_iff, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at moved
  obtain ⟨first, firstOk, ⟨e, left⟩, queue, old, found, _, set, rfl, rfl⟩ := moved
  have found' := getValidator_eq_ok_iff.mp found
  rw [setValidator_eq_setValidatorAt] at set
  apply NoNew.setAt (set := set) (by exact found')
  intro epoch le active
  have entered : epoch < e := UInt64.lt_of_le_of_lt le later
  rw [not_active_of_lt entered] at active
  cases active

private theorem noNew_refill {churn : Gwei} {electra : .pectra ≤ fork}
    (filled : PqDeposits.refill config churn state electra = .ok after) : NoNew state after := by
  unfold PqDeposits.refill at filled
  split at filled
  · cases filled; exact .refl _
  apply foldlM_ok_invariant (NoNew state) _ (NoNew.refl _) filled
  intro s entry next kept step
  simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨_, _, ⟨_, _⟩, moved, rfl⟩ := step
  exact kept.trans (noNew_move moved)

private theorem noNew_exit {idx : ValidatorIndex}
    (step : initiateValidatorExit config state idx = .ok after) : NoNew state after := by
  obtain ⟨v, found, ⟨_, rfl⟩ | ⟨far, queued, exitEpoch, withdrawable, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok step
  · exact .refl _
  obtain ⟨_, _, queuedEq⟩ := exitQueue_eq queue
  have first : NoNew state queued := by rw [queuedEq]; exact .of_data rfl rfl
  have read : getValidator queued idx = .ok v := by rw [queuedEq]; exact found
  rw [setValidator_eq_setValidatorAt] at set
  exact first.trans (NoNew.setAt (w := { v with exitEpoch, withdrawableEpoch := withdrawable })
    (getValidator_eq_ok_iff.mp read) (fun _ _ active => active_of_exit (by rfl) far active) set)

private theorem noNew_registry (pq : .pq ≤ fork)
    (step : processRegistryUpdates config state = .ok after) : NoNew state after := by
  obtain ⟨updated, _, pass, _, refill⟩ := processRegistryUpdates_ok_of_pq pq step
  refine NoNew.trans (m := updated) ?_ (noNew_refill refill)
  apply foldlM_ok_rel NoNew NoNew.refl (fun a b => a.trans b) _ pass
  intro s i t action
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at action
  obtain ⟨v, found, action⟩ := action
  split at action
  · -- An eligibility write: ordinary activity does not read the eligibility epoch.
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at action
    obtain ⟨eligibility, _, set⟩ := action
    exact NoNew.setAt (w := { v with activationEligibilityEpoch := eligibility })
      (getValidatorAt_eq_ok_iff.mp found) (fun _ _ => id) set
  split at action
  · obtain ⟨_, _, exited⟩ := bind_ok_iff.mp action
    exact noNew_exit (liftAccessor_ok.mp exited)
  split at action
  · rename_i eligible
    exact False.elim ((Nat.not_lt_of_ge pq)
      (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp eligible).1))
  · cases action; exact .refl _

/-! ## A PQ pending deposit -/

/-- Scheduling an entrant changes only its position.

There it is activated after the fixed epoch. -/
private theorem schedule_only {perEpoch amount forkEpoch : Gwei} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {path : PqDeposits.Admission}
    {epoch : Epoch}
    (booked : PqDeposits.schedule perEpoch s electra index amount path forkEpoch = .ok (t, epoch)) :
    t.slot = s.slot ∧ activityFixedEpoch s < epoch ∧
      (∀ p, p ≠ index.toNat → t.validators.data[p]? = s.validators.data[p]?) ∧
      ∀ w, t.validators.data[index.toNat]? = some w → w.activationEpoch = epoch := by
  unfold PqDeposits.schedule at booked
  obtain ⟨⟨mid, a⟩, moved, rest⟩ := bind_ok_iff.mp booked
  have after := moveToActiveValidator_after_fixed moved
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

/-- A replacement activates its entrant after the fixed epoch.

It writes only the eligibility epoch of the outgoing validator. -/
private theorem noNew_replaceSmallest {perEpoch amount forkEpoch : Gwei}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {path : PqDeposits.Admission} {won : Bool}
    (replaced : PqDeposits.replaceSmallest perEpoch s electra index amount path forkEpoch =
      .ok (t, won)) :
    NoNew s t := by
  cases won
  · unfold PqDeposits.replaceSmallest at replaced
    split at replaced
    · cases replaced; exact .refl _
    split at replaced
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at replaced
      obtain ⟨_, _, _, _, _, ⟨⟩⟩ := replaced
    · cases replaced; exact .refl _
  obtain ⟨old, i, mid, activation, _, chosen, _, scheduled, _, _, set⟩ :=
    PqDeposits.replaceSmallest_handover replaced
  obtain ⟨atOld, -, -⟩ := PqDeposits.replacementTarget_best chosen
  obtain ⟨slot, after, other, atIndex⟩ := schedule_only scheduled
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨slot, fun epoch le p active => ?_⟩
  simp only [isActiveAt, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set] at active
  by_cases atI : i = p
  · -- The outgoing validator keeps its epochs but the eligibility, which activity does not read.
    subst p
    simp only [↓reduceIte, Option.map_some, Option.getD_some] at active
    simpa [isActiveAt, atOld, isActiveValidator] using active
  · simp only [atI, ite_false] at active
    by_cases atEntrant : p = index.toNat
    · -- The entrant is activated after the fixed epoch.
      subst p
      cases h : mid.validators.data[index.toNat]? with
      | none => simp [h] at active
      | some w =>
        rw [h, Option.map_some, Option.getD_some,
          not_active_of_lt ((atIndex w h).symm ▸ UInt64.lt_of_le_of_lt le after)] at active
        cases active
    · rwa [isActiveAt, ← other p atEntrant]

/-- From PQ, a pending deposit makes no validator active up to the fixed epoch. -/
private theorem noNew_pendingDeposit {s t : BeaconState preset fork} {pq : .pq ≤ fork}
    {d : PendingDeposit} (run : applyPendingDepositPq config checks s pq d = .ok t) :
    NoNew s t := by
  unfold applyPendingDepositPq at run
  dsimp only at run
  split at run
  · -- A known key: a top-up, then possibly a return from the reserve.
    simp only [bind_ok_iff, liftAccessor_ok] at run
    obtain ⟨index, _, top⟩ := run
    unfold PqDeposits.applyTopUp at top
    obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp top
    have first : NoNew s credited :=
      .of_data (by obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp credit; rfl)
        (congrArg (·.data) (increaseBalance_validators credit))
    obtain ⟨v, found, rest⟩ := bind_ok_iff.mp rest
    dsimp only at rest
    split at rest
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨_, _, _, _, ⟨_, _⟩, replaced, rfl⟩ := rest
      exact first.trans (noNew_replaceSmallest replaced)
    · cases rest
      exact first
  · -- A new key.
    obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp run
    cases creates
    · cases rest; exact .refl _
    simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
    obtain ⟨index, indexOk, added, add, v, found, branch⟩ := rest
    have size := (getIndexForNewValidator_ok_iff.mp indexOk).2
    have pushed := addValidatorToRegistry_validators_eq_push add
    have addedSlot := addValidatorToRegistry_slot add
    have read := getValidator_eq_ok_iff.mp found
    rw [pushed, size, Array.getElem?_push_size] at read
    obtain rfl := Option.some.inj read
    -- The new validator joins at the end, with no activation epoch.
    have first : NoNew s added := by
      refine ⟨addedSlot, fun epoch _ p active => ?_⟩
      unfold isActiveAt at active
      rw [pushed, Array.getElem?_push] at active
      by_cases atEnd : p = s.validators.data.size
      · subst atEnd
        simp [not_active_of_far (v := getValidatorFromDeposit preset fork d.pubkey
          d.withdrawalCredentials d.amount) rfl] at active
      · simpa [atEnd, isActiveAt] using active
    have addedFixed : activityFixedEpoch added = activityFixedEpoch s :=
      activityFixedEpoch_eq_of_slot addedSlot
    -- An immediate exit writes the exit of the new validator, which still has no activation.
    have exitNew {u : BeaconState preset fork} (exit : (do
        let w ← liftAccessor (liftArith (addChecked (getCurrentEpoch s)
          config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
        liftAccessor (added.setValidator index
          { getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials d.amount with
            exitEpoch := getCurrentEpoch s, withdrawableEpoch := w })) = .ok u) :
        NoNew s u := by
      simp only [bind_ok_iff, liftAccessor_ok] at exit
      obtain ⟨_, _, set⟩ := exit
      rw [setValidator_eq_setValidatorAt] at set
      refine first.trans (NoNew.setAt (getValidator_eq_ok_iff.mp found) (fun epoch _ active => ?_)
        set)
      rw [not_active_of_far rfl] at active
      cases active
    split at branch
    · simp only [bind_ok_iff, liftAccessor_ok] at branch
      obtain ⟨_, _, ⟨scheduled, won⟩, replaced, finish⟩ := branch
      cases won
      · exact exitNew finish
      · cases finish
        -- Registering the PQ data writes only the registrations.
        exact (first.trans (noNew_replaceSmallest replaced)).trans (.of_data rfl rfl)
    · exact exitNew branch

/-! ## The epoch step, slots and blocks -/

private theorem noNew_epoch (pq : .pq ≤ fork)
    (step : processEpoch config checks state = .ok after) : NoNew state after := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) pq
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) pq
  have early : ¬ fork < .pq := Nat.not_lt_of_ge pq
  have late : ¬ fork < .hegota := Nat.not_lt_of_ge (Nat.le_trans (by decide) pq)
  apply (processEpoch_trace step).transport NoNew NoNew.refl (fun a b => a.trans b)
  intro k _ s t action
  have edge := EpochStage.action_cases.mp action
  cases k <;> simp only [EpochStage.Edge, pq, electra, altair, capella, gloas, fulu, early,
    late, and_false, ↓reduceDIte] at edge
  case justification =>
    exact .of_data (processJustificationAndFinalization_slot edge)
      (congrArg (·.data) (processJustificationAndFinalization_keeps edge).2.2.2.2.2.1)
  case inactivity => rw [processInactivityUpdates_frame edge]; exact .refl _
  case rewards => rw [processRewardsAndPenalties_frame edge]; exact .refl _
  case reserveRewards =>
    apply processReserveRewards_rel NoNew NoNew.refl (fun a b => a.trans b) _ edge
    intro _ _ _ _ inc
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
    exact .of_data rfl rfl
  case registry => exact noNew_registry pq edge
  case slashings => rw [processSlashings_frame edge]; exact .refl _
  case pendingDeposits =>
    simp only [processPendingDepositsAtFork, pq, ↓reduceDIte] at edge
    exact processPendingDeposits_of NoNew NoNew.refl (fun a b => a.trans b)
      (fun h => noNew_pendingDeposit h) (fun _ _ _ => NoNew.of_data rfl rfl) edge
  case pendingConsolidations =>
    exact .of_data (frame_processPendingConsolidations edge).slot
      (congrArg (·.data) (processPendingConsolidations_kept edge).1)
  case payments => rw [processBuilderPendingPayments_eq edge]; exact .refl _
  case effectiveBalances =>
    apply processEffectiveBalanceUpdates_induction (NoNew s) _ (NoNew.refl _) edge
    intro current i next prior update
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at update
    obtain ⟨v, found, _, _, effectiveBalance, _, set⟩ := update
    exact prior.trans (NoNew.setAt (w := { v with effectiveBalance })
      (getValidatorAt_eq_ok_iff.mp found) (fun _ _ => id) set)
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
  all_goals subst t; exact .refl _

/-- A slot raises no activity up to the fixed epoch of the state before it.

Before PQ it keeps activity there.

From PQ its epoch step writes an activation only after the fixed epoch.

Its other writes raise no activity. -/
theorem activityNotRaised_advanceSlot (computed : advanceSlot config checks state = .ok after) :
    ActivityNotRaised state after := by
  have later : getCurrentEpoch state ≤ getCurrentEpoch after := by
    rw [UInt64.le_iff_toNat_le, getCurrentEpoch_toNat, getCurrentEpoch_toNat,
      advanceSlot_slot computed]
    exact Nat.div_le_div_right (Nat.le_succ _)
  by_cases early : fork < .pq
  · exact .of_activeKept later (activeKept_advanceSlot_of_beforePq early computed)
  refine ⟨later, fun epoch fixed position active => ?_⟩
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨w, cached⟩ := processSlot_ok run.cachedOk
  obtain ⟨_, crossed⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
  · have kept := (noNew_epoch (Nat.le_of_not_lt early) crossed).2
    rw [cached] at kept
    exact kept epoch fixed position active
  · change isActiveAt run.epoched epoch position = true at active
    rwa [same, cached] at active

/-- Some count of slots raises no activity up to the fixed epoch of the state before them. -/
theorem activityNotRaised_advanceSlots :
    ∀ {count : Nat} {state after : BeaconState preset fork},
      advanceSlots config checks count state = .ok after → ActivityNotRaised state after
  | 0, state, after, computed => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ .refl state
  | count + 1, state, after, computed => by
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    exact (activityNotRaised_advanceSlot nextOk).trans (activityNotRaised_advanceSlots rest)

/-- Advancing to a later slot raises no activity up to the fixed epoch of the state before it. -/
theorem activityNotRaised_processSlots {slot : Slot}
    (computed : processSlots config checks state slot = .ok after) :
    ActivityNotRaised state after := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨-, -, advanced⟩ := computed
  exact activityNotRaised_advanceSlots advanced

/-- A block keeps activity up to the fixed epoch of the state before it, so it raises none. -/
theorem activityNotRaised_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after) :
    ActivityNotRaised state after := by
  have same : getCurrentEpoch after = getCurrentEpoch state := by
    simp only [getCurrentEpoch, (frame_processBlock computed).slot]
  exact .of_activeKept (same ▸ UInt64.le_refl _) (activeKept_processBlock computed)

end EthLib.Consensus
