module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.PendingDepositActivity
import EthLib.Consensus.Proofs.Transition.PqDeposits
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.Operations
import Batteries.Data.UInt

/-!
# Active validator membership at the previous epoch of a slot step

A slot step keeps active index membership at the previous epoch of the state before it.

At genesis that epoch is the current epoch, since the previous epoch saturates at zero.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-! ## The epochs that a boundary step keeps -/

/-- An epoch at the current epoch or just before it: every earlier epoch is at most it. -/
private def Near (epoch current : Epoch) : Prop :=
  epoch ≤ current ∧ ∀ x : Epoch, x < current → x ≤ epoch

/-- The slot stays, and near the current epoch membership at the epoch stays at each position. -/
private def Kept (epoch : Epoch) (s t : BeaconState preset fork) : Prop :=
  t.slot = s.slot ∧ (Near epoch (getCurrentEpoch s) → ForkActiveAt epoch s t)

private theorem Kept.of_data {epoch : Epoch} {s t : BeaconState preset fork}
    (slot : t.slot = s.slot) (same : t.validators.data = s.validators.data) : Kept epoch s t :=
  ⟨slot, fun _ _ => by simp only [isActiveAtFork, same]⟩

private theorem Kept.trans {epoch : Epoch} {s m t : BeaconState preset fork}
    (a : Kept epoch s m) (b : Kept epoch m t) : Kept epoch s t := by
  have eq : getCurrentEpoch m = getCurrentEpoch s := congrArg (computeEpochAtSlot preset) a.1
  refine ⟨b.1.trans a.1, fun near i => ?_⟩
  exact (b.2 (eq ▸ near) i).trans (a.2 near i)

private theorem Kept.setAt {epoch : Epoch} {i : Nat} {v w : Validator}
    {s t : BeaconState preset fork} (read : s.validators.data[i]? = some v)
    (activity : Near epoch (getCurrentEpoch s) →
      isActiveValidatorAtFork fork w epoch = isActiveValidatorAtFork fork v epoch)
    (set : s.setValidatorAt i w = .ok t) : Kept epoch s t := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  refine ⟨rfl, fun near j => ?_⟩
  by_cases same : i = j
  · subst j
    simpa [isActiveAtFork, BeaconState.putValidator, Array.getElem?_set, read] using
      activity near
  · simp [isActiveAtFork, BeaconState.putValidator, same]

/-- A validator activated after an epoch is not active at it. -/
private theorem inactive_of_lt {v : Validator} {epoch : Epoch}
    (later : epoch < v.activationEpoch) : isActiveValidatorAtFork fork v epoch = false := by
  have inactive : isActiveValidator v epoch = false := by
    simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact .inl (UInt64.not_le.mpr later)
  unfold isActiveValidatorAtFork
  split <;> simp [inactive]

/-- A validator with no activation epoch is not active, at any epoch. -/
private theorem inactive_of_far {v : Validator} {epoch : Epoch}
    (far : v.activationEpoch = FAR_FUTURE_EPOCH) :
    isActiveValidatorAtFork fork v epoch = false := by
  have inactive : isActiveValidator v epoch = false := by
    have bound : v.exitEpoch.toNat < 2 ^ 64 := v.exitEpoch.toNat_lt
    simp only [isActiveValidator, far, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases le : FAR_FUTURE_EPOCH ≤ epoch
    · right
      intro lt
      have h1 := UInt64.le_iff_toNat_le.mp le
      have h2 := UInt64.lt_iff_toNat_lt.mp lt
      change 18446744073709551615 ≤ _ at h1
      omega
    · exact .inl le
  unfold isActiveValidatorAtFork
  split <;> simp [inactive]

/-- From PQ a refill candidate is not active near the current epoch.

A replaced candidate handed over before the current epoch, so at or before the near epoch. -/
private theorem inactive_of_candidate (pq : .pq ≤ fork) {forkEpoch epoch : Epoch}
    {s : BeaconState preset fork} {v : Validator}
    (near : Near epoch (getCurrentEpoch s))
    (candidate : PqDeposits.refillCandidate forkEpoch s v = true) :
    isActiveValidatorAtFork fork v epoch = false := by
  unfold PqDeposits.refillCandidate at candidate
  split at candidate
  · rename_i old
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at candidate
    simp only [PqDeposits.replaced, decide_eq_true_eq] at old
    simp [isActiveValidatorAtFork, pq, old, near.2 _ candidate.2]
  · simp only [isRefillCandidate, isEligibleForActivation, bne_iff_ne, ne_eq] at candidate
    split at candidate
    · cases candidate
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at candidate
      exact inactive_of_far candidate.1.2

/-- The activation epoch that a booking assigns is after the current epoch. -/
private theorem moveToActiveValidator_after {perEpoch amount forkEpoch : Gwei}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {epoch : Epoch}
    (moved : PqDeposits.moveToActiveValidator perEpoch s electra index amount forkEpoch =
      .ok (t, epoch)) :
    getCurrentEpoch s < epoch := by
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, liftArith, mapError_ok_iff, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at moved
  obtain ⟨first, firstOk, ⟨atEpoch, left⟩, queued, _, _, _, _, rfl, rfl⟩ := moved
  have firstValue := (computeActivationExitEpoch_ok_iff.mp firstOk).2
  have later := (churnQueue_spend queued).1
  change getCurrentEpoch s < atEpoch
  rw [UInt64.lt_iff_toNat_lt]
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_max] at later
  omega

/-! ## The stages of the epoch step -/

private theorem kept_move {churn amount : Gwei} {marker booked : Epoch} {idx : ValidatorIndex}
    {electra : .pectra ≤ fork} {v : Validator} {epoch : Epoch} (pq : .pq ≤ fork)
    (read : state.validators.data[idx.toNat]? = some v)
    (eligible : PqDeposits.refillCandidate marker state v = true)
    (moved : PqDeposits.moveToActiveValidator churn state electra idx amount marker =
      .ok (after, booked)) : Kept epoch state after := by
  have later := moveToActiveValidator_after moved
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, liftArith, mapError_ok_iff, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at moved
  obtain ⟨first, firstOk, ⟨e, left⟩, queue, old, found, _, set, rfl, rfl⟩ := moved
  have found' := getValidator_eq_ok_iff.mp found
  change state.validators.data[idx.toNat]? = some old at found'
  cases Option.some.inj (read.symm.trans found')
  rw [setValidator_eq_setValidatorAt] at set
  apply Kept.setAt (set := set) (by exact read)
  intro near
  have entered : epoch < e := UInt64.lt_of_le_of_lt near.1 later
  rw [inactive_of_candidate pq near eligible]
  exact inactive_of_lt entered

private theorem kept_refill {churn : Gwei} {electra : .pectra ≤ fork} {epoch : Epoch}
    (pq : .pq ≤ fork) (filled : PqDeposits.refill config churn state electra = .ok after) :
    Kept epoch state after := by
  unfold PqDeposits.refill at filled
  split at filled
  · cases filled; exact .of_data rfl rfl
  apply foldlM_ok_invariant_of_visits (Kept epoch state) _ (Kept.of_data rfl rfl) filled
  intro s entry next visit kept step
  obtain ⟨v, i⟩ := entry
  obtain ⟨read, eligible⟩ := PqDeposits.refill_candidate_at_visit config visit
  simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨idx, converted, ⟨_, _⟩, moved, rfl⟩ := step
  exact kept.trans (kept_move pq (by rwa [(ofNatChecked_ok_iff.mp converted).2]) eligible moved)

private theorem kept_exit {idx : ValidatorIndex} {epoch : Epoch}
    (step : initiateValidatorExit config state idx = .ok after) : Kept epoch state after := by
  obtain ⟨v, found, ⟨_, rfl⟩ | ⟨far, queued, exitEpoch, withdrawable, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok step
  · exact .of_data rfl rfl
  have later := exitQueue_lt_removed queue
  obtain ⟨_, _, queuedEq⟩ := exitQueue_eq queue
  have first : Kept epoch state queued := by rw [queuedEq]; exact .of_data rfl rfl
  have read : getValidator queued idx = .ok v := by rw [queuedEq]; exact found
  rw [setValidator_eq_setValidatorAt] at set
  refine first.trans (Kept.setAt (getValidator_eq_ok_iff.mp read) (fun near => ?_) set)
  have epochEq : getCurrentEpoch queued = getCurrentEpoch state :=
    congrArg (computeEpochAtSlot preset) first.1
  rw [epochEq] at near
  have ordinary := isActiveValidator_eq_of_exit (old := v) (epoch := epoch)
    (validator := { v with exitEpoch, withdrawableEpoch := withdrawable })
    rfl far (activityFixedEpoch_lt_of_toNat_lt later)
    (UInt64.le_trans near.1 (getCurrentEpoch_le_activityFixedEpoch state))
  unfold isActiveValidatorAtFork
  split <;> simp only [ordinary]

private theorem kept_registry {epoch : Epoch} (pq : .pq ≤ fork)
    (step : processRegistryUpdates config state = .ok after) : Kept epoch state after := by
  obtain ⟨updated, _, pass, _, refill⟩ := processRegistryUpdates_ok_of_pq pq step
  refine Kept.trans (m := updated) ?_ (kept_refill pq refill)
  apply foldlM_ok_rel (Kept epoch) (fun _ => Kept.of_data rfl rfl) (fun a b => a.trans b) _ pass
  intro s i t action
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at action
  obtain ⟨v, found, action⟩ := action
  split at action
  · rename_i eligible
    simp only [isEligibleForActivationQueue, Bool.and_eq_true, beq_iff_eq] at eligible
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at action
    obtain ⟨next, added, set⟩ := action
    refine Kept.setAt (getValidatorAt_eq_ok_iff.mp found) (fun near => ?_) set
    -- The eligibility epoch moves from the far future to the next epoch, both after `epoch`.
    have future : next.toNat = (getCurrentEpoch s).toNat + 1 := (addChecked_ok_iff.mp added).2
    have upper := UInt64.le_iff_toNat_le.mp near.1
    have nextLate : ¬ next ≤ epoch := by rw [UInt64.le_iff_toNat_le]; omega
    have farLate : ¬ FAR_FUTURE_EPOCH ≤ epoch := by
      rw [UInt64.le_iff_toNat_le]; change ¬ 2^64-1 ≤ _; have := next.toNat_lt; omega
    simp [isActiveValidatorAtFork, pq, eligible.1, nextLate, farLate, isActiveValidator]
  split at action
  · obtain ⟨_, _, exited⟩ := bind_ok_iff.mp action
    exact kept_exit (liftAccessor_ok.mp exited)
  split at action
  · rename_i eligible
    exact False.elim ((Nat.not_lt_of_ge pq)
      (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp eligible).1))
  · cases action; exact .of_data rfl rfl

/-! ## A PQ pending deposit -/

/-- Scheduling an entrant changes only its position, where it is activated after the epoch. -/
private theorem schedule_only {perEpoch amount forkEpoch : Gwei} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {path : PqDeposits.Admission}
    {epoch : Epoch}
    (booked : PqDeposits.schedule perEpoch s electra index amount path forkEpoch = .ok (t, epoch)) :
    t.slot = s.slot ∧ getCurrentEpoch s < epoch ∧
      (∀ p, p ≠ index.toNat → t.validators.data[p]? = s.validators.data[p]?) ∧
      ∀ w, t.validators.data[index.toNat]? = some w → w.activationEpoch = epoch := by
  unfold PqDeposits.schedule at booked
  obtain ⟨⟨mid, a⟩, moved, rest⟩ := bind_ok_iff.mp booked
  have after := moveToActiveValidator_after moved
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

/-- From PQ, a replacement keeps activity near the current epoch when the entrant is not active.

The outgoing validator gets a handover at the booked epoch, after the current epoch. -/
private theorem kept_replaceSmallest (pq : .pq ≤ fork) {perEpoch amount forkEpoch : Gwei}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {path : PqDeposits.Admission} {won : Bool} {v : Validator} {epoch : Epoch}
    (found : getValidator s index = .ok v)
    (current : isActiveValidatorAtFork fork v (getCurrentEpoch s) = false)
    (inactive : Near epoch (getCurrentEpoch s) → isActiveValidatorAtFork fork v epoch = false)
    (replaced : PqDeposits.replaceSmallest perEpoch s electra index amount path forkEpoch =
      .ok (t, won)) :
    Kept epoch s t := by
  cases won
  · unfold PqDeposits.replaceSmallest at replaced
    split at replaced
    · cases replaced; exact .of_data rfl rfl
    split at replaced
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at replaced
      obtain ⟨_, _, _, _, _, ⟨⟩⟩ := replaced
    · cases replaced; exact .of_data rfl rfl
  obtain ⟨old, i, mid, activation, _, chosen, _, scheduled, _, _, set⟩ :=
    PqDeposits.replaceSmallest_handover replaced
  obtain ⟨atOld, eligible, _⟩ := PqDeposits.replacementTarget_best chosen
  obtain ⟨slot, after, other, atIndex⟩ := schedule_only scheduled
  have read := getValidator_eq_ok_iff.mp found
  have oldActive : isActiveValidatorAtFork fork old (getCurrentEpoch s) = true := by
    simp only [PqDeposits.replaceable, PqDeposits.active, Bool.and_eq_true] at eligible
    simpa [isActiveValidatorAtFork, pq, PqDeposits.replaced] using eligible.1.1
  -- The outgoing validator is active, so it is not the entrant.
  have distinct : i ≠ index.toNat := by
    rintro rfl
    rw [read] at atOld
    cases atOld
    rw [oldActive] at current
    cases current
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨slot, fun near p => ?_⟩
  simp only [isActiveAtFork, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set]
  by_cases atI : i = p
  · -- The outgoing validator was not replaced, and its handover comes after the epoch.
    subst p
    have notReplaced : ¬ old.activationEpoch < old.activationEligibilityEpoch := by
      simp only [PqDeposits.replaceable, Bool.and_eq_true, Bool.not_eq_true'] at eligible
      simpa [PqDeposits.replaced] using eligible.2
    have late : ¬ activation ≤ epoch := UInt64.not_le.mpr (UInt64.lt_of_le_of_lt near.1 after)
    have kept : isActiveValidatorAtFork fork { old with activationEligibilityEpoch := activation }
        epoch = isActiveValidatorAtFork fork old epoch := by
      simp [isActiveValidatorAtFork, pq, late, notReplaced, isActiveValidator]
    simp [atOld, kept]
  · simp only [atI, ite_false]
    by_cases atEntrant : p = index.toNat
    · -- The entrant is activated after the epoch, and was not active at it before.
      subst p
      rw [read]
      have entered := UInt64.lt_of_le_of_lt near.1 after
      cases h : mid.validators.data[index.toNat]? with
      | none => simp [inactive near]
      | some w => simp [inactive_of_lt ((atIndex w h).symm ▸ entered), inactive near]
    · rw [other p atEntrant]

/-- From PQ, a pending deposit keeps the slot and activity near the current epoch. -/
private theorem kept_pendingDeposit {s t : BeaconState preset fork} {pq : .pq ≤ fork}
    {d : PendingDeposit} {epoch : Epoch}
    (run : applyPendingDepositPq config checks s pq d = .ok t) : Kept epoch s t := by
  unfold applyPendingDepositPq at run
  dsimp only at run
  split at run
  · -- A known key: a top-up, then possibly a return from the reserve.
    simp only [bind_ok_iff, liftAccessor_ok] at run
    obtain ⟨index, _, top⟩ := run
    unfold PqDeposits.applyTopUp at top
    obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp top
    have first : Kept epoch s credited :=
      .of_data (by obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp credit; rfl)
        (congrArg (·.data) (increaseBalance_validators credit))
    obtain ⟨v, found, rest⟩ := bind_ok_iff.mp rest
    dsimp only at rest
    split at rest
    · rename_i candidate
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨_, _, _, _, ⟨_, _⟩, replaced, rfl⟩ := rest
      have eligible : PqDeposits.refillCandidate config.PQ_FORK_EPOCH credited v = true := by
        simpa using candidate
      -- The candidate is not active, at the current epoch or near it.
      exact first.trans (kept_replaceSmallest pq found
        (inactive_of_candidate pq ⟨UInt64.le_refl _, fun _ lt => UInt64.le_of_lt lt⟩ eligible)
        (fun near => inactive_of_candidate pq near eligible) replaced)
    · cases rest
      exact first
  · -- A new key.
    obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp run
    cases creates
    · cases rest; exact .of_data rfl rfl
    simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
    obtain ⟨index, indexOk, added, add, v, found, branch⟩ := rest
    have size := (getIndexForNewValidator_ok_iff.mp indexOk).2
    have pushed := addValidatorToRegistry_validators_eq_push add
    have addedSlot := addValidatorToRegistry_slot add
    have read := getValidator_eq_ok_iff.mp found
    rw [pushed, size, Array.getElem?_push_size] at read
    obtain rfl := Option.some.inj read
    have newInactive {e : Epoch} := inactive_of_far (fork := fork) (epoch := e)
      (v := getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials d.amount) rfl
    -- The new validator joins at the end, where no validator was, and it is not active.
    have first : Kept epoch s added := by
      refine ⟨addedSlot, fun _ p => ?_⟩
      unfold isActiveAtFork
      rw [pushed, Array.getElem?_push]
      by_cases atEnd : p = s.validators.data.size
      · subst atEnd
        simp [newInactive]
      · simp [atEnd]
    -- An immediate exit writes the exit of the new validator, which is still not active.
    have exitKept {u : BeaconState preset fork} (exit : (do
        let w ← liftAccessor (liftArith (addChecked (getCurrentEpoch s)
          config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
        liftAccessor (added.setValidator index
          { getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials d.amount with
            exitEpoch := getCurrentEpoch s, withdrawableEpoch := w })) = .ok u) :
        Kept epoch s u := by
      simp only [bind_ok_iff, liftAccessor_ok] at exit
      obtain ⟨_, _, set⟩ := exit
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      refine first.trans ⟨rfl, fun _ p => ?_⟩
      simp only [isActiveAtFork, BeaconState.putValidator,
        Serialization.Ssz.RootedForkList.data_set, Array.getElem?_set]
      by_cases atIndex : index.toNat = p
      · subst atIndex
        rw [pushed, size, Array.getElem?_push_size]
        simp [newInactive, inactive_of_far (fork := fork) (epoch := epoch)
          (v := { getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials d.amount with
            exitEpoch := getCurrentEpoch s, withdrawableEpoch := ‹_› }) rfl]
      · simp [atIndex]
    split at branch
    · simp only [bind_ok_iff, liftAccessor_ok] at branch
      obtain ⟨_, _, ⟨scheduled, won⟩, replaced, finish⟩ := branch
      have second := kept_replaceSmallest (epoch := epoch) pq found newInactive
        (fun _ => newInactive) replaced
      cases won
      · exact exitKept finish
      · cases finish
        -- Registering the PQ data writes only the registrations.
        exact (first.trans second).trans (.of_data rfl rfl)
    · exact exitKept branch

/-! ## The epoch step and the slot step -/

private theorem kept_epoch {epoch : Epoch} (pq : .pq ≤ fork)
    (step : processEpoch config checks state = .ok after) : Kept epoch state after := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) pq
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) pq
  have early : ¬ fork < .pq := Nat.not_lt_of_ge pq
  have late : ¬ fork < .hegota := Nat.not_lt_of_ge (Nat.le_trans (by decide) pq)
  apply (processEpoch_trace step).transport (Kept epoch) (fun _ => Kept.of_data rfl rfl)
    (fun a b => a.trans b)
  intro k _ s t action
  have edge := EpochStage.action_cases.mp action
  cases k <;> simp only [EpochStage.Edge, pq, electra, altair, capella, gloas, fulu, early,
    late, and_false, ↓reduceDIte] at edge
  case justification =>
    exact .of_data (processJustificationAndFinalization_slot edge)
      (congrArg (·.data) (processJustificationAndFinalization_keeps edge).2.2.2.2.2.1)
  case inactivity => rw [processInactivityUpdates_frame edge]; exact .of_data rfl rfl
  case rewards => rw [processRewardsAndPenalties_frame edge]; exact .of_data rfl rfl
  case reserveRewards =>
    apply processReserveRewards_rel (Kept epoch) (fun _ => Kept.of_data rfl rfl)
      (fun a b => a.trans b) _ edge
    intro _ _ _ _ inc
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
    exact .of_data rfl rfl
  case registry => exact kept_registry pq edge
  case slashings => rw [processSlashings_frame edge]; exact .of_data rfl rfl
  case pendingDeposits =>
    simp only [processPendingDepositsAtFork, pq, ↓reduceDIte] at edge
    exact processPendingDeposits_of (Kept epoch) (fun _ => Kept.of_data rfl rfl)
      (fun a b => a.trans b) (fun h => kept_pendingDeposit h)
      (fun _ _ _ => Kept.of_data rfl rfl) edge
  case pendingConsolidations =>
    exact .of_data (frame_processPendingConsolidations edge).slot
      (congrArg (·.data) (processPendingConsolidations_kept edge).1)
  case payments => rw [processBuilderPendingPayments_eq edge]; exact .of_data rfl rfl
  case effectiveBalances =>
    apply processEffectiveBalanceUpdates_induction (Kept epoch s) _ (Kept.of_data rfl rfl) edge
    intro current i next prior update
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at update
    obtain ⟨v, found, _, _, effectiveBalance, _, set⟩ := update
    exact prior.trans (Kept.setAt (w := { v with effectiveBalance })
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

/-- The previous epoch of a state is near its current epoch. -/
private theorem near_getPreviousEpoch (s : BeaconState preset fork) :
    Near (getPreviousEpoch s) (getCurrentEpoch s) := by
  have prev := getPreviousEpoch_toNat s
  refine ⟨?_, fun x lt => ?_⟩
  · rw [UInt64.le_iff_toNat_le, prev]; omega
  · rw [UInt64.lt_iff_toNat_lt] at lt
    rw [UInt64.le_iff_toNat_le, prev]; omega

/-- At every fork, a slot step keeps active index membership at the previous epoch of the state.

At genesis that epoch saturates at zero, the current epoch.

From PQ, a signer replaced with a handover before the current epoch is already inactive there. -/
theorem forkActiveAt_getPreviousEpoch_advanceSlot
    (computed : advanceSlot config checks state = .ok after) :
    ForkActiveAt (getPreviousEpoch state) state after := by
  by_cases early : fork < .pq
  · exact (activeKept_advanceSlot_of_beforePq early computed).toForkActiveKept early early _
      (UInt64.le_trans (near_getPreviousEpoch state).1
        (getCurrentEpoch_le_activityFixedEpoch state))
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨w, cached⟩ := processSlot_ok run.cachedOk
  obtain ⟨_, crossed⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
  · have kept := (kept_epoch (epoch := getPreviousEpoch state) (Nat.le_of_not_lt early)
      crossed).2
    rw [cached] at kept
    exact kept (near_getPreviousEpoch state)
  · intro i
    change isActiveAtFork run.epoched _ i = _
    rw [same, cached]
    rfl

end EthLib.Consensus
