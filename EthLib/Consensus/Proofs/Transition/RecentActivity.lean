module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.PqDeposits
import EthLib.Consensus.Proofs.Time
import Batteries.Data.UInt

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

private def Recent (s t : BeaconState preset fork) : Prop :=
  t.slot = s.slot ∧ ForkActiveAt (getCurrentEpoch s) s t

private theorem Recent.of_data (slot : after.slot = state.slot)
    (same : after.validators.data = state.validators.data) : Recent state after :=
  ⟨slot, fun _ => by simp only [isActiveAtFork, same]⟩

private theorem Recent.trans {mid : BeaconState preset fork}
    (a : Recent state mid) (b : Recent mid after) : Recent state after := by
  have eq : getCurrentEpoch mid = getCurrentEpoch state := congrArg (computeEpochAtSlot preset) a.1
  exact ⟨b.1.trans a.1, fun i => (eq ▸ b.2 i).trans (a.2 i)⟩

private theorem Recent.setAt {i : Nat} {v w : Validator}
    (read : state.validators.data[i]? = some v)
    (activity : isActiveValidatorAtFork fork w (getCurrentEpoch state) =
      isActiveValidatorAtFork fork v (getCurrentEpoch state))
    (set : state.setValidatorAt i w = .ok after) : Recent state after := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  refine ⟨rfl, fun j => ?_⟩
  by_cases same : i = j
  · subst j
    simpa [isActiveAtFork, BeaconState.putValidator, Array.getElem?_set, read] using activity
  · simp [isActiveAtFork, BeaconState.putValidator, same]

private theorem recent_move {churn amount : Gwei} {marker booked : Epoch} {idx : ValidatorIndex}
    {electra : .pectra ≤ fork} {v : Validator} (pq : .pq ≤ fork)
    (read : state.validators.data[idx.toNat]? = some v)
    (eligible : PqDeposits.refillCandidate marker state v = true)
    (moved : PqDeposits.moveToActiveValidator churn state electra idx amount marker =
      .ok (after, booked)) : Recent state after := by
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, liftArith, mapError_ok_iff, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at moved
  obtain ⟨first, firstOk, ⟨e, left⟩, queue, old, found, _, set, rfl, rfl⟩ := moved
  have found' := getValidator_eq_ok_iff.mp found
  change state.validators.data[idx.toNat]? = some old at found'
  cases Option.some.inj (read.symm.trans found')
  have firstValue := (computeActivationExitEpoch_ok_iff.mp firstOk).2
  have later := (churnQueue_spend queue).1
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_max] at later
  have future : ¬ e ≤ getCurrentEpoch state := by rw [UInt64.le_iff_toNat_le]; omega
  have oldInactive : isActiveValidatorAtFork fork v (getCurrentEpoch state) = false := by
    unfold PqDeposits.refillCandidate at eligible
    split at eligible
    · rename_i replaced
      have handed := (Bool.and_eq_true_iff.mp eligible).2
      simp only [decide_eq_true_eq] at handed
      simp only [PqDeposits.replaced, decide_eq_true_eq] at replaced
      simp [isActiveValidatorAtFork, pq, replaced, UInt64.le_of_lt handed]
    · simp only [isRefillCandidate] at eligible
      split at eligible
      · contradiction
      simp only [isEligibleForActivation, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at eligible
      have notFar : ¬ FAR_FUTURE_EPOCH ≤ getCurrentEpoch state := by
        rw [UInt64.le_iff_toNat_le]; change ¬ 2^64-1 ≤ _; have := first.toNat_lt; omega
      simp [isActiveValidatorAtFork, pq, isActiveValidator, eligible.1.2, notFar]
  rw [setValidator_eq_setValidatorAt] at set
  apply Recent.setAt (set := set) (by exact read)
  change isActiveValidatorAtFork fork _ (getCurrentEpoch state) =
    isActiveValidatorAtFork fork v (getCurrentEpoch state)
  rw [oldInactive]
  simp [isActiveValidatorAtFork, isActiveValidator, pq, future]

private theorem recent_refill {churn : Gwei} {electra : .pectra ≤ fork} (pq : .pq ≤ fork)
    (filled : PqDeposits.refill config churn state electra = .ok after) : Recent state after := by
  unfold PqDeposits.refill at filled
  split at filled
  · cases filled; exact .of_data rfl rfl
  apply foldlM_ok_invariant_of_visits (Recent state) _ (Recent.of_data rfl rfl) filled
  intro s entry next visit kept step
  obtain ⟨v, i⟩ := entry
  obtain ⟨read, eligible⟩ := PqDeposits.refill_candidate_at_visit config visit
  simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨idx, converted, ⟨_, _⟩, moved, rfl⟩ := step
  exact kept.trans (recent_move pq (by rwa [(ofNatChecked_ok_iff.mp converted).2]) eligible moved)

private theorem recent_exit {idx : ValidatorIndex}
    (step : initiateValidatorExit config state idx = .ok after) : Recent state after := by
  obtain ⟨v, found, ⟨_, rfl⟩ | ⟨far, queued, exitEpoch, withdrawable, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok step
  · exact .of_data rfl rfl
  have later := exitQueue_lt_removed queue
  obtain ⟨_, _, queuedEq⟩ := exitQueue_eq queue
  have first : Recent state queued := by rw [queuedEq]; exact .of_data rfl rfl
  have read : getValidator queued idx = .ok v := by rw [queuedEq]; exact found
  rw [setValidator_eq_setValidatorAt] at set
  refine first.trans (Recent.setAt (getValidator_eq_ok_iff.mp read) ?_ set)
  have epoch : getCurrentEpoch queued = getCurrentEpoch state := congrArg (computeEpochAtSlot preset) first.1
  have ordinary := isActiveValidator_eq_of_exit (old := v) (validator := { v with exitEpoch, withdrawableEpoch := withdrawable })
    rfl far (activityFixedEpoch_lt_of_toNat_lt later) (getCurrentEpoch_le_activityFixedEpoch state)
  rw [epoch]
  unfold isActiveValidatorAtFork
  split <;> simp only [ordinary]

private theorem recent_registry (pq : .pq ≤ fork)
    (step : processRegistryUpdates config state = .ok after) : Recent state after := by
  obtain ⟨updated, _, pass, _, refill⟩ := processRegistryUpdates_ok_of_pq pq step
  refine Recent.trans (mid := updated) ?_ (recent_refill pq refill)
  apply foldlM_ok_rel Recent (fun _ => Recent.of_data rfl rfl) (fun a b => a.trans b) _ pass
  intro s i t action
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at action
  obtain ⟨v, found, action⟩ := action
  split at action
  · rename_i eligible
    simp only [isEligibleForActivationQueue, Bool.and_eq_true, beq_iff_eq] at eligible
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at action
    obtain ⟨next, added, set⟩ := action
    refine Recent.setAt (getValidatorAt_eq_ok_iff.mp found) ?_ set
    have future : next.toNat = (getCurrentEpoch s).toNat + 1 := (addChecked_ok_iff.mp added).2
    have nextLate : ¬ next ≤ getCurrentEpoch s := by rw [UInt64.le_iff_toNat_le]; omega
    have farLate : ¬ FAR_FUTURE_EPOCH ≤ getCurrentEpoch s := by
      rw [UInt64.le_iff_toNat_le]; change ¬ 2^64-1 ≤ _; have := next.toNat_lt; omega
    simp [isActiveValidatorAtFork, pq, eligible.1, nextLate, farLate, isActiveValidator]
  split at action
  · obtain ⟨_, _, exited⟩ := bind_ok_iff.mp action
    exact recent_exit (liftAccessor_ok.mp exited)
  split at action
  · rename_i eligible
    exact False.elim ((Nat.not_lt_of_ge pq) (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp eligible).1))
  · cases action; exact .of_data rfl rfl

private theorem recent_epoch (pq : .pq ≤ fork)
    (deposit : ∀ {s t : BeaconState preset fork} {d}, applyPendingDepositPq config checks s pq d = .ok t →
      t.slot = s.slot ∧ ForkActiveAt (getCurrentEpoch s) s t)
    (step : processEpoch config checks state = .ok after) : Recent state after := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) pq
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) pq
  have early : ¬ fork < .pq := Nat.not_lt_of_ge pq
  have late : ¬ fork < .hegota := Nat.not_lt_of_ge (Nat.le_trans (by decide) pq)
  apply (processEpoch_trace step).transport Recent (fun _ => Recent.of_data rfl rfl) (fun a b => a.trans b)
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
    apply processReserveRewards_rel Recent (fun _ => Recent.of_data rfl rfl) (fun a b => a.trans b) _ edge
    intro _ _ _ _ inc
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
    exact .of_data rfl rfl
  case registry => exact recent_registry pq edge
  case slashings => rw [processSlashings_frame edge]; exact .of_data rfl rfl
  case pendingDeposits =>
    simp only [processPendingDepositsAtFork, pq, ↓reduceDIte] at edge
    exact processPendingDeposits_of Recent (fun _ => Recent.of_data rfl rfl) (fun a b => a.trans b)
      (fun h => deposit h) (fun _ _ _ => Recent.of_data rfl rfl) edge
  case pendingConsolidations =>
    exact .of_data (frame_processPendingConsolidations edge).slot
      (congrArg (·.data) (processPendingConsolidations_kept edge).1)
  case payments => rw [processBuilderPendingPayments_eq edge]; exact .of_data rfl rfl
  case effectiveBalances =>
    apply processEffectiveBalanceUpdates_induction (Recent s) _ (Recent.of_data rfl rfl) edge
    intro current i next prior update
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at update
    obtain ⟨v, found, _, _, effectiveBalance, _, set⟩ := update
    exact prior.trans (Recent.setAt (w := { v with effectiveBalance })
      (getValidatorAt_eq_ok_iff.mp found) rfl set)
  case slashingsReset => obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge; exact .of_data rfl rfl
  case randaoReset => obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge; exact .of_data rfl rfl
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

/-- At an epoch boundary, the only epoch in the shared recent interval is the one just ended. -/
private theorem forkActiveAt_advanceSlot_of_epoch
    (epochStep : ∀ {s t : BeaconState preset fork}, .pq ≤ fork →
      processEpoch config checks s = .ok t → ForkActiveAt (getCurrentEpoch s) s t)
    (computed : advanceSlot config checks state = .ok after) {epoch : Epoch}
    (low : getPreviousEpoch after ≤ epoch) (high : epoch ≤ getCurrentEpoch state) :
    ForkActiveAt epoch state after := by
  by_cases early : fork < .pq
  · exact (activeKept_advanceSlot_of_beforePq early computed).toForkActiveKept early early epoch
      (UInt64.le_trans high (getCurrentEpoch_le_activityFixedEpoch state))
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨w, cached⟩ := processSlot_ok run.cachedOk
  obtain ⟨boundary, crossed⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
  · have step := nextSlot_epoch_of_boundary run.next_toNat boundary
    have lower := UInt64.le_iff_toNat_le.mp low
    rw [getPreviousEpoch_toNat, getCurrentEpoch_toNat] at lower
    change run.next.toNat / preset.SLOTS_PER_EPOCH.toNat - 1 ≤ epoch.toNat at lower
    rw [step, Nat.add_sub_cancel] at lower
    have eq : epoch = getCurrentEpoch state := UInt64.toNat_inj.mp <| Nat.le_antisymm
      (UInt64.le_iff_toNat_le.mp high) (by rwa [getCurrentEpoch_toNat])
    subst epoch
    have kept := epochStep (Nat.le_of_not_lt early) crossed
    rw [cached] at kept
    exact kept
  · intro i
    change isActiveAtFork run.epoched epoch i = _
    rw [same, cached]
    rfl

/-- A slot keeps recent fork activity if applying one PQ pending deposit preserves current activity. -/
theorem forkActiveAt_advanceSlot_of_pendingDeposit
    (deposit : ∀ (pq : .pq ≤ fork) {s t : BeaconState preset fork} {d},
      applyPendingDepositPq config checks s pq d = .ok t →
        t.slot = s.slot ∧ ForkActiveAt (getCurrentEpoch s) s t)
    (computed : advanceSlot config checks state = .ok after) {epoch : Epoch}
    (low : getPreviousEpoch after ≤ epoch) (high : epoch ≤ getCurrentEpoch state) :
    ForkActiveAt epoch state after :=
  forkActiveAt_advanceSlot_of_epoch (fun pq step => (recent_epoch pq (deposit pq) step).2)
    computed low high

end EthLib.Consensus
