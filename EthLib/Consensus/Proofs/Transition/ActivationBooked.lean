module

public import EthLib.Consensus.Proofs.Transition.EligibilityAssigned
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.Block
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.BuilderPayments
-- The epoch proof reads `earliestLe_eq` and `moveToActiveValidator_booked`, private there.
import all EthLib.Consensus.Proofs.Transition.EligibilityAssigned
import Batteries.Data.UInt

/-!
# Proofs: a PQ epoch keeps each assigned activation epoch, given a queue end below FAR

From PQ an epoch writes an assigned activation epoch only by a booking of the consolidation queue.

The booking is the end of the queue after it, and the end of the queue never moves back.

So when the end of the queue after the epoch is below `FAR_FUTURE_EPOCH`, no activation is unset.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- At each old index, an assigned activation epoch stays assigned.

Validators that the second state appends are not constrained. -/
def ActivationKept {post : Base.Fork} (s : BeaconState preset fork)
    (t : BeaconState preset post) : Prop :=
  ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
    v.activationEpoch ≠ FAR_FUTURE_EPOCH →
    ∃ w, t.validators.data[i]? = some w ∧ w.activationEpoch ≠ FAR_FUTURE_EPOCH

namespace ActivationKept

theorem refl (s : BeaconState preset fork) : ActivationKept s s :=
  fun _ v read held => ⟨v, read, held⟩

theorem trans {middle last : Base.Fork} {s : BeaconState preset fork}
    {m : BeaconState preset middle} {t : BeaconState preset last}
    (one : ActivationKept s m) (two : ActivationKept m t) : ActivationKept s t := by
  intro i v read held
  obtain ⟨w, mid, kept⟩ := one i v read held
  exact two i w mid kept

theorem of_data {post : Base.Fork} {s : BeaconState preset fork} {t : BeaconState preset post}
    (same : t.validators.data = s.validators.data) : ActivationKept s t :=
  fun _ v read held => ⟨v, same ▸ read, held⟩

/-- A write of one position that keeps an assigned activation there keeps the relation. -/
theorem setValidatorAt {s t : BeaconState preset fork} {position : Nat} {old w : Validator}
    (found : s.validators.data[position]? = some old)
    (set : s.setValidatorAt position w = .ok t)
    (kept : old.activationEpoch ≠ FAR_FUTURE_EPOCH → w.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    ActivationKept s t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  intro j v read held
  by_cases same : j = position
  · subst same
    rw [found] at read
    cases read
    exact ⟨w, by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      inside], kept held⟩
  · exact ⟨v, by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Ne.symm same, read], held⟩

theorem setValidator {s t : BeaconState preset fork} {index : ValidatorIndex} {old w : Validator}
    (found : getValidator s index = .ok old)
    (set : s.setValidator index w = .ok t)
    (kept : old.activationEpoch ≠ FAR_FUTURE_EPOCH → w.activationEpoch ≠ FAR_FUTURE_EPOCH) :
    ActivationKept s t :=
  setValidatorAt (getValidator_eq_ok_iff.mp found) (by rwa [← setValidator_eq_setValidatorAt])
    kept

/-- An appended validator leaves every old index as it was. -/
theorem push {s t : BeaconState preset fork} {x : Validator}
    (pushed : t.validators.data = s.validators.data.push x) : ActivationKept s t := by
  intro i v read held
  refine ⟨v, ?_, held⟩
  rw [pushed, Array.getElem?_push]
  have inside := (Array.getElem?_eq_some_iff.mp read).1
  simp [Nat.ne_of_lt inside, read]

end ActivationKept

/-- An exit writes only the exit and withdrawable epochs. -/
theorem activationKept_initiateValidatorExit {s t : BeaconState preset fork}
    {index : ValidatorIndex} (step : initiateValidatorExit config s index = .ok t) :
    ActivationKept s t := by
  obtain ⟨v, found, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok step
  · exact .refl _
  obtain ⟨_, _, queuedEq⟩ := exitQueue_eq queue
  have read : getValidator queued index = .ok v := by rw [queuedEq]; exact found
  have first : ActivationKept s queued := .of_data (by rw [queuedEq])
  exact first.trans (.setValidator read set id)

/-- The end of the queue moves on, and below FAR each assigned activation stays assigned.

FAR is `FAR_FUTURE_EPOCH`, and the end of the queue after the step must be below it. -/
def ActivationBooked (electra : .pectra ≤ fork) (s t : BeaconState preset fork) : Prop :=
  EarliestLe electra s t ∧
    (t.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH → ActivationKept s t)

namespace ActivationBooked

theorem refl {electra : .pectra ≤ fork} (s : BeaconState preset fork) :
    ActivationBooked electra s s :=
  ⟨UInt64.le_refl _, fun _ => .refl _⟩

theorem trans {electra : .pectra ≤ fork} {s m t : BeaconState preset fork}
    (one : ActivationBooked electra s m) (two : ActivationBooked electra m t) :
    ActivationBooked electra s t := by
  refine ⟨UInt64.le_trans one.1 two.1, fun below => ?_⟩
  -- The end of the queue in the middle is at most the final one, so it is below FAR too.
  have midBelow : m.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH := by
    intro far
    have le := two.1
    unfold EarliestLe at le
    rw [far] at le
    exact below (UInt64.le_antisymm (by
      have := (t.earliestConsolidationEpoch electra).toNat_lt
      rw [UInt64.le_iff_toNat_le]; change _ ≤ 2 ^ 64 - 1; omega) le)
  exact (one.2 midBelow).trans (two.2 below)

/-- A step that keeps the end of the queue in order and every assigned activation. -/
theorem of_kept {electra : .pectra ≤ fork} {s t : BeaconState preset fork}
    (earliest : EarliestLe electra s t) (kept : ActivationKept s t) :
    ActivationBooked electra s t :=
  ⟨earliest, fun _ => kept⟩

end ActivationBooked

/-! ## A booking -/

/-- A booking moves the end of the queue on to the booked epoch, which is the new activation. -/
theorem activationBooked_moveToActiveValidator {perEpoch amount forkEpoch : Gwei}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {epoch : Epoch}
    (moved : PqDeposits.moveToActiveValidator perEpoch s electra index amount forkEpoch =
      .ok (t, epoch)) : ActivationBooked electra s t := by
  obtain ⟨_, earliest, _⟩ := moveToActiveValidator_booked moved
  have later : s.earliestConsolidationEpoch electra ≤ epoch := by
    have copy := moved
    simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, liftArith, mapError_ok_iff,
      pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at copy
    obtain ⟨_, _, ⟨atEpoch, _⟩, queued, _, _, _, _, _, rfl⟩ := copy
    have spent := (churnQueue_spend queued).1
    change _ ≤ atEpoch
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_max] at spent
    rw [UInt64.le_iff_toNat_le]
    omega
  refine ⟨by unfold EarliestLe; rw [earliest]; exact later, fun below => ?_⟩
  obtain ⟨_, entered, _, final, assigned, _⟩ := PqDeposits.moveToActiveValidator_entry moved
  intro j v read held
  by_cases same : j = index.toNat
  · subst same
    refine ⟨entered, getValidator_eq_ok_iff.mp final, ?_⟩
    rw [assigned, ← earliest]
    exact below
  · exact ⟨v, by rw [(PqDeposits.moveToActiveValidator_other same moved).1]; exact read, held⟩

/-! ## The registry stage -/

/-- From PQ, a visit of the registry pass writes no activation epoch. -/
theorem activationKept_updateRegistryEntryElectra (pq : .pq ≤ fork)
    {s t : BeaconState preset fork} {position : Nat}
    (step : updateRegistryEntryElectra config 0 s position = .ok t) : ActivationKept s t := by
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨v, found, step⟩ := step
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at step
    obtain ⟨_, _, set⟩ := step
    exact .setValidatorAt (getValidatorAt_eq_ok_iff.mp found) set id
  split at step
  · obtain ⟨_, _, exited⟩ := bind_ok_iff.mp step
    exact activationKept_initiateValidatorExit (liftAccessor_ok.mp exited)
  split at step
  · rename_i eligible
    exact False.elim ((Nat.not_lt_of_ge pq)
      (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp eligible).1))
  · cases step
    exact .refl _

/-- The refill books each entrant in turn. -/
theorem activationBooked_refill {churn : Gwei} {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} (filled : PqDeposits.refill config churn s electra = .ok t) :
    ActivationBooked electra s t := by
  unfold PqDeposits.refill at filled
  split at filled
  · cases filled
    exact .refl _
  apply foldlM_ok_invariant (ActivationBooked electra s) _ (.refl _) filled
  intro u entry next held step
  simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure,
    Except.ok.injEq] at step
  obtain ⟨_, _, ⟨_, _⟩, moved, rfl⟩ := step
  exact held.trans (activationBooked_moveToActiveValidator moved)

/-- From PQ, the registry stage keeps every assigned activation below the end of the queue. -/
theorem activationKept_processRegistryUpdates (pq : .pq ≤ fork)
    {s t : BeaconState preset fork} (computed : processRegistryUpdates config s = .ok t)
    (below : t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH) :
    ActivationKept s t := by
  obtain ⟨updated, _, pass, _, refill⟩ := processRegistryUpdates_ok_of_pq pq computed
  have first : ActivationKept s updated :=
    foldlM_ok_invariant (ActivationKept s)
      (fun _ _ _ held step => held.trans (activationKept_updateRegistryEntryElectra pq step))
      (.refl _) pass
  exact first.trans ((activationBooked_refill refill).2 below)

/-! ## The deposit stage -/

/-- Scheduling books the entrant, and the end of the queue is the booked epoch. -/
theorem activationKept_schedule {perEpoch amount forkEpoch : Gwei}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {path : PqDeposits.Admission} {epoch : Epoch}
    (booked : PqDeposits.schedule perEpoch s electra index amount path forkEpoch =
      .ok (t, epoch))
    (below : t.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH) : ActivationKept s t := by
  have atEnd := schedule_booked booked
  unfold PqDeposits.schedule at booked
  obtain ⟨⟨mid, a⟩, moved, rest⟩ := bind_ok_iff.mp booked
  obtain ⟨_, earliest, _⟩ := moveToActiveValidator_booked moved
  cases path with
  | fromReserve =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨rfl, rfl⟩ := rest
    exact (activationBooked_moveToActiveValidator moved).2 below
  | newValidator =>
    simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at rest
    obtain ⟨v, found, _, _, _, set, rfl, rfl⟩ := rest
    have midBelow : mid.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH := by
      obtain ⟨_, rfl⟩ := setValidator_ok set
      exact below
    -- The marker write keeps the booked activation epoch.
    exact ((activationBooked_moveToActiveValidator moved).2 midBelow).trans
      (.setValidator found set id)

/-- A replacement books the entrant, and keeps the outgoing validator's activation epoch. -/
theorem activationKept_replaceSmallest {perEpoch amount forkEpoch : Gwei}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {path : PqDeposits.Admission} {won : Bool}
    (replaced : PqDeposits.replaceSmallest perEpoch s electra index amount path forkEpoch =
      .ok (t, won))
    (below : t.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH) : ActivationKept s t := by
  cases won
  · unfold PqDeposits.replaceSmallest at replaced
    split at replaced
    · cases replaced; exact .refl _
    split at replaced
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at replaced
      obtain ⟨_, _, _, _, _, ⟨⟩⟩ := replaced
    · cases replaced; exact .refl _
  obtain ⟨old, i, mid, activation, _, target, _, scheduled, _, _, set⟩ :=
    PqDeposits.replaceSmallest_handover replaced
  have atOld := (PqDeposits.replacementTarget_best target).1
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have midBelow : mid.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH := below
  have first := activationKept_schedule scheduled midBelow
  -- The outgoing validator gets its own record back, with only a new eligibility epoch.
  intro j v read held
  by_cases same : j = i
  · subst same
    rw [atOld] at read
    cases read
    exact ⟨{ old with activationEligibilityEpoch := activation }, by
      simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside], held⟩
  · obtain ⟨w, midRead, kept⟩ := first j v read held
    exact ⟨w, by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Ne.symm same, midRead], kept⟩

/-- A top-up keeps every assigned activation below the end of the queue. -/
theorem activationKept_applyTopUp {churn : BeaconState preset fork → Except AccessorError Gwei}
    {forkEpoch : Epoch} {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {amount : Gwei}
    (ok : PqDeposits.applyTopUp forkEpoch churn s electra index amount = .ok t)
    (below : t.earliestConsolidationEpoch electra ≠ FAR_FUTURE_EPOCH) : ActivationKept s t := by
  unfold PqDeposits.applyTopUp at ok
  obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp ok
  have first : ActivationKept s credited :=
    .of_data (congrArg (·.data) (increaseBalance_validators credit))
  obtain ⟨v, found, rest⟩ := bind_ok_iff.mp rest
  dsimp only at rest
  split at rest
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨_, _, _, _, ⟨scheduled, won⟩, replaced, rfl⟩ := rest
    exact first.trans (activationKept_replaceSmallest replaced below)
  · cases rest
    exact first

/-- A PQ pending deposit keeps every assigned activation below the end of the queue. -/
theorem activationKept_applyPendingDepositPq {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    {d : PendingDeposit} (run : applyPendingDepositPq config checks s pq d = .ok t)
    (below : t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH) :
    ActivationKept s t := by
  unfold applyPendingDepositPq at run
  dsimp only at run
  split at run
  · simp only [bind_ok_iff, liftAccessor_ok] at run
    obtain ⟨_, _, top⟩ := run
    exact activationKept_applyTopUp top below
  obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp run
  cases creates
  · cases rest; exact .refl _
  simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
  obtain ⟨index, _, added, add, v, found, branch⟩ := rest
  have first : ActivationKept s added := .push (addValidatorToRegistry_validators_eq_push add)
  -- The exit of the new validator writes only its exit and withdrawable epochs.
  have exitKept {u : BeaconState preset fork} (exit : (do
      let w ← liftAccessor (liftArith (addChecked (getCurrentEpoch s)
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
      liftAccessor (added.setValidator index
        { v with exitEpoch := getCurrentEpoch s, withdrawableEpoch := w })) = .ok u) :
      ActivationKept s u := by
    simp only [bind_ok_iff, liftAccessor_ok] at exit
    obtain ⟨_, _, set⟩ := exit
    exact first.trans (.setValidator found set id)
  split at branch
  · simp only [bind_ok_iff, liftAccessor_ok] at branch
    obtain ⟨_, _, ⟨scheduled, won⟩, replaced, finish⟩ := branch
    cases won
    · exact exitKept finish
    · cases finish
      exact first.trans ((activationKept_replaceSmallest replaced below).trans (.of_data rfl))
  · exact exitKept branch

/-- From PQ, the deposit stage is in the relation. -/
theorem activationBooked_processPendingDeposits (pq : .pq ≤ fork)
    {s t : BeaconState preset fork}
    (computed : processPendingDepositsAtFork config checks s (Nat.le_trans (by decide) pq) =
      .ok t) : ActivationBooked (Nat.le_trans (by decide) pq) s t := by
  simp only [processPendingDepositsAtFork, pq, ↓reduceDIte] at computed
  exact processPendingDeposits_of (ActivationBooked _) ActivationBooked.refl
    (fun one two => one.trans two)
    (fun ok => ⟨(earliestLeLaws _).applyPendingDepositPq ok,
      activationKept_applyPendingDepositPq ok⟩)
    (fun _ _ _ => .of_kept (UInt64.le_refl _) (.of_data rfl)) computed

/-! ## A PQ epoch and a PQ slot -/

/-- From PQ, each stage of an epoch is in the relation.

Only the registry and deposit stages write epochs of a validator.

The effective balance stage writes only effective balances. -/
private theorem activationBooked_stage (pq : .pq ≤ fork) {k : EpochStage}
    {s t : BeaconState preset fork} (action : EpochStage.action config checks k s = .ok t) :
    ActivationBooked (Nat.le_trans (by decide) pq) s t := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) pq
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) pq
  have early : ¬ fork < .pq := Nat.not_lt_of_ge pq
  have late : ¬ fork < .hegota := Nat.not_lt_of_ge (Nat.le_trans (by decide) pq)
  have laws := (earliestLeLaws (preset := preset) (Nat.le_trans (by decide) pq)).toEpochStepLaws
  have edge := EpochStage.action_cases.mp action
  by_cases deposits : k = .pendingDeposits
  · subst deposits
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact activationBooked_processPendingDeposits pq edge
  -- The other stages keep the end of the queue or move it on.
  have earliest : EarliestLe (Nat.le_trans (by decide) pq) s t := by
    by_cases ordinary : k ≠ .justification ∧ k ≠ .payments ∧ k ≠ .participation
    · exact laws.epochEdge ⟨ordinary.1, ordinary.2.1, ordinary.2.2, deposits⟩ action
    cases k <;> simp only [EpochStage.Edge, gloas, altair, ↓reduceDIte] at edge
    case justification =>
      obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
      · exact UInt64.le_refl _
      · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
        apply earliestLe_eq
        rw [← rest]
    case payments => exact earliestLe_eq (by rw [processBuilderPendingPayments_eq edge])
    case participation => exact earliestLe_eq (by rw [← edge]; rfl)
    all_goals exact absurd ⟨nofun, nofun, nofun⟩ ordinary
  refine ⟨earliest, fun below => ?_⟩
  cases k <;> simp only [EpochStage.Edge, pq, electra, altair, capella, gloas, fulu, early,
    late, and_false, ↓reduceDIte] at edge
  case justification =>
    exact .of_data
      (congrArg (·.data) (processJustificationAndFinalization_keeps edge).2.2.2.2.2.1)
  case inactivity => rw [processInactivityUpdates_frame edge]; exact .of_data rfl
  case rewards => rw [processRewardsAndPenalties_frame edge]; exact .of_data rfl
  case reserveRewards =>
    apply processReserveRewards_rel ActivationKept ActivationKept.refl
      (fun a b => a.trans b) _ edge
    intro _ _ _ _ inc
    exact .of_data (congrArg (·.data) (increaseBalance_validators inc))
  case registry => exact activationKept_processRegistryUpdates pq edge below
  case slashings => rw [processSlashings_frame edge]; exact .of_data rfl
  case pendingDeposits => exact absurd rfl deposits
  case pendingConsolidations =>
    exact .of_data (congrArg (·.data) (processPendingConsolidations_kept edge).1)
  case payments => rw [processBuilderPendingPayments_eq edge]; exact .of_data rfl
  case effectiveBalances =>
    apply processEffectiveBalanceUpdates_induction (ActivationKept s) _ (.refl _) edge
    intro current i next prior update
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at update
    obtain ⟨v, found, _, _, effectiveBalance, _, set⟩ := update
    exact prior.trans (.setValidatorAt (w := { v with effectiveBalance })
      (getValidatorAt_eq_ok_iff.mp found) set id)
  case slashingsReset =>
    obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    exact .of_data rfl
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    exact .of_data rfl
  case history =>
    unfold processHistoricalSummariesUpdate at edge
    simp only [bind, Except.bind, pure, Except.pure] at edge
    repeat' (split at edge <;> try cases edge)
    all_goals exact .of_data rfl
  case proposerLookahead | ptcWindow =>
    first | unfold processProposerLookahead at edge | unfold processPtcWindow at edge
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
    obtain ⟨_, _, _, _, rfl⟩ := edge; exact .of_data rfl
  all_goals subst t; exact .of_data rfl

/-- From PQ, an epoch is in the relation: the end of the queue never moves back within it. -/
theorem activationBooked_processEpoch (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (computed : processEpoch config checks s = .ok t) :
    ActivationBooked (Nat.le_trans (by decide) pq) s t :=
  (processEpoch_trace computed).transport (ActivationBooked _) ActivationBooked.refl
    (fun one two => one.trans two) fun _ _ _ _ action => activationBooked_stage pq action

end EthLib.Consensus
