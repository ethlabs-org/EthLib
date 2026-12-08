module

public import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
public import EthLib.Consensus.Proofs.Transition.Totality.PendingDeposits
import EthLib.Consensus.Proofs.Transition.EpochParticipation

/-!
# Proofs: the epoch stages that keep the slashed balances and the history

Every epoch stage keeps the slashed balances, the historical roots and the historical summaries.

The two exceptions are the slashings reset and the history update.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}

/-- Two states with the same slashed balances, historical roots and historical summaries. -/
private def HistoryKept (s t : BeaconState preset fork) : Prop :=
  t.slashings = s.slashings ∧ t.historicalRoots = s.historicalRoots ∧
    t.historicalSummaries = s.historicalSummaries

private theorem HistoryKept.trans {s m t : BeaconState preset fork} (one : HistoryKept s m)
    (two : HistoryKept m t) : HistoryKept s t :=
  ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩

private theorem historyKept_increaseBalance {s t : BeaconState preset fork} {i : ValidatorIndex}
    {amount : Gwei} (ok : increaseBalance s i amount = .ok t) : HistoryKept s t := by
  obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp ok
  exact ⟨rfl, rfl, rfl⟩

private theorem historyKept_setValidatorAt {s t : BeaconState preset fork} {i : Nat}
    {v : Validator} (set : s.setValidatorAt i v = .ok t) : HistoryKept s t := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  exact ⟨rfl, rfl, rfl⟩

private theorem historyKept_setValidator {s t : BeaconState preset fork} {i : ValidatorIndex}
    {v : Validator} (set : s.setValidator i v = .ok t) : HistoryKept s t := by
  obtain ⟨_, rfl⟩ := setValidator_ok set
  exact ⟨rfl, rfl, rfl⟩

/-- Moving a validator to active books churn and writes one validator. -/
private theorem historyKept_moveToActiveValidator {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {perEpoch amount forkEpoch epoch : UInt64}
    (run : PqDeposits.moveToActiveValidator perEpoch s electra index amount forkEpoch =
      .ok (t, epoch)) : HistoryKept s t := by
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at run
  obtain ⟨_, _, ⟨_, _⟩, _, _, _, _, set, rfl, rfl⟩ := run
  -- The booking writes only the churn fields before the write of the validator.
  have written := historyKept_setValidator set
  exact ⟨written.1, written.2.1, written.2.2⟩

/-- A replacement schedules the entrant and writes the outgoing signer's eligibility. -/
private theorem historyKept_replaceSmallest {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {perEpoch amount forkEpoch : UInt64}
    {path : PqDeposits.Admission} {won : Bool}
    (run : PqDeposits.replaceSmallest perEpoch s electra index amount path forkEpoch =
      .ok (t, won)) : HistoryKept s t := by
  unfold PqDeposits.replaceSmallest at run
  split at run
  · cases run; exact ⟨rfl, rfl, rfl⟩
  split at run
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨⟨mid, _⟩, booked, _, set, rfl, _⟩ := run
    unfold PqDeposits.schedule at booked
    obtain ⟨⟨moved, _⟩, moveOk, booked⟩ := bind_ok_iff.mp booked
    have first := historyKept_moveToActiveValidator moveOk
    refine HistoryKept.trans ?_ (historyKept_setValidatorAt set)
    cases path with
    | fromReserve => cases booked; exact first
    | newValidator =>
      simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at booked
      obtain ⟨_, _, _, _, _, marked, rfl, rfl⟩ := booked
      exact first.trans (historyKept_setValidator marked)
  · cases run; exact ⟨rfl, rfl, rfl⟩

/-- From PQ, a pending deposit tops up, admits a new validator, or refunds it.

Each of these writes only balances, validators, churn and registrations. -/
private theorem historyKept_applyPendingDepositPq {pq : .pq ≤ fork} {d : PendingDeposit}
    {s t : BeaconState preset fork}
    (run : applyPendingDepositPq config checks s pq d = .ok t) : HistoryKept s t := by
  unfold Consensus.applyPendingDepositPq at run
  dsimp only at run
  split at run
  · simp only [bind_ok_iff, liftAccessor_ok] at run
    obtain ⟨_, _, top⟩ := run
    unfold PqDeposits.applyTopUp at top
    obtain ⟨credited, credit, rest⟩ := bind_ok_iff.mp top
    have one := historyKept_increaseBalance credit
    obtain ⟨_, _, rest⟩ := bind_ok_iff.mp rest
    dsimp only at rest
    split at rest
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨_, _, _, _, ⟨_, _⟩, replace, rfl⟩ := rest
      exact one.trans (historyKept_replaceSmallest replace)
    · cases rest; exact one
  obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp run
  cases creates
  · cases rest; exact ⟨rfl, rfl, rfl⟩
  simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
  obtain ⟨index, _, added, add, v, _, branch⟩ := rest
  have one : HistoryKept s added := addValidatorToRegistry_history add
  have refund {u : BeaconState preset fork} (fast : (do
      let w ← liftAccessor (liftArith (Uint64.addChecked (getCurrentEpoch s)
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
      liftAccessor (added.setValidator index
        { v with exitEpoch := getCurrentEpoch s, withdrawableEpoch := w })) = .ok u) :
      HistoryKept s u := by
    simp only [bind_ok_iff, liftAccessor_ok] at fast
    obtain ⟨_, _, set⟩ := fast
    exact one.trans (historyKept_setValidator set)
  split at branch
  · simp only [bind_ok_iff, liftAccessor_ok] at branch
    obtain ⟨_, _, ⟨_, won⟩, replace, finish⟩ := branch
    cases won
    · exact refund finish
    cases finish
    exact (one.trans (historyKept_replaceSmallest replace)).trans ⟨rfl, rfl, rfl⟩
  · exact refund branch

/-- The pending deposits keep the three fields, with the applicator of each fork. -/
private theorem processPendingDepositsAtFork_history {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork}
    (computed : processPendingDepositsAtFork config checks s electra = .ok t) :
    HistoryKept s t := by
  unfold processPendingDepositsAtFork at computed
  split at computed
  · rename_i pq
    exact processPendingDeposits_of (applyOne := fun s => applyPendingDepositPq config checks s pq)
      HistoryKept (fun _ => ⟨rfl, rfl, rfl⟩) (fun one two => one.trans two)
      (fun step => historyKept_applyPendingDepositPq step) (fun _ _ _ => ⟨rfl, rfl, rfl⟩)
      computed
  · exact processPendingDeposits_history computed

/-- An epoch stage keeps three fields, unless it is the slashings reset or the history update.

The fields are the slashed balances, the historical roots and the historical summaries. -/
theorem EpochStage.Edge.slashingsHistory {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t)
    (other : stage ≠ .slashingsReset ∧ stage ≠ .history) :
    t.slashings = s.slashings ∧ t.historicalRoots = s.historicalRoots ∧
      t.historicalSummaries = s.historicalSummaries := by
  cases stage <;> simp only [EpochStage.Edge] at edge
  case slashingsReset | history => simp at other
  case justification =>
    rw [processJustificationAndFinalization_eq edge]
    exact ⟨rfl, rfl, rfl⟩
  case inactivity =>
    split at edge
    · rw [processInactivityUpdates_frame edge]
      exact ⟨rfl, rfl, rfl⟩
    · subst edge
      exact ⟨rfl, rfl, rfl⟩
  case rewards =>
    rw [processRewardsAndPenalties_frame edge]
    exact ⟨rfl, rfl, rfl⟩
  case reserveRewards =>
    split at edge
    · exact processReserveRewards_rel HistoryKept (fun _ => ⟨rfl, rfl, rfl⟩)
        (fun one two => one.trans two) historyKept_increaseBalance edge
    · subst edge
      exact ⟨rfl, rfl, rfl⟩
  case registry =>
    obtain ⟨slashings, -, -, -, roots, summaries, -⟩ := processRegistryUpdates_fields edge
    exact ⟨slashings, roots, summaries⟩
  case slashings =>
    rw [processSlashings_frame edge]
    exact ⟨rfl, rfl, rfl⟩
  case eth1Reset =>
    split at edge
    · rw [processEth1DataReset_frame edge]
      exact ⟨rfl, rfl, rfl⟩
    · subst edge
      exact ⟨rfl, rfl, rfl⟩
  case pendingDeposits =>
    split at edge
    · exact processPendingDepositsAtFork_history edge
    · subst edge
      exact ⟨rfl, rfl, rfl⟩
  case preregistrationExpiry =>
    split at edge
    · subst edge
      exact ⟨rfl, rfl, rfl⟩
    · subst edge
      exact ⟨rfl, rfl, rfl⟩
  case pendingConsolidations =>
    split at edge
    · obtain ⟨-, -, -, -, -, -, summaries, slashings, roots⟩ :=
        processPendingConsolidations_fields edge
      exact ⟨slashings, roots, summaries⟩
    · subst edge
      exact ⟨rfl, rfl, rfl⟩
  case payments =>
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
      exact ⟨rfl, rfl, rfl⟩
    · subst edge
      exact ⟨rfl, rfl, rfl⟩
  case effectiveBalances =>
    rw [processEffectiveBalanceUpdates_frame edge]
    exact ⟨rfl, rfl, rfl⟩
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    exact ⟨rfl, rfl, rfl⟩
  case participation =>
    split at edge
    · subst edge
      exact ⟨rfl, rfl, rfl⟩
    · cases edge
      exact ⟨rfl, rfl, rfl⟩
  case syncCommittees =>
    split at edge
    · unfold processSyncCommitteeUpdates at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact ⟨rfl, rfl, rfl⟩
    · subst edge
      exact ⟨rfl, rfl, rfl⟩
  case proposerLookahead =>
    split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact ⟨rfl, rfl, rfl⟩
    · subst edge
      exact ⟨rfl, rfl, rfl⟩
  case ptcWindow =>
    split at edge
    · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact ⟨rfl, rfl, rfl⟩
    · subst edge
      exact ⟨rfl, rfl, rfl⟩

end EthLib.Consensus
