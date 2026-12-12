module

public import EthLib.Consensus.Proofs.Transition.MassConsolidationRuns.QueueBlock
import EthLib.Consensus.Proofs.Mutators
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.BuilderPayments
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.EpochJustification
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.EpochRewards
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.StateTransition

/-!
# The consolidation queue and the registrations across a slot, from Heze until PQ

See heze/beacon-chain.md:610–690 and 725–792 at d6491af02.

A slot keeps `QueueHolds`, with no premise on the withdrawal delay.

Its epoch writes the registrations only through an ejection, which cancels one entry.

It writes the queue only in the pass over the pending consolidations, which keeps a suffix.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}

/-! ## The stages of an epoch -/

/-- Before PQ a pending deposit writes no registration. -/
private theorem holds_pendingDeposit {P : Array ValidatorPQRegistration → Prop}
    {d : PendingDeposit} (ok : applyPendingDeposit config checks state d = .ok after)
    (held : RegistrationsHold P state heze) : RegistrationsHold P after heze := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ |
    ⟨-, _, added, rfl | ⟨_, _, _, pq, -⟩⟩
  · exact held
  · rw [increaseBalance_frame raised]; exact held
  rotate_left
  · exact absurd pq (Nat.not_le_of_lt heze.2)
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze.1
  simp only [addValidatorToRegistry, altair, ↓reduceDIte, addValidatorToRegistryAltair,
    liftAccessor_ok, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at added
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := added
  exact held

/-- The pass over the pending consolidations moves balances, and keeps the registrations.

The queue keeps the entries that the pass did not read, so each of them was pending before. -/
private theorem processPendingConsolidations_shrinks {electra : .pectra ≤ fork}
    (ok : processPendingConsolidations state electra = .ok after) :
    (after.validatorPqRegistrations heze).data = (state.validatorPqRegistrations heze).data ∧
      QueueShrinks state after heze := by
  simp only [processPendingConsolidations, bind_ok_iff, pure, Except.pure] at ok
  obtain ⟨_, _, ⟨_, _⟩, passed, eq⟩ := ok
  cases eq
  refine ⟨(passPendingConsolidations_of
    (fun a b => (b.validatorPqRegistrations heze).data = (a.validatorPqRegistrations heze).data)
    (fun _ => rfl) (fun one two => two.trans one) (fun _ => True)
    (fun _ _ _ lowered raised => by
      rw [increaseBalance_frame raised]
      obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
      rfl)
    (fun _ _ => trivial) passed).2, fun p member => ?_⟩
  obtain ⟨_, _, rfl⟩ := Array.mem_extract_iff_getElem.mp member
  exact Array.getElem_mem _

/-- Each stage of an epoch other than the registry updates keeps the registrations.

Before PQ no stage other than the registry updates writes them. -/
private theorem holds_edge {P : Array ValidatorPQRegistration → Prop} {stage : EpochStage}
    {s t : BeaconState preset fork} (edge : EpochStage.Edge config checks stage s t)
    (other : stage ≠ .registry) (held : RegistrationsHold P s heze) :
    RegistrationsHold P t heze := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) heze.1
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) heze.1
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) heze.1
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) heze.1
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze.1
  have late : ¬ fork < .hegota := Nat.not_lt_of_ge heze.1
  cases stage <;> simp only [EpochStage.Edge, altair, capella, electra, fulu, gloas,
    late, ↓reduceDIte] at edge
  case justification => rw [processJustificationAndFinalization_eq edge]; exact held
  case inactivity => rw [processInactivityUpdates_frame edge]; exact held
  case rewards => rw [processRewardsAndPenalties_frame edge]; exact held
  case registry => exact absurd rfl other
  case slashings => rw [processSlashings_frame edge]; exact held
  case eth1Reset => exact edge ▸ held
  case preregistrationExpiry =>
    split at edge
    · rename_i pq
      exact absurd pq (Nat.not_le_of_lt heze.2)
    · exact edge ▸ held
  case attestingSetUpdate =>
    split at edge
    · rename_i pq
      exact absurd pq (Nat.not_le_of_lt heze.2)
    · exact edge ▸ held
  case pendingDeposits =>
    rw [processPendingDepositsAtFork_of_before _ _ _ _ heze.2] at edge
    exact processPendingDeposits_of (fun s t => RegistrationsHold P s heze →
      RegistrationsHold P t heze) (fun _ => id) (fun a b => b ∘ a)
      (fun step => holds_pendingDeposit step) (fun _ _ _ => id) edge held
  case pendingConsolidations =>
    have same := (processPendingConsolidations_shrinks (heze := heze) edge).1
    unfold RegistrationsHold
    rw [same]
    exact held
  case payments => rw [processBuilderPendingPayments_eq edge]; exact held
  case effectiveBalances =>
    refine processEffectiveBalanceUpdates_induction (RegistrationsHold P · heze) ?_ held edge
    intro _ _ _ prior step
    simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, _, _, _, _, write⟩ := step
    obtain ⟨_, rfl⟩ := setValidatorAt_ok write
    exact prior
  case slashingsReset => obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge; exact held
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge; exact held
  case history =>
    obtain ⟨_, updated⟩ := processHistoricalSummariesUpdate_eq edge
    split at updated
    · obtain ⟨_, _, _, _, _, same⟩ := updated
      rw [← same] at held
      exact held
    · exact updated ▸ held
  case participation => subst t; exact held
  case syncCommittees =>
    unfold processSyncCommitteeUpdates at edge
    simp only [bind, Except.bind, pure, Except.pure] at edge
    repeat' (split at edge <;> try cases edge)
    all_goals exact held
  case proposerLookahead =>
    simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
    obtain ⟨_, _, _, _, rfl⟩ := edge
    exact held
  case ptcWindow =>
    simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
    obtain ⟨_, _, _, _, rfl⟩ := edge
    exact held

/-- The registry updates write validators, and an ejection cancels the entry of its validator. -/
private theorem entriesShrink_processRegistryUpdates
    (ok : processRegistryUpdates config state = .ok after) : EntriesShrink state after heze := by
  refine processRegistryUpdates_invariant_of_electra (Nat.le_trans (by decide) heze.1)
    (EntriesShrink state · heze) ?_ (.refl state) ok
  intro _ _ _ _ _ prior step
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨_, _, step⟩ := step
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, write⟩ := step
    exact prior.trans (entriesShrink_setValidatorAt write)
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, exit⟩ := step
    exact prior.trans (.of_exit (initiateValidatorExit_registrations exit))
  split at step
  · exact prior.trans (entriesShrink_setValidatorAt (liftAccessor_ok.mp step))
  · cases step
    exact prior

/-- Each stage of an epoch shrinks the registrations and the queue. -/
private theorem shrinks_edge {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t) :
    EntriesShrink s t heze ∧ QueueShrinks s t heze := by
  by_cases registry : stage = .registry
  · subst registry
    exact ⟨entriesShrink_processRegistryUpdates edge, .of_same (edge.samePendingQueue nofun)⟩
  by_cases pass : stage = .pendingConsolidations
  · subst pass
    simp only [EpochStage.Edge] at edge
    split at edge
    · obtain ⟨entries, queue⟩ := processPendingConsolidations_shrinks (heze := heze) edge
      exact ⟨.of_eq entries, queue⟩
    · subst edge
      exact ⟨.refl _, .refl _⟩
  refine ⟨.of_eq ?_, .of_same (edge.samePendingQueue pass)⟩
  exact holds_edge (P := (· = (s.validatorPqRegistrations heze).data)) edge registry rfl

/-! ## An epoch and a slot -/

/-- An epoch keeps the queue facts.

Its ejections cancel, its slashings write balances, and its pass drops a prefix of the queue. -/
theorem queueHolds_processEpoch (ok : processEpoch config checks state = .ok after)
    (holds : QueueHolds state heze) : QueueHolds after heze := by
  have shrink : EntriesShrink state after heze ∧ QueueShrinks state after heze :=
    (processEpoch_trace ok).transport (fun s t => EntriesShrink s t heze ∧ QueueShrinks s t heze)
      (fun _ => ⟨.refl _, .refl _⟩) (fun one two => ⟨one.1.trans two.1, one.2.trans two.2⟩)
      (fun _ _ _ _ action => shrinks_edge (EpochStage.action_cases.mp action))
  exact holds.of_shrink (registryLifecycle_processEpoch heze.2 ok) shrink.1 shrink.2

/-- A slot keeps the queue facts. It runs the epoch when the next slot starts one. -/
theorem queueHolds_advanceSlot (ok : advanceSlot config checks state = .ok after)
    (holds : QueueHolds state heze) : QueueHolds after heze := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have cached : QueueHolds run.cached heze := by
    obtain ⟨_, written⟩ := processSlot_ok run.cachedOk
    rw [written]
    exact holds.of_kept (.of_data rfl) rfl rfl
  have epoched : QueueHolds run.epoched heze := by
    rcases epochIfLast_cases run.epochedOk with ⟨_, epoch⟩ | ⟨_, same⟩
    · exact queueHolds_processEpoch epoch cached
    · exact same ▸ cached
  exact epoched.of_kept (.of_data rfl) rfl rfl

end EthLib.Consensus.MassConsolidation.Ranked
