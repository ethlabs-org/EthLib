module

public import EthLib.Consensus.Proofs.Transition.AssignedProposers
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.ActivationBooked
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.ProposerLookahead
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance

/-!
# Proofs: along a run from genesis, each proposer of the lookahead names an assigned validator

Each step of a run keeps `AssignedProposers`, so it holds at every state that a run reaches.

The facts about one state are in `Proofs/Transition/AssignedProposers`, which needs no run.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Proposers stay assigned when each assigned activation stays assigned. -/
private theorem AssignedProposers.transferKept {f g : Fork} {s : BeaconState preset f}
    {t : BeaconState preset g} (held : AssignedProposers s) (life : ActivationKept s t)
    (back : ∀ late : .fusaka ≤ g, ∃ early : .fusaka ≤ f,
      t.proposerLookahead late = s.proposerLookahead early) : AssignedProposers t := by
  intro late i member
  obtain ⟨early, same⟩ := back late
  rw [same] at member
  obtain ⟨v, found, assigned⟩ := held early i member
  exact life i.toNat v found assigned

/-- An epoch keeps the proposers assigned.

From PQ it needs the end of the consolidation queue after the epoch below `FAR_FUTURE_EPOCH`. -/
private theorem assignedProposers_processEpoch {fork : Fork} {s t : BeaconState preset fork}
    (held : AssignedProposers s) (ok : processEpoch config checks s = .ok t)
    (below : ∀ pq : .pq ≤ fork,
      t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH) :
    AssignedProposers t := by
  by_cases fulu : .fusaka ≤ fork
  · obtain ⟨m, looked, -, mLook, draw, validators, lookEq, -⟩ :=
      processEpoch_lookahead_cut fulu ok
    -- The state before the draw has the lookahead of the start and the registry of the end.
    have before : AssignedProposers m := by
      by_cases beforePq : fork < .pq
      · exact held.transfer
          ((registryLifecycle_processEpoch beforePq ok).trans (.of_data validators.symm))
          (fun late => ⟨late, congrFun mLook late⟩)
      -- From PQ a booking is the only write of an assigned activation, and it is below FAR.
      · have pq : .pq ≤ fork := Nat.le_of_not_lt beforePq
        exact held.transferKept
          (((activationBooked_processEpoch pq ok).2 (below pq)).trans
            (.of_data validators.symm))
          (fun late => ⟨late, congrFun mLook late⟩)
    -- The draw is the lookahead stage, which keeps the validators.
    have edge : EpochStage.Edge config checks .proposerLookahead m looked := by
      simp only [EpochStage.Edge, fulu, ↓reduceDIte]
      exact draw
    have same := edge.validators_eq ⟨nofun, nofun, nofun⟩
    exact (before.refresh draw).transfer (.of_data (by rw [validators, same]))
      (fun late => ⟨late, congrFun lookEq late⟩)
  · exact fun later => absurd later fulu

private theorem assignedProposers_advanceSlot {fork : Fork} {s t : BeaconState preset fork}
    (held : AssignedProposers s) (ok : advanceSlot config checks s = .ok t)
    (below : ∀ pq : .pq ≤ fork,
      t.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH) :
    AssignedProposers t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have cachedHeld : AssignedProposers run.cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact held.transfer (.of_data rfl) (fun late => ⟨late, rfl⟩)
  have epochedHeld : AssignedProposers run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact assignedProposers_processEpoch cachedHeld epochedOk below
    · rw [same]
      exact cachedHeld
  exact epochedHeld.transfer (.of_data rfl) (fun late => ⟨late, rfl⟩)

private theorem assignedProposers_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (held : AssignedProposers pre.state) (ok : upgradeNext config checks pre = .ok post) :
    AssignedProposers post.val.state := by
  by_cases early : .fusaka ≤ pre.fork
  · by_cases reached : post.val.fork = .pq
    -- The upgrade to PQ draws the lookahead from its own registry.
    · intro late i member
      exact initializeProposerLookahead_assigned
        (upgradeNext_proposerLookahead_redraw ok reached late) i member
    -- From Fulu the upgrades to Gloas and to Heze copy the lookahead.
    · have below : post.val.fork < .pq := by
        generalize post.val.fork = fork at reached
        revert reached
        cases fork <;> decide
      exact held.transfer (registryLifecycle_upgradeNext ok below)
        (fun _ => ⟨early, upgradeNext_proposerLookahead ok early reached⟩)
  -- The upgrade to Fulu draws the lookahead from its registry.
  · intro late i member
    obtain ⟨fork, state⟩ := pre
    cases fork <;>
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
        throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
    case pectra =>
      obtain ⟨_, upgraded, rfl⟩ := ok
      simp only [upgradeToFulu, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
        Except.ok.injEq] at upgraded
      obtain ⟨lookahead, drawn, rfl⟩ := upgraded
      exact initializeProposerLookahead_assigned drawn i member
    all_goals first
      | exact (early (by dsimp only; decide)).elim
      | (obtain ⟨_, _, rfl⟩ := ok; exact absurd late (by dsimp only; decide))

/-- A fork at or after PQ is PQ. -/
private theorem eq_pq_of_pq_le {fork : Fork} (late : .pq ≤ fork) : fork = .pq := by
  cases fork <;> first | rfl | exact absurd late (by decide)

/-- A step of a chain keeps the proposers assigned.

From PQ it needs the end of the consolidation queue after the step below `FAR_FUTURE_EPOCH`. -/
private theorem assignedProposers_chainStep {x y : ForkedBeaconState preset}
    (step : ChainStep config checks x y) (held : AssignedProposers x.state)
    (below : ∀ pq : .pq ≤ y.fork,
      y.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH) :
    AssignedProposers y.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    -- From PQ no upgrade follows the slot, so the step ends at the state that the slot gives.
    have reached := processUpgrades_induction (config := config) (checks := checks)
      (forked := ⟨x.fork, advanced⟩)
      (property := fun u => x.fork ≤ u.fork ∧ (u.fork = x.fork → u = ⟨x.fork, advanced⟩))
      (fun {_ post} ⟨le, _⟩ _ => ⟨Nat.le_trans le (Nat.le_of_lt post.property),
        fun same => by
          have crossed := Nat.lt_of_le_of_lt le post.property
          rw [same] at crossed
          exact absurd crossed (Nat.lt_irrefl _)⟩)
      ⟨Nat.le_refl _, fun _ => rfl⟩ upgraded
    have slotBelow : ∀ pq : .pq ≤ x.fork,
        advanced.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠
          FAR_FUTURE_EPOCH := fun pq => by
      have late : .pq ≤ y.fork := Nat.le_trans pq reached.1
      obtain rfl := reached.2 ((eq_pq_of_pq_le late).trans (eq_pq_of_pq_le pq).symm)
      exact below late
    exact processUpgrades_induction (config := config) (checks := checks)
      (forked := ⟨x.fork, advanced⟩) (property := fun u => AssignedProposers u.state)
      (fun before stepOk => assignedProposers_upgradeNext before stepOk)
      (assignedProposers_advanceSlot held advancedOk slotBelow) upgraded
  | block engine signed validated ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    -- A block keeps each validator with an assigned activation, at every fork.
    exact held.transferActivated (activatedLifecycle_processBlock blockRun.processedOk)
      (fun late => ⟨late, congrFun (processBlock_proposerLookahead blockRun.processedOk)
        late⟩)

/-- Along a run from genesis, each proposer of the lookahead is assigned.

From PQ each step must end with the end of the consolidation queue below `FAR_FUTURE_EPOCH`. -/
private theorem Run.assignedProposers_of_below {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x)
    (below : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      run.Contains step → ∀ pq : .pq ≤ b.fork,
        b.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH) :
    AssignedProposers x.state := by
  induction run with
  | nil =>
    -- Genesis is before Fulu, so it has no lookahead.
    have before := genesis.before
    exact fun fulu => (Nat.not_le_of_lt before (Nat.le_trans (by decide) fulu)).elim
  | snoc pre step ih =>
    exact assignedProposers_chainStep step.chainStep
      (ih fun other member => below other (.earlier member step))
      (below step (.last pre step))

/-- Along a run from a genesis of deposits, each proposer of the lookahead is assigned.

From Fulu it names a validator of the registry with an assigned activation epoch. -/
theorem Run.assignedProposers {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x) :
    AssignedProposers x.state := by
  induction run with
  | nil =>
    -- Genesis is before Fulu, so it has no lookahead.
    have before := genesis.before
    exact fun fulu => (Nat.not_le_of_lt before (Nat.le_trans (by decide) fulu)).elim
  | snoc pre step ih => exact assignedProposers_chainStep step.chainStep ih

/-- From Fulu, a state that a run reaches from genesis has a proposer for its slot.

That proposer is a validator of the registry.

An epoch of the preset must have at least one slot. -/
theorem Run.getBeaconProposerIndex_ok {g x : ForkedBeaconState preset}
    (nonzero : preset.SLOTS_PER_EPOCH ≠ 0) (genesis : Genesis config checks g)
    (run : Run config checks g x) (fulu : .fusaka ≤ x.fork) :
    ∃ proposer, getBeaconProposerIndex x.state = .ok proposer ∧
      proposer.toNat < x.state.validators.data.size := by
  -- From Fulu the proposer is an entry of the lookahead, so the read succeeds.
  have read : ∃ proposer, getBeaconProposerIndex x.state = .ok proposer := by
    unfold getBeaconProposerIndex
    simp only [fulu, nonzero, ↓reduceDIte]
    exact ⟨_, rfl⟩
  obtain ⟨proposer, read⟩ := read
  -- Each entry of the lookahead names a validator of the registry.
  obtain ⟨_, found, -⟩ := (run.assignedProposers genesis).selected read
  exact ⟨proposer, read, (Array.getElem?_eq_some_iff.mp found).1⟩

end EthLib.Consensus
