module

public import EthLib.Consensus.Proofs.Transition.AssignedProposers
public import EthLib.Consensus.Proofs.Transition.Trace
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

private theorem assignedProposers_processEpoch {fork : Fork} {s t : BeaconState preset fork}
    (held : AssignedProposers s) (ok : processEpoch config checks s = .ok t) :
    AssignedProposers t := by
  by_cases fulu : .fusaka ≤ fork
  · obtain ⟨m, looked, -, mLook, draw, validators, lookEq, -⟩ :=
      processEpoch_lookahead_cut fulu ok
    -- The state before the draw has the lookahead of the start and the registry of the end.
    have before : AssignedProposers m :=
      held.transfer ((registryLifecycle_processEpoch_atFork ok).trans (.of_data validators.symm))
        (fun late => ⟨late, congrFun mLook late⟩)
    -- The draw is the lookahead stage, which keeps the validators.
    have edge : EpochStage.Edge config checks .proposerLookahead m looked := by
      simp only [EpochStage.Edge, fulu, ↓reduceDIte]
      exact draw
    have same := edge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩
    exact (before.refresh draw).transfer (.of_data (by rw [validators, same]))
      (fun late => ⟨late, congrFun lookEq late⟩)
  · exact fun later => absurd later fulu

private theorem assignedProposers_advanceSlot {fork : Fork} {s t : BeaconState preset fork}
    (held : AssignedProposers s) (ok : advanceSlot config checks s = .ok t) :
    AssignedProposers t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  have cachedHeld : AssignedProposers run.cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
    rw [cachedEq]
    exact held.transfer (.of_data rfl) (fun late => ⟨late, rfl⟩)
  have epochedHeld : AssignedProposers run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · exact assignedProposers_processEpoch cachedHeld epochedOk
    · rw [same]
      exact cachedHeld
  exact epochedHeld.transfer (.of_data rfl) (fun late => ⟨late, rfl⟩)

private theorem assignedProposers_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (held : AssignedProposers pre.state) (ok : upgradeNext config checks pre = .ok post) :
    AssignedProposers post.val.state := by
  by_cases early : .fusaka ≤ pre.fork
  · by_cases reached : .izar ≤ post.val.fork
    -- The upgrades to Izar and to PQ draw the lookahead from their own registry.
    · intro late i member
      exact initializeProposerLookahead_assigned
        (upgradeNext_proposerLookahead_redraw ok reached late) i member
    -- From Fulu the upgrades to Gloas and to Heze copy the lookahead.
    · have below : post.val.fork < .izar := Nat.lt_of_not_le reached
      exact held.transfer (registryLifecycle_upgradeNext ok below)
        (fun _ => ⟨early, upgradeNext_proposerLookahead ok early below⟩)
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

private theorem assignedProposers_chainStep {x y : ForkedBeaconState preset}
    (step : ChainStep config checks x y) (held : AssignedProposers x.state) :
    AssignedProposers y.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    exact processUpgrades_induction (config := config) (checks := checks)
      (forked := ⟨x.fork, advanced⟩) (property := fun u => AssignedProposers u.state)
      (fun before stepOk => assignedProposers_upgradeNext before stepOk)
      (assignedProposers_advanceSlot held advancedOk) upgraded
  | block engine signed validated ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    -- A block keeps each validator with an assigned activation, at every fork.
    exact held.transferActivated (activatedLifecycle_processBlock blockRun.processedOk)
      (fun late => ⟨late, congrFun (processBlock_proposerLookahead blockRun.processedOk)
        late⟩)

/-- Along a chain from a state whose lookahead proposers are assigned, those of the last are too.

From Fulu each entry names a validator of the registry with an assigned activation epoch. -/
theorem assignedProposers_of_chainSteps {first last : ForkedBeaconState preset}
    -- Each proposer of the lookahead of the first state is assigned, as before Fulu.
    (held : AssignedProposers first.state)
    -- A chain of steps leads from the first state to the last.
    (steps : Relation.ReflTransGen (ChainStep config checks) first last) :
    -- The last state holds the property as well.
    AssignedProposers last.state := by
  induction steps with
  | refl => exact held
  | tail _ step ih => exact assignedProposers_chainStep step ih

/-- Along a run from a genesis of deposits, each proposer of the lookahead is assigned.

From Fulu it names a validator of the registry with an assigned activation epoch. -/
theorem Run.assignedProposers {g x : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g x) :
    AssignedProposers x.state :=
  assignedProposers_of_chainSteps
    -- Genesis is before Fulu, so it has no lookahead.
    (AssignedProposers.of_lt_fusaka (Nat.lt_of_lt_of_le genesis.before (by decide)))
    run.chainSteps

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
