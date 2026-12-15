import KernelControls.LeakWitnessBlockSteps
import EthLib.Consensus.Proofs.Transition.Invariants

/-!
# The steps of the leaking-run witness keep the state roots

Each crossing and block stage of the witness keeps `stateRoots`, by the frame lemmas of the library.

So a module checks a step's result with `stateEq`, which leaves out the state roots.

The kernel then never compares a state root, and never hashes a whole state.

- `ok_of_stateEq_kept`: a checked step whose roots are kept returns the written-out state.
- `processEpoch_stateRoots` and one lemma for each stage of a block: the step keeps the roots.
-/

namespace EthLib.Consensus.LeakWitness

open Base Uint64 StatePrinter

/-- A step that keeps the state roots of `d`, checked by `stateEq` against `b`, returns `b`.

`b` must have the roots of `d`, as each written-out state after a crossing or a stage does. -/
theorem ok_of_stateEq_kept {r : Except TransitionError (BeaconState Preset.minimal .pq)}
    {b d : BeaconState Preset.minimal .pq} (checked : r.toOption.map (stateEq · b) = some true)
    (kept : ∀ a, r = .ok a → a.stateRoots = d.stateRoots) (roots : b.stateRoots = d.stateRoots) :
    r = .ok b := by
  cases r with
  | error => simp [Except.toOption] at checked
  | ok a =>
    simp only [Except.toOption, Option.map_some, Option.some.injEq] at checked
    rw [eq_of_stateEq checked ((kept a rfl).trans roots.symm)]

/-- The epoch transition keeps the state roots. -/
theorem processEpoch_stateRoots {s a : BeaconState Preset.minimal .pq}
    (computed : processEpoch config .acceptAll s = .ok a) : a.stateRoots = s.stateRoots := by
  obtain ⟨justified, justifiedOk, frame⟩ := processEpoch_frame computed
  exact frame.stateRoots.trans (processJustificationAndFinalization_stateRoots justifiedOk)

/-- The parent payload step keeps the state roots. -/
theorem processParentExecutionPayload_stateRoots {s a : BeaconState Preset.minimal .pq}
    {body : BeaconBlockBody Preset.minimal .pq}
    (computed : processParentExecutionPayload config .acceptAll s gloasPq body = .ok a) :
    a.stateRoots = s.stateRoots :=
  (frame_processParentExecutionPayload computed).stateRoots

/-- The header step keeps the state roots. -/
theorem processBlockHeader_stateRoots {s a : BeaconState Preset.minimal .pq}
    {blk : BeaconBlock Preset.minimal .pq} (computed : processBlockHeader s blk = .ok a) :
    a.stateRoots = s.stateRoots :=
  (frame_processBlockHeader computed).stateRoots

/-- The execution step, the withdrawals and the bid, keeps the state roots. -/
theorem processBlockExecution_stateRoots {s a : BeaconState Preset.minimal .pq}
    {body : BeaconBlockBody Preset.minimal .pq}
    (computed : processBlockExecution config .acceptAll (.constant true) s body bellatrixPq =
      .ok a) :
    a.stateRoots = s.stateRoots :=
  (frame_processBlockExecution computed).stateRoots

/-- The RANDAO step keeps the state roots. -/
theorem processRandao_stateRoots {s a : BeaconState Preset.minimal .pq}
    {body : BeaconBlockBody Preset.minimal .pq}
    (computed : processRandao config .acceptAll s body = .ok a) : a.stateRoots = s.stateRoots :=
  (frame_processRandao computed).stateRoots

/-- The operations keep the state roots. -/
theorem processOperations_stateRoots {s a : BeaconState Preset.minimal .pq}
    {body : BeaconBlockBody Preset.minimal .pq} {parentSlot : Slot}
    (computed : processOperations config .acceptAll s body parentSlot = .ok a) :
    a.stateRoots = s.stateRoots :=
  (frame_processOperations computed).stateRoots

end EthLib.Consensus.LeakWitness
