import EthLib.Consensus.Proofs.Transition.Invariants

/-!
# A crossing chains with `processSlot`'s roots (pq-orbit-swarm task 470)

A kernel witness writes out each state of a chain.

It writes the state roots of each as `processSlot`'s term.

At an epoch boundary the slot step also runs the epoch transition.

`EpochFrame` now keeps the state roots, so the step after a crossing still ends with those roots.

- `crossing_written_roots`: a written state with `processSlot`'s roots has the slot step's roots.
  This holds whether or not that step crosses an epoch.
- `crossing_written_eq`: with every other field equal, the written state is the slot step's result.

Neither reduces `processSlot` or hashes a state; both follow from `advanceSlot_stateRoots_getD`.
-/

namespace EthLib.Consensus.StateRootsCrossingControl

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- A written state with `processSlot`'s roots has the roots of the slot step, crossing or not. -/
theorem crossing_written_roots (computed : advanceSlot config checks state = .ok after)
    (written : BeaconState preset fork)
    (roots : written.stateRoots = ((processSlot state).toOption.getD state).stateRoots) :
    written.stateRoots = after.stateRoots := by
  rw [roots, advanceSlot_stateRoots_getD computed]

/-- A written state equal to the slot step off the roots, with `processSlot`'s roots, is that step.

So a chain needs to compare every field but the roots, as `stateEq` does. -/
theorem crossing_written_eq (computed : advanceSlot config checks state = .ok after)
    (written : BeaconState preset fork)
    (others : { written with stateRoots := after.stateRoots } = after)
    (roots : written.stateRoots = ((processSlot state).toOption.getD state).stateRoots) :
    written = after := by
  rw [← others, ← crossing_written_roots computed written roots]

end EthLib.Consensus.StateRootsCrossingControl
