import KernelControls.QuorumWitnessStates

/-!
# The run of the honest core quorum witness, by compiled evaluation

Part of the witness of pq-orbit-swarm task 465.

This module is not kernel-checked.

Each `#guard` below runs compiled code at build time, and the build fails if it is false.

`runFromHeze` checks that `processUpgrades cfg .bls` gives `q80` from `heze`.

`runSteps` checks that each empty slot step from `q80` gives the next written state, to `q103`.

Each comparison is `sameAs`: every field by `StatePrinter.stateEq`, then the state roots as lists.

So the run goes from slot 80, in epoch 10, through the crossings into epochs 11 and 12, to slot 103.

In the kernel, one slot step with written roots went past 14 GiB within a minute.

Comparing the roots hashes the whole previous state.

So no step of the run is kernel-checked here; PQ-FORK records the measurements.

`QuorumWitnessChecks` checks the premises and conclusions on the written states in the kernel.

The witness is a constructed state, not a run from genesis.
-/

namespace EthLib.Consensus.QuorumWitness

/-- Whether a result is the written state `b` at PQ, by `sameAs`. -/
def resultIs (r : Except TransitionError (ForkedBeaconState Preset.minimal))
    (b : BeaconState Preset.minimal .pq) : Bool :=
  (r.toOption.bind pqOpt).map (sameAs b) == some true

/-- The upgrade from `heze` gives `q80`. -/
def runFromHeze : Bool := resultIs (processUpgrades cfg .bls ⟨.hegota, heze⟩) q80

/-- Each slot step from `q80` gives the next written state, to `q103`. -/
def runSteps : Bool :=
  let states := [q80, q81, q82, q83, q84, q85, q86, q87, q88, q89, q90, q91, q92, q93, q94, q95,
    q96, q97, q98, q99, q100, q101, q102, q103]
  (states.zip states.tail).all fun (a, b) => resultIs (advanceSlotAcross cfg .bls ⟨.pq, a⟩) b

#guard runFromHeze

#guard runSteps

end EthLib.Consensus.QuorumWitness
