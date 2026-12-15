import KernelControls.QuorumWitnessStates

/-!
# The crossing from epoch 10 into epoch 11, `q87` to `q88`

Part of the witness of pq-orbit-swarm task 465, one module per segment of the run.

The last slot of epoch 10 runs the epoch transition, with the core update of epoch 10.

Each step is checked in the kernel: `StatePrinter.stateEq` on every field, then the roots.

The roots are compared as lists, which hashes the state before the step once.

The witness is a constructed state, not a run from genesis.
-/

namespace EthLib.Consensus.QuorumWitness

/-- The empty slot from `q87` gives `q88`. -/
theorem step88 : advanceSlotAcross cfg .bls ⟨.pq, q87⟩ = .ok ⟨.pq, q88⟩ :=
  ok_of_same (by decide +kernel)

end EthLib.Consensus.QuorumWitness
