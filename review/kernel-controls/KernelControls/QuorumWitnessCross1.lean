import KernelControls.QuorumWitnessStates

/-!
# The crossing from epoch 10 into epoch 11, `q87` to `q88`

Part of the witness of pq-orbit-swarm task 465, one module per segment of the run.

The last slot of epoch 10 runs the epoch transition, with the core update of epoch 10.

Each step is checked in the kernel: `StatePrinter.stateEq` on every field but the state roots.

The written state takes as its roots those of the computed one, so no state is hashed whole.

The witness is a constructed state, not a run from genesis.
-/

namespace EthLib.Consensus.QuorumWitness

/-- The empty slot from `q87` gives `q88`. -/
theorem step88 : advanceSlotAcross cfg .bls ⟨.pq, q87⟩ = .ok ⟨.pq, q88⟩ :=
  ok_of_fields (d := q87) (by decide +kernel) rfl

end EthLib.Consensus.QuorumWitness
