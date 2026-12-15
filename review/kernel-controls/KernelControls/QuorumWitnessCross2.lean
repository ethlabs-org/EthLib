import KernelControls.QuorumWitnessStates

/-!
# The crossing from epoch 11 into epoch 12, `q95` to `q96`

Part of the witness of pq-orbit-swarm task 465, one module per segment of the run.

The last slot of epoch 11 runs the epoch transition.

Each step is checked in the kernel: `StatePrinter.stateEq` on every field but the state roots.

The written state takes as its roots those of the computed one, so no state is hashed whole.

The witness is a constructed state, not a run from genesis.
-/

namespace EthLib.Consensus.QuorumWitness

/-- The empty slot from `q95` gives `q96`. -/
theorem step96 : advanceSlotAcross cfg .bls ⟨.pq, q95⟩ = .ok ⟨.pq, q96⟩ :=
  ok_of_fields (d := q95) (by decide +kernel) rfl

end EthLib.Consensus.QuorumWitness
