import KernelControls.QuorumWitnessStates

/-!
# The empty slots of epoch 10, from `q80` to `q87`

Part of the witness of pq-orbit-swarm task 465, one module per segment of the run.

Seven empty slots, none at the end of an epoch, so no epoch transition runs.

Each step is checked in the kernel: `StatePrinter.stateEq` on every field, then the roots.

The roots are compared as lists, which hashes the state before the step once.

The witness is a constructed state, not a run from genesis.
-/

namespace EthLib.Consensus.QuorumWitness

/-- The empty slot from `q80` gives `q81`. -/
theorem step81 : advanceSlotAcross cfg .bls ⟨.pq, q80⟩ = .ok ⟨.pq, q81⟩ :=
  ok_of_same (by decide +kernel)

/-- The empty slot from `q81` gives `q82`. -/
theorem step82 : advanceSlotAcross cfg .bls ⟨.pq, q81⟩ = .ok ⟨.pq, q82⟩ :=
  ok_of_same (by decide +kernel)

/-- The empty slot from `q82` gives `q83`. -/
theorem step83 : advanceSlotAcross cfg .bls ⟨.pq, q82⟩ = .ok ⟨.pq, q83⟩ :=
  ok_of_same (by decide +kernel)

/-- The empty slot from `q83` gives `q84`. -/
theorem step84 : advanceSlotAcross cfg .bls ⟨.pq, q83⟩ = .ok ⟨.pq, q84⟩ :=
  ok_of_same (by decide +kernel)

/-- The empty slot from `q84` gives `q85`. -/
theorem step85 : advanceSlotAcross cfg .bls ⟨.pq, q84⟩ = .ok ⟨.pq, q85⟩ :=
  ok_of_same (by decide +kernel)

/-- The empty slot from `q85` gives `q86`. -/
theorem step86 : advanceSlotAcross cfg .bls ⟨.pq, q85⟩ = .ok ⟨.pq, q86⟩ :=
  ok_of_same (by decide +kernel)

/-- The empty slot from `q86` gives `q87`. -/
theorem step87 : advanceSlotAcross cfg .bls ⟨.pq, q86⟩ = .ok ⟨.pq, q87⟩ :=
  ok_of_same (by decide +kernel)

end EthLib.Consensus.QuorumWitness
