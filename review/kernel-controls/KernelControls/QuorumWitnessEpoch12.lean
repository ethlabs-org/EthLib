import KernelControls.QuorumWitnessStates

/-!
# The empty slots of epoch 12, from `q96` to `q103`

Part of the witness of pq-orbit-swarm task 465, one module per segment of the run.

Seven empty slots, none at the end of an epoch, so no epoch transition runs.

Each step is checked in the kernel: `StatePrinter.stateEq` on every field but the state roots.

The written state takes as its roots those of the computed one, so no state is hashed whole.

The witness is a constructed state, not a run from genesis.
-/

namespace EthLib.Consensus.QuorumWitness

/-- The empty slot from `q96` gives `q97`. -/
theorem step97 : advanceSlotAcross cfg .bls ⟨.pq, q96⟩ = .ok ⟨.pq, q97⟩ :=
  ok_of_fields (d := q96) (by decide +kernel) rfl

/-- The empty slot from `q97` gives `q98`. -/
theorem step98 : advanceSlotAcross cfg .bls ⟨.pq, q97⟩ = .ok ⟨.pq, q98⟩ :=
  ok_of_fields (d := q97) (by decide +kernel) rfl

/-- The empty slot from `q98` gives `q99`. -/
theorem step99 : advanceSlotAcross cfg .bls ⟨.pq, q98⟩ = .ok ⟨.pq, q99⟩ :=
  ok_of_fields (d := q98) (by decide +kernel) rfl

/-- The empty slot from `q99` gives `q100`. -/
theorem step100 : advanceSlotAcross cfg .bls ⟨.pq, q99⟩ = .ok ⟨.pq, q100⟩ :=
  ok_of_fields (d := q99) (by decide +kernel) rfl

/-- The empty slot from `q100` gives `q101`. -/
theorem step101 : advanceSlotAcross cfg .bls ⟨.pq, q100⟩ = .ok ⟨.pq, q101⟩ :=
  ok_of_fields (d := q100) (by decide +kernel) rfl

/-- The empty slot from `q101` gives `q102`. -/
theorem step102 : advanceSlotAcross cfg .bls ⟨.pq, q101⟩ = .ok ⟨.pq, q102⟩ :=
  ok_of_fields (d := q101) (by decide +kernel) rfl

/-- The empty slot from `q102` gives `q103`. -/
theorem step103 : advanceSlotAcross cfg .bls ⟨.pq, q102⟩ = .ok ⟨.pq, q103⟩ :=
  ok_of_fields (d := q102) (by decide +kernel) rfl

end EthLib.Consensus.QuorumWitness
