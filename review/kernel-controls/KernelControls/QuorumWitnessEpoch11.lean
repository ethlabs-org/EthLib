import KernelControls.QuorumWitnessStates

/-!
# The empty slots of epoch 11, from `q88` to `q95`

Part of the witness of pq-orbit-swarm task 465, one module per segment of the run.

Seven empty slots, none at the end of an epoch, so no epoch transition runs.

Each step is checked in the kernel: `StatePrinter.stateEq` on every field but the state roots.

The written state takes as its roots those of the computed one, so no state is hashed whole.

The witness is a constructed state, not a run from genesis.
-/

namespace EthLib.Consensus.QuorumWitness

/-- The empty slot from `q88` gives `q89`. -/
theorem step89 : advanceSlotAcross cfg .bls ⟨.pq, q88⟩ = .ok ⟨.pq, q89⟩ :=
  ok_of_fields (d := q88) (by decide +kernel) rfl

/-- The empty slot from `q89` gives `q90`. -/
theorem step90 : advanceSlotAcross cfg .bls ⟨.pq, q89⟩ = .ok ⟨.pq, q90⟩ :=
  ok_of_fields (d := q89) (by decide +kernel) rfl

/-- The empty slot from `q90` gives `q91`. -/
theorem step91 : advanceSlotAcross cfg .bls ⟨.pq, q90⟩ = .ok ⟨.pq, q91⟩ :=
  ok_of_fields (d := q90) (by decide +kernel) rfl

/-- The empty slot from `q91` gives `q92`. -/
theorem step92 : advanceSlotAcross cfg .bls ⟨.pq, q91⟩ = .ok ⟨.pq, q92⟩ :=
  ok_of_fields (d := q91) (by decide +kernel) rfl

/-- The empty slot from `q92` gives `q93`. -/
theorem step93 : advanceSlotAcross cfg .bls ⟨.pq, q92⟩ = .ok ⟨.pq, q93⟩ :=
  ok_of_fields (d := q92) (by decide +kernel) rfl

/-- The empty slot from `q93` gives `q94`. -/
theorem step94 : advanceSlotAcross cfg .bls ⟨.pq, q93⟩ = .ok ⟨.pq, q94⟩ :=
  ok_of_fields (d := q93) (by decide +kernel) rfl

/-- The empty slot from `q94` gives `q95`. -/
theorem step95 : advanceSlotAcross cfg .bls ⟨.pq, q94⟩ = .ok ⟨.pq, q95⟩ :=
  ok_of_fields (d := q94) (by decide +kernel) rfl

end EthLib.Consensus.QuorumWitness
