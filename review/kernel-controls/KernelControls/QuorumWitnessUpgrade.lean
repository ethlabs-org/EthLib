import KernelControls.QuorumWitnessStates

/-!
# The upgrade from `heze` to the PQ state `q80`

Part of the witness of pq-orbit-swarm task 465, one module per segment of the run.

`processUpgrades cfg .bls` at slot 80 upgrades `heze` to PQ, whose fork epoch is 10.

Its draws read validators at 32 ETH, so they evaluate hashes, unlike task 443's at the cap.

Each step is checked in the kernel: `StatePrinter.stateEq` on every field but the state roots.

The roots of `q80` are written out; they are those of `heze`, which the upgrade keeps.

The witness is a constructed state, not a run from genesis.
-/

namespace EthLib.Consensus.QuorumWitness

/-- The upgrade from `heze` gives `q80`. -/
theorem upgrade : processUpgrades cfg .bls ⟨.hegota, heze⟩ = .ok ⟨.pq, q80⟩ :=
  ok_of_fields (d := base) (by decide +kernel) (by decide +kernel)

end EthLib.Consensus.QuorumWitness
