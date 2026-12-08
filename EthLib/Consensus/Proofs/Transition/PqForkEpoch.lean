module

public import EthLib.Consensus.Proofs.Transition.Trace

/-!
# Proofs: a run from genesis reaches PQ only at or after the PQ fork epoch

A genesis state is at Phase 0, and the upgrade to PQ runs only at the PQ fork epoch.

Epochs never go back along a run, so each state of the run at PQ is at that epoch or later.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A state at PQ that a run from a genesis state reaches is at or after the PQ fork epoch.

With a PQ fork epoch of zero it holds for every epoch. -/
theorem pqForkEpoch_le_of_run {g x : ForkedBeaconState preset} (run : Run config checks g x)
    (genesis : Genesis config checks g) (pq : .pq ≤ x.fork) :
    config.PQ_FORK_EPOCH ≤ getCurrentEpoch x.state := by
  rw [UInt64.le_iff_toNat_le]
  -- A state before the PQ fork epoch is still before PQ.
  exact Nat.le_of_not_lt fun early => Nat.not_le_of_lt (run.beforePq genesis early) pq

end EthLib.Consensus
