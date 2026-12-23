module

public import EthLib.Consensus.Proofs.StakeFall.Opening
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.StakeFall.EpochCapRaises

/-!
# Proofs: a floor of the balances along a run is a floor of the stored maximum

A run from PQ keeps the stored maximum of every validator in its first registry.

So only a maximum that already lies below the floor at the start can end below it.
-/

@[expose] public section

namespace EthLib.Consensus.StakeFall

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **A floor of the balances along a run from PQ is a floor of the stored maximum.**

Only a maximum that starts below the floor can end below it. -/
theorem _root_.EthLib.Consensus.Run.min_cap_floor_le {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) {i : ℕ}
    (inside : i < x.state.validators.data.size) {floor : ℕ}
    (funded : ∀ (m : ForkedBeaconState preset) (pre : Run config checks x m)
      (post : Run config checks m y), pre.append post = run → floor ≤ actualBalanceAt m i) :
    min (capAt x i) floor ≤ capAt y i := by
  -- The stored maximum stays, so the bound holds without the floor of the balances.
  have _ := funded
  rw [run.capAt_eq_of_izar (Nat.le_trans (by decide) pq) inside]
  exact Nat.min_le_left _ _

end EthLib.Consensus.StakeFall
