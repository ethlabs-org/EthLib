module

public import EthLib.Consensus.Proofs.StakeFall.Opening
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.StakeFall.RunPath
import EthLib.Consensus.Proofs.StakeFall.EpochCapRaises

/-!
# Proofs: a validator with an exit keeps its stored maximum

From PQ, every validator already in the registry keeps its stored maximum.

An update sets the effective balance at most to the maximum.

So the effective balance stays within the larger of the maximum and its old value.
-/

@[expose] public section

namespace EthLib.Consensus.StakeFall

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **From PQ, a validator with an exit keeps its maximum along a run.**

Its effective balance stays within the larger of that maximum and its first value. -/
theorem _root_.EthLib.Consensus.Run.exited_cap_effective {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) {i : ℕ} {v : Validator}
    (found : x.state.validators.data[i]? = some v) (set : v.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    capAt y i = capAt x i ∧ effectiveAt y i ≤ max (capAt x i) (effectiveAt x i) := by
  -- Every validator keeps its maximum, with an exit or without one.
  have _ := set
  have inside : i < x.state.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
  have izar : .izar ≤ x.fork := Nat.le_trans (by decide) pq
  refine ⟨run.capAt_eq_of_izar izar inside, ?_⟩
  induction run with
  | nil => exact Nat.le_max_right _ _
  | @snoc m u pre step ih =>
    have late := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have within := Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps)
    rcases step_effective step late within with kept | low
    · rw [kept]
      exact ih
    · rw [(pre.snoc step).capAt_eq_of_izar izar inside] at low
      exact (low.trans (Nat.min_le_right _ _)).trans (Nat.le_max_left _ _)

end EthLib.Consensus.StakeFall
