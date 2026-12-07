import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Base.Proofs.Nat
import Batteries.Data.UInt
/-! Kernel-checked witness: the epoch step `voterBounds_step` fails without `bands`.

It refutes the step lemma only, not the run theorem `effectiveBalance_ge_of_voterRun`. -/
namespace EthLib.Consensus
open Base

/-- Copy of `cappedFloor` (InactivityLeakVoterRun) so this check needs no blocked import. -/
def cappedFloor' (preset : Preset) (cap balance : Gwei) : Nat :=
  (min balance cap).toNat - (min balance cap).toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat

/-- The minimal preset with an upward band of a quarter increment, below one increment. -/
def narrowPreset : Preset := { Preset.minimal with HYSTERESIS_UPWARD_MULTIPLIER := 1 }

theorem narrowPreset_not_bands : ¬ narrowPreset.IncrementWithinUpwardBand := by decide

/-- A frozen PQ cap (= effective balance 32.5 ETH, unaligned) and a balance 0.3 ETH above it.

The update leaves the band upward and rounds to 32 ETH, below the effective balance. -/
theorem narrow_update :
    updatedEffectiveBalance narrowPreset 32500000000 32800000000 32500000000 =
      .ok 32000000000 := by decide

/-- The step lemma without `bands`: every hypothesis holds and the first conclusion fails. -/
theorem voterBounds_step_fails_without_bands : ¬ ∀ {preset : Preset} {early : Prop}
    {initial first largest balance effective settled cap updated last : Gwei},
    min initial.toNat (cappedFloor' preset largest first) ≤ effective.toNat →
    min (min first largest).toNat effective.toNat ≤ (min balance largest).toNat →
    (early → (min first largest).toNat ≤ (min balance largest).toNat) →
    balance ≤ settled →
    min largest effective ≤ cap → (cap ≤ largest ∨ cap ≤ effective) →
    updatedEffectiveBalance preset cap settled effective = .ok updated →
    min settled (min largest updated) ≤ min last (min largest updated) →
    (early → min settled largest ≤ min last largest) →
    min initial.toNat (cappedFloor' preset largest first) ≤ updated.toNat := by
  intro step
  have bound := @step narrowPreset False 32500000000 40000000000 2048000000000 32500000000
    32500000000 32800000000 32500000000 32000000000 32800000000
    (by decide) (by decide) False.elim (by decide) (by decide) (.inr (by decide)) narrow_update
    (by decide) False.elim
  exact absurd bound (by decide)

end EthLib.Consensus

#print axioms EthLib.Consensus.voterBounds_step_fails_without_bands

-- The presets of the repository have the upward band; the narrow preset of the witness does not.
#check @EthLib.Consensus.Preset.incrementWithinUpwardBand_mainnet
#check @EthLib.Consensus.Preset.incrementWithinUpwardBand_minimal
#print axioms EthLib.Consensus.narrowPreset_not_bands
