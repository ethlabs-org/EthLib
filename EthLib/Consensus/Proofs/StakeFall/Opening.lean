module

public import EthLib.Consensus.Proofs.StakeFall.Rise
public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Proofs: opening balances for an Izar observation window

A later voter can join the core after the observation. The sums therefore cover the registry.
-/

@[expose] public section

namespace EthLib.Consensus.StakeFall

open Base

variable {preset : Preset}

/-- The withdrawal maximum at position `i`, or zero past the registry. -/
def capAt (s : ForkedBeaconState preset) (i : Nat) : Nat :=
  ((s.state.validators.data[i]?).map
    fun v => (withdrawalMaxEffectiveBalance preset s.fork v).toNat).getD 0

/-- The three amounts that a balance path reads at one position. -/
def pointAt (s : ForkedBeaconState preset) (i : Nat) : BalancePoint :=
  ⟨actualBalanceAt s i, effectiveAt s i, capAt s i⟩

/-- From Izar a balance above the threshold can fund a fall if the effective balance exceeds it. -/
def openingSweepExcessAt (s : ForkedBeaconState preset) (i : Nat) : Nat :=
  if .izar ≤ s.fork ∧ capAt s i < effectiveAt s i then actualBalanceAt s i - capAt s i else 0

/-- A deficit against the balance and the sweep excess cover the deficit against the floor. -/
theorem opening_floor {s : ForkedBeaconState preset} (izar : .izar ≤ s.fork) {i d : Nat}
    (down : effectiveAt s i ≤ actualBalanceAt s i + d) :
    effectiveAt s i ≤ min (actualBalanceAt s i) (capAt s i) + d + openingSweepExcessAt s i := by
  simp only [openingSweepExcessAt, izar, true_and]
  split <;> omega

/-- The opening sweep excess summed over all positions, including inactive validators. -/
noncomputable def registrySweepExcess (s : ForkedBeaconState preset) : Nat :=
  ∑ i ∈ Finset.range s.state.validators.data.size, openingSweepExcessAt s i

/-- Before Izar the cap-rise charge covers a position at its maximum.

From Izar a later rise can recover an intervening fall even at such a position. -/
def _root_.EthLib.Consensus.DirectSafety.openingSurplusAt
    (s : ForkedBeaconState preset) (i : Nat) : Nat :=
  if .izar ≤ s.fork then surplus preset (pointAt s i)
  else if effectiveAt s i < capAt s i then
    actualBalanceAt s i - (effectiveAt s i + preset.upwardBand)
  else 0

/-- The opening surplus of all registry positions, including keys that join a later core. -/
noncomputable def registrySurplus (s : ForkedBeaconState preset) : Nat :=
  ∑ i ∈ Finset.range s.state.validators.data.size, DirectSafety.openingSurplusAt s i

end EthLib.Consensus.StakeFall
