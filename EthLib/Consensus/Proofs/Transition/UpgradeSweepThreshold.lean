module

public import EthLib.Consensus.Transition.UpgradeSweepThreshold

/-!
# Proofs: the sweep threshold at the Izar upgrade

The sweep threshold at the upgrade keeps a registered threshold in range, or else falls back.

For an increment below `2^48`, the product of threshold and increment never wraps.

So the arithmetic on `Nat` describes the function exactly.

Both endpoints of the range keep the registered threshold.
-/

@[expose] public section

namespace EthLib.Consensus

variable {increment minActivation maxIzar maxEffective effective : Gwei} {registered : UInt16}

/-- The larger of two `UInt64` values, on `Nat`. -/
private theorem toNat_max_uint64 (a b : UInt64) : (max a b).toNat = max a.toNat b.toNat := by
  show (if a ≤ b then b else a).toNat = _
  split
  · next le => rw [UInt64.le_iff_toNat_le] at le; omega
  · next le => rw [UInt64.le_iff_toNat_le] at le; omega

/-- **The registered threshold times the increment does not wrap.**

A threshold has 16 bits, so a product with an increment below `2^48` stays below `2^64`. -/
theorem toNat_sweepThresholdProduct (small : increment.toNat < 2 ^ 48) :
    (registered.toUInt64 * increment).toNat = registered.toNat * increment.toNat := by
  rw [UInt64.toNat_mul, UInt16.toNat_toUInt64]
  apply Nat.mod_eq_of_lt
  have bounded : registered.toNat * increment.toNat ≤ (2 ^ 16 - 1) * (2 ^ 48 - 1) :=
    Nat.mul_le_mul (by have := UInt16.toNat_lt registered; omega) (by omega)
  have : (2 ^ 16 - 1) * (2 ^ 48 - 1) < 2 ^ 64 := by decide
  omega

/-- **The sweep threshold at the upgrade, on `Nat`.**

Let `t` be the registered threshold times the increment.

The result is the larger of the effective balance and either `t` in range or `maxEffective`. -/
theorem toNat_upgradeSweepThreshold (small : increment.toNat < 2 ^ 48) :
    (upgradeSweepThreshold increment minActivation maxIzar maxEffective effective
        registered).toNat =
      max (if registered.toNat * increment.toNat < minActivation.toNat ∨
          maxIzar.toNat < registered.toNat * increment.toNat then maxEffective.toNat
        else registered.toNat * increment.toNat) effective.toNat := by
  have product := toNat_sweepThresholdProduct (registered := registered) small
  unfold upgradeSweepThreshold
  rw [toNat_max_uint64]
  congr 1
  by_cases out : registered.toUInt64 * increment < minActivation ∨
      maxIzar < registered.toUInt64 * increment
  · have out' : registered.toNat * increment.toNat < minActivation.toNat ∨
        maxIzar.toNat < registered.toNat * increment.toNat := by
      simpa only [UInt64.lt_iff_toNat_lt, product] using out
    simp only [gt_iff_lt, Bool.or_eq_true, decide_eq_true_eq, out, ↓reduceIte, out']
  · have out' : ¬(registered.toNat * increment.toNat < minActivation.toNat ∨
        maxIzar.toNat < registered.toNat * increment.toNat) := by
      simpa only [UInt64.lt_iff_toNat_lt, product] using out
    simp only [gt_iff_lt, Bool.or_eq_true, decide_eq_true_eq, out, ↓reduceIte, out', product]

/-- **The sweep threshold is at least the effective balance.**

This holds for any inputs, including a threshold out of range. -/
theorem effective_le_upgradeSweepThreshold :
    effective ≤ upgradeSweepThreshold increment minActivation maxIzar maxEffective effective
      registered := by
  unfold upgradeSweepThreshold
  rw [UInt64.le_iff_toNat_le, toNat_max_uint64]
  omega

/-- **A threshold out of range falls back to the largest effective balance.**

The fallback is then raised to the effective balance. -/
theorem upgradeSweepThreshold_of_invalid
    (out : registered.toUInt64 * increment < minActivation ∨
      maxIzar < registered.toUInt64 * increment) :
    upgradeSweepThreshold increment minActivation maxIzar maxEffective effective registered =
      max maxEffective effective := by
  simp only [upgradeSweepThreshold, gt_iff_lt, Bool.or_eq_true, decide_eq_true_eq, out,
    ↓reduceIte]

/-- **A threshold in range is kept, raised to the effective balance.** -/
theorem upgradeSweepThreshold_of_valid (low : minActivation ≤ registered.toUInt64 * increment)
    (high : registered.toUInt64 * increment ≤ maxIzar) :
    upgradeSweepThreshold increment minActivation maxIzar maxEffective effective registered =
      max (registered.toUInt64 * increment) effective := by
  have inRange : ¬(registered.toUInt64 * increment < minActivation ∨
      maxIzar < registered.toUInt64 * increment) := by
    rw [UInt64.le_iff_toNat_le] at low high
    simp only [UInt64.lt_iff_toNat_lt]
    omega
  simp only [upgradeSweepThreshold, gt_iff_lt, Bool.or_eq_true, decide_eq_true_eq, inRange,
    ↓reduceIte]

/-- **A threshold at the lower endpoint is kept.**

A product equal to `minActivation` is in range when `minActivation ≤ maxIzar`. -/
theorem upgradeSweepThreshold_at_min (ordered : minActivation ≤ maxIzar)
    (atMin : registered.toUInt64 * increment = minActivation) :
    upgradeSweepThreshold increment minActivation maxIzar maxEffective effective registered =
      max minActivation effective := by
  rw [upgradeSweepThreshold_of_valid (by rw [atMin]; exact UInt64.le_refl _)
    (by rw [atMin]; exact ordered), atMin]

/-- **A threshold at the upper endpoint is kept.**

A product equal to `maxIzar` is in range when `minActivation ≤ maxIzar`. -/
theorem upgradeSweepThreshold_at_max (ordered : minActivation ≤ maxIzar)
    (atMax : registered.toUInt64 * increment = maxIzar) :
    upgradeSweepThreshold increment minActivation maxIzar maxEffective effective registered =
      max maxIzar effective := by
  rw [upgradeSweepThreshold_of_valid (by rw [atMax]; exact ordered)
    (by rw [atMax]; exact UInt64.le_refl _), atMax]

end EthLib.Consensus
