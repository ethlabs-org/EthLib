module

public import EthLib.Consensus.Proofs.StakeFall.Rise
import Batteries.Data.UInt

/-!
# Proofs: the fall of one effective balance when its stored maximum was lowered

At Izar an owner can lower the stored maximum below the effective balance.

The next update that leaves the band then lowers the effective balance to that maximum.

This fall needs no penalty and no payment, so a bound on it must read the opening maximum.
-/

@[expose] public section

namespace EthLib.Consensus.StakeFall

open Base

/-- The fall of the reserves: from the effective balance to a lower balance, rounded down.

It is zero while the lower balance is within the downward band. -/
def bandFall (p : Preset) (effective low : Nat) : Nat :=
  if effective ≤ low + p.downwardBand then 0
  else effective - (low - low % p.EFFECTIVE_BALANCE_INCREMENT.toNat)

variable {p : Preset}

/-- Rounding down to an increment keeps the order. -/
private theorem rounded_mono {a b inc : Nat} (le : a ≤ b) : a - a % inc ≤ b - b % inc := by
  have left := Nat.div_add_mod a inc
  have right := Nat.div_add_mod b inc
  have := Nat.mul_le_mul_left inc (Nat.div_le_div_right (c := inc) le)
  omega

/-- Two whole numbers of increments that differ by less than one increment are in order. -/
private theorem aligned_le {a b band inc : Nat} (small : band < inc) (aligned : a % inc = 0)
    (alignedB : b % inc = 0) (near : a ≤ b + band) : a ≤ b := by
  refine Nat.le_of_not_lt fun above => ?_
  obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero aligned
  obtain ⟨n, rfl⟩ := Nat.dvd_of_mod_eq_zero alignedB
  have lt : n < m := Nat.lt_of_mul_lt_mul_left above
  have := Nat.mul_le_mul_left inc (show n + 1 ≤ m from lt)
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

/-- **One update lowers an effective balance by its band fall and the gap to the opening maximum.**

`start` and `opening` are the balance and the stored maximum at an earlier state of the epoch.

`taken` is what penalties and queued payments took since.

The sweep takes only what is above the effective balance, so it is not in `taken`.

A request lowers the maximum only to the balance of its time or above.

So the maximum is still the opening one or more, or it covers that lower balance. -/
theorem updatedEffectiveBalance_drop_le (bands : p.IncrementWithinUpwardBand)
    (small : p.downwardBand < p.EFFECTIVE_BALANCE_INCREMENT.toNat)
    {cap balance effective result : Gwei}
    (updated : updatedEffectiveBalance p cap balance effective = .ok result)
    (alignedE : effective.toNat % p.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (alignedC : cap.toNat % p.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    {start opening taken : Nat}
    (floor : min start effective.toNat - taken ≤ balance.toNat)
    (stored : opening ≤ cap.toNat ∨ min start effective.toNat - taken ≤ cap.toNat) :
    effective.toNat - result.toNat ≤
      bandFall p effective.toNat (min start effective.toNat - taken) +
        (effective.toNat - opening) := by
  rcases updatedEffectiveBalance_split updated with ⟨rfl, -, -⟩ | ⟨rfl, crossed⟩
  · omega
  generalize lowEq : min start effective.toNat - taken = low at floor stored ⊢
  have down := rounded_mono (inc := p.EFFECTIVE_BALANCE_INCREMENT.toNat) floor
  rw [UInt64.toNat_min, toNat_rounded]
  unfold bandFall
  split
  · -- The lower balance is within the band, so the update crossed upwards.
    rename_i inside
    have above : effective.toNat ≤ balance.toNat := by omega
    have up := rounded_mono (inc := p.EFFECTIVE_BALANCE_INCREMENT.toNat) above
    rw [alignedE] at up
    rcases stored with kept | covered
    · omega
    · have := aligned_le small alignedE alignedC (by omega)
      omega
  · rcases stored with kept | covered <;> omega

/-- Four times the sweep excess and the shortfall of the balance pay three times the gap.

The excess is the balance above the maximum. It can be a band short of the gap.

For a gap of 1 ETH the excess is at least 0.75 ETH, and `3 * 1 ≤ 4 * 0.75`.

Three times the excess would be 2.25 ETH, which is too little. -/
theorem three_mul_gap_le {effective balance cap : Nat}
    (quarter : 4 * p.downwardBand ≤ p.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (alignedE : effective % p.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (alignedC : cap % p.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (near : effective ≤ balance + p.downwardBand) :
    3 * (effective - cap) ≤ 4 * (if cap < effective then balance - cap else 0) := by
  split
  · rename_i below
    obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero alignedE
    obtain ⟨n, rfl⟩ := Nat.dvd_of_mod_eq_zero alignedC
    have lt : n < m := Nat.lt_of_mul_lt_mul_left below
    have := Nat.mul_le_mul_left p.EFFECTIVE_BALANCE_INCREMENT.toNat (show n + 1 ≤ m from lt)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  · omega

/-- The mainnet and minimal downward bands are a quarter of an increment. -/
theorem quarter_band :
    4 * Preset.mainnet.downwardBand ≤ Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat ∧
      4 * Preset.minimal.downwardBand ≤ Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  decide

/-- The bound without the opening maximum is false at Izar.

A validator has 8,000 ETH effective and a maximum of 100 ETH. After a 2 ETH credit it falls by
7,900 ETH, while the band fall of its balance is zero. -/
theorem drop_exceeds_bandFall :
    updatedEffectiveBalance Preset.mainnet (100 * 10 ^ 9) (8002 * 10 ^ 9) (8000 * 10 ^ 9) =
        .ok (100 * 10 ^ 9) ∧
      bandFall Preset.mainnet (8000 * 10 ^ 9) (min (8000 * 10 ^ 9) (8000 * 10 ^ 9)) = 0 := by
  exact ⟨rfl, by decide⟩

end EthLib.Consensus.StakeFall
