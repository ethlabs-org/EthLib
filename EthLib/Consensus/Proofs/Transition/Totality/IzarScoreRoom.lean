module

/-!
# Proofs: room for the inactivity scores at an effective balance of 8192 ETH

The inactivity penalty multiplies an effective balance by a score, and the product must fit.

These bounds are arithmetic on natural numbers, with balances in Gwei, and import nothing.
-/

public section

namespace EthLib.Consensus

/-- A score at most `s + 4 * n` keeps the product with `c` below `2^64`, if `s + 4 * n` does.

Here `s` is the starting score, `n` the number of epochs and `c` the cap. -/
theorem mul_lt_two_pow_64_of_le_add_four_mul {c s n x : Nat} (score : x ≤ s + 4 * n)
    (room : c * (s + 4 * n) < 2 ^ 64) : c * x < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c score) room

/-- From a score of zero, a gain of 4 each epoch for 1894 epochs fits at a cap of 8192 ETH.

The product is at most `8192 * 10^9 * 7576`, about `6.2 * 10^16`. -/
theorem izar_mul_lt_two_pow_64_of_le_four_mul {x : Nat} (score : x ≤ 4 * 1894) :
    8192 * 10 ^ 9 * x < 2 ^ 64 :=
  mul_lt_two_pow_64_of_le_add_four_mul (s := 0) (n := 1894) (by omega) (by decide)

/-- At a cap of 8192 ETH, a score fits exactly when it is at most 2251799.

The least score that fails is 2251800, whose product is just past `2^64`. -/
theorem izar_mul_lt_two_pow_64_iff {x : Nat} : 8192 * 10 ^ 9 * x < 2 ^ 64 ↔ x ≤ 2251799 := by
  omega

/-- A score of `2^23` does not fit at a cap of 8192 ETH.

The product is `8192 * 10^9 * 2^23`, about `6.87 * 10^19`, or 3.7 times `2^64`. -/
theorem two_pow_64_le_izar_cap_mul_two_pow_23 : 2 ^ 64 ≤ 8192 * 10 ^ 9 * 2 ^ 23 := by
  decide

/-- A score of `2^23` fits at a cap of 2048 ETH.

The product is `2048 * 10^9 * 2^23`, about `1.72 * 10^19`, below `2^64`. -/
theorem electra_cap_mul_two_pow_23_lt_two_pow_64 : 2048 * 10 ^ 9 * 2 ^ 23 < 2 ^ 64 := by
  decide

/-- Within the horizon, the start plus one bias for each epoch and one more bias fit in 64 bits.

The horizon is the room `(2^64 - 1) / cap` above `start`, divided by `bias` and rounded down.

Here `bias` is the largest increase of a score in one epoch.

A zero bias gives a horizon of zero, so no `elapsed` is within it. -/
theorem add_mul_add_lt_two_pow_64_of_lt_horizon {start bias cap elapsed : Nat}
    (within : elapsed < ((2 ^ 64 - 1) / cap - start) / bias) :
    start + bias * elapsed + bias < 2 ^ 64 := by
  have positive : 0 < bias := by
    rcases Nat.eq_zero_or_pos bias with zero | positive
    · rw [zero, Nat.div_zero] at within
      omega
    · exact positive
  -- One more epoch of bias still fits in the room above the start.
  have grown := (Nat.le_div_iff_mul_le positive).mp (Nat.succ_le_of_lt within)
  rw [Nat.succ_mul] at grown
  -- The room is at most `2^64 - 1`, whatever the cap.
  have := Nat.div_le_self (2 ^ 64 - 1) cap
  rw [Nat.mul_comm] at grown
  omega

/-- From a score of zero, with a bias of 4 at a cap of 8192 ETH, the horizon is 562949 epochs. -/
theorem izar_horizon_eq : ((2 ^ 64 - 1) / (8192 * 10 ^ 9) - 0) / 4 = 562949 := by
  decide

end EthLib.Consensus
