module

/-!
# Proofs: room for the inactivity scores at an effective balance of 8192 ETH

The inactivity penalty multiplies an effective balance by a score, and the product must fit.

These bounds are arithmetic on natural numbers, with balances in Gwei, and import nothing.
-/

public section

namespace EthLib.Consensus

/-- At a cap of 8192 ETH, a score fits exactly when it is at most 2251799.

The least score that fails is 2251800, whose product is just past `2^64`. -/
theorem izar_mul_lt_two_pow_64_iff {x : Nat} : 8192 * 10 ^ 9 * x < 2 ^ 64 ↔ x ≤ 2251799 := by
  omega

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

end EthLib.Consensus
