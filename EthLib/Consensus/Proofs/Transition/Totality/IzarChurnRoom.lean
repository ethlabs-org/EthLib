module

/-!
# Proofs: room for the exit churn at an effective balance of 8192 ETH

Three caps and one exit churn ceiling must stay below `2^64`.

These bounds are arithmetic on natural numbers, with balances in Gwei, and import nothing.
-/

public section

namespace EthLib.Consensus

/-- A bound below the room that three 8192 ETH caps leave keeps their sum with `x` in 64 bits. -/
private theorem three_izar_caps_add_lt_two_pow_64_of_le {x u : Nat} (le : x ≤ u)
    (room : u < 2 ^ 64 - 3 * (8192 * 10 ^ 9)) : 3 * (8192 * 10 ^ 9) + x < 2 ^ 64 := by
  omega

/-- On mainnet, three caps and an exit churn ceiling fit in 64 bits, given the supply bound.

The ceiling is the least churn `m`, plus the effective balances `e`, plus the increment `i`.

Here `b` is the sum of the balances and `p` that of the pending deposits. -/
theorem three_izar_caps_add_exit_ceiling_lt_two_pow_64 {m e i b p : Nat}
    (minimum : m ≤ 128 * 10 ^ 9) (increment : i ≤ 10 ^ 9) (ratio : e * 3 ≤ b * 4)
    (supply : b + p < 2 ^ 63) : 3 * (8192 * 10 ^ 9) + (m + e + i) < 2 ^ 64 := by
  -- Mainnet hysteresis keeps three times the effective balances within four times the balances.
  --
  -- With the balances below `2^63`, the effective balances are at most `4 * 2^63 / 3`.
  --
  -- That is about `1.23 * 10^19`, which leaves the room of three caps.
  exact three_izar_caps_add_lt_two_pow_64_of_le (u := 128 * 10 ^ 9 + 4 * 2 ^ 63 / 3 + 10 ^ 9)
    (by omega) (by decide)

end EthLib.Consensus
