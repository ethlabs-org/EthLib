import EthLib.Consensus.Transition.EpochUpdates

/-!
# Controls: the inflow factor of the effective-balance rises

Mainnet preset, one compounding validator well below its cap of 2048 ETH. Each step is one
balance write, a credit or a debit, followed by one update of its effective balance through
`updatedEffectiveBalance`, the only writer of an existing effective balance. These are constructed
balance sequences, not runs reached from genesis.

The threshold above is `U = (EFFECTIVE_BALANCE_INCREMENT / HYSTERESIS_QUOTIENT) *
HYSTERESIS_UPWARD_MULTIPLIER`, 1.25 ETH on mainnet. A fall resets the effective balance to the
balance rounded down, so it can leave a gap of almost one increment. A credit of just over
`U - EFFECTIVE_BALANCE_INCREMENT` (0.25 ETH) then lifts the effective balance by one increment.

`near_four_cycle` repeats that cycle twelve times: 12 ETH of rises for 3.000000024 ETH credited,
a ratio just under `HYSTERESIS_QUOTIENT / (HYSTERESIS_UPWARD_MULTIPLIER - HYSTERESIS_QUOTIENT)`,
which is 4. So no inflow factor below 4 bounds the rises, even with the start gap added.
-/

namespace EthLib.Consensus.HysteresisCycleControl

/-- The state of the ledger: balance, effective balance, gross rises and credits, in Gwei. -/
abbrev Ledger := Nat × Nat × Nat × Nat

/-- One balance write (`credit` or debit of `delta` Gwei), then one update of the effective
balance at the compounding cap of 2048 ETH. -/
def step (s : Ledger) (credit : Bool) (delta : Nat) : Except TransitionError Ledger := do
  let (balance, effective, rises, credits) := s
  let balance' := if credit then balance + delta else balance - delta
  let updated ← updatedEffectiveBalance Preset.mainnet (2 ^ 11 * 10 ^ 9)
    (UInt64.ofNat balance') (UInt64.ofNat effective)
  return (balance', updated.toNat, rises + (updated.toNat - effective),
    credits + (if credit then delta else 0))

/-- One cycle from a balance one Gwei above the threshold: a debit to one Gwei below the next
increment two increments down, so the effective balance falls by two increments, then a credit of
0.250000002 ETH, so it rises by one. -/
def cycle (s : Ledger) : Except TransitionError Ledger := do
  let (balance, effective, _, _) := s
  let s ← step s false (balance - (effective - 1000000001))
  step s true 250000002

def cycles : Nat → Ledger → Except TransitionError Ledger
  | 0, s => .ok s
  | n + 1, s => do cycles n (← cycle s)

/-- Twelve cycles from effective 40 ETH and balance 40.250000001 ETH: the effective balance ends at
28 ETH, the gross rises are 12 ETH and the credits 3.000000024 ETH. -/
theorem near_four_cycle :
    (cycles 12 (40250000001, 40000000000, 0, 0)).toOption =
      some (28250000001, 28000000000, 12000000000, 3000000024) := by
  decide +kernel

/-- The rises exceed the start gap (0.250000001 ETH) plus 3.9 times the credits. -/
theorem near_four_exceeds : 10 * 250000001 + 39 * 3000000024 < 10 * 12000000000 := by decide

/-- On mainnet the factor `HYSTERESIS_QUOTIENT / (HYSTERESIS_UPWARD_MULTIPLIER -
HYSTERESIS_QUOTIENT)` is 4 and `HYSTERESIS_UPWARD_MULTIPLIER / (HYSTERESIS_UPWARD_MULTIPLIER -
HYSTERESIS_QUOTIENT)` is 5. -/
theorem mainnet_factors :
    Preset.mainnet.HYSTERESIS_QUOTIENT.toNat /
        (Preset.mainnet.HYSTERESIS_UPWARD_MULTIPLIER.toNat -
          Preset.mainnet.HYSTERESIS_QUOTIENT.toNat) = 4 ∧
      Preset.mainnet.HYSTERESIS_UPWARD_MULTIPLIER.toNat /
        (Preset.mainnet.HYSTERESIS_UPWARD_MULTIPLIER.toNat -
          Preset.mainnet.HYSTERESIS_QUOTIENT.toNat) = 5 := by
  decide

end EthLib.Consensus.HysteresisCycleControl
