module

public import EthLib.Consensus.Proofs.DirectSafety.CoreDrift

/-!
# Proofs: the effective-balance rise of the source's voters up to a horizon

From PQ the direct-safety drift reads the core (r1015 §4c).

Its gain charges every effective-balance rise of a voter that stays in the core, not only entry.

`RunUpdateRiseUpTo` is that charge as a reserve, the mirror of `RunUpdateFallUpTo`.

Over a window it is a total, as `fall` is.

Four sources raise a voter's effective balance at PQ:
1. rewards: the flag rewards of each epoch pass (`replayRewards_credits_le_pq`, weight 56 over
   the previous attesting set, r1021) and the proposer's share of included attestations;
2. hysteresis rounding: an effective balance lags its balance by less than the upward band,
   `INC * HYSTERESIS_UPWARD_MULTIPLIER / HYSTERESIS_QUOTIENT`, once per key;
3. top-up deposits, which the deposit churn bounds;
4. consolidation inflow, which the consolidation queue books at most one epoch of capacity plus
   one validator into each epoch (r1025a).

The source of a consolidation loses what its target gains, but the loss side charges that loss
separately, so nothing cancels.

This file states the reserve and carries a bound charged at an update to the source's weights.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork}

/-- An assumption on the runs from a source: its window voters gain at most `rise` of effective
balance by each update up to `high`.

It is the mirror of `RunUpdateFallUpTo`, a total over the window. -/
def RunUpdateRiseUpTo (config : Config) (checks : SignatureChecks)
    (source : BeaconState preset fork) (high rise : ℕ) : Prop :=
  ∀ update, UpdateInputUpTo config checks source update high →
    balanceDrift update source (windowVoters source) ≤ rise

/-- A set of window voters weighs at an update at most its weight at the source plus `rise`. -/
theorem UpdateInputUpTo.stake_le_add_rise {config : Config} {checks : SignatureChecks}
    {source update : BeaconState preset fork} {high rise : ℕ}
    (input : UpdateInputUpTo config checks source update high)
    (rises : RunUpdateRiseUpTo config checks source high rise)
    {S : Finset ValidatorIndex} (voters : S ⊆ windowVoters source) :
    stake (effectiveBalanceNat update) S ≤ stake (effectiveBalanceNat source) S + rise := by
  have carried := stake_le_add_drift update source S
  have raised := (balanceDrift_mono update source voters).trans (rises update input)
  omega

end EthLib.Consensus.Models.Network
