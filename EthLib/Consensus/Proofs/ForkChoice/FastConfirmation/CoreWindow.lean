module

public import EthLib.Consensus.Proofs.CoreDisplacement
public import EthLib.Consensus.Proofs.Transition.FfgStake
public import EthLib.Consensus.Proofs.Transition.Trace

/-!
# Proofs: the core terms of the near window, read over the runs from a source

From PQ a source voter can leave a later attesting set with no exit (r832).
`CoreDisplacement` bounds what one `update_core` removes, in the effective balances of the state
that it updates.
The window weighs the omitted voters at the source, so each removal carries to the source's
weights at the cost of the effective-balance drift between the two states.

This file names that drift over the runs from the source within four epochs, the same states
that `RunFallWithin` of `MarginDrift` reads, and carries a bound charged at a reached state back
to the source.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork}

/-- The validators active at the source's current epoch: `activeVoters` of
`HistoricalStatements`, by definition. -/
abbrev sourceVoters (source : BeaconState preset fork) : Finset ValidatorIndex :=
  (getActiveValidatorIndices source (getCurrentEpoch source)).toFinset

/-- The effective balance that `CoreDisplacement` reads is the one that the window reads. -/
theorem effectiveBalanceNat_eq_balanceAt (state : BeaconState preset fork)
    (index : ValidatorIndex) : effectiveBalanceNat state index = balanceAt state index.toNat := by
  unfold effectiveBalanceNat effectiveBalanceAt balanceAt getValidator
  cases state.validators.data[index.toNat]? <;> rfl

/-- The drift of a set is at most the drift of a set that holds it. -/
theorem balanceDrift_mono {fork' : Fork} (first : BeaconState preset fork)
    (second : BeaconState preset fork') {S T : Finset ValidatorIndex} (inside : S ⊆ T) :
    balanceDrift first second S ≤ balanceDrift first second T :=
  Finset.sum_le_sum_of_subset inside

/-- An assumption on the runs from a source: the source's voters lose at most `fall` of
effective balance, together, by any state that the runs reach within four epochs (r832).

It asks of the same states as `RunFallWithin`. Unlike it, it counts every voter of the source,
slashed or not in the later state, since the window omits both. -/
def RunEffectiveFallWithin (config : Config) (checks : SignatureChecks)
    (source : BeaconState preset fork) (fall : ℕ) : Prop :=
  ∀ state : BeaconState preset fork,
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) →
    (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4 →
    balanceDrift source state (sourceVoters source) ≤ fall

/-- A bound charged at a state that a run reaches within four epochs carries to the source's
weights: each set of source voters weighs at the source at most its weight there plus `fall`. -/
theorem stake_source_le_add_fall {config : Config} {checks : SignatureChecks}
    {source state : BeaconState preset fork} {fall : ℕ}
    (falls : RunEffectiveFallWithin config checks source fall)
    (run : Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩))
    (gap : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch source).toNat + 4)
    {S : Finset ValidatorIndex} (voters : S ⊆ sourceVoters source) :
    stake (fun v => balanceAt source v.toNat) S ≤
      stake (effectiveBalanceNat state) S + fall := by
  have carried := stake_le_add_drift source state S
  have dropped := (balanceDrift_mono source state voters).trans (falls state run gap)
  have weights : stake (effectiveBalanceNat source) S =
      stake (fun v => balanceAt source v.toNat) S := by
    unfold stake
    exact Finset.sum_congr rfl fun v _ => effectiveBalanceNat_eq_balanceAt source v
  omega

end EthLib.Consensus.Models.Network
