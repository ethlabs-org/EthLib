module

public import EthLib.Consensus.Proofs.DirectSafety.CoreDrift

/-!
# Proofs: the effective-balance rise of the source's voters up to a horizon

From PQ the direct-safety drift reads the core (r1015 §4c).

Its gain charges every effective-balance rise of a voter that stays in the core, not only entry.

`RunUpdateRiseUpTo` is that charge as a reserve, the mirror of `RunUpdateFallUpTo`.

Over a window it is a total, as `fall` is.

Four sources raise a voter's effective balance at PQ:
1. rewards: the flag rewards of each epoch pass and the proposer's share of attestations.
   `replayRewards_credits_le_pq` weighs them 56 over the previous attesting set (r1021).
2. hysteresis rounding, once per key.
   An effective balance lags its balance by less than the upward band.
   The band is `INC * HYSTERESIS_UPWARD_MULTIPLIER / HYSTERESIS_QUOTIENT`.
3. top-up deposits, which the deposit churn bounds.
4. consolidation inflow.
   The consolidation queue books at most one epoch of capacity and one validator per epoch.
   This is r1025a.

The source of a consolidation loses what its target gains.

The loss side charges that loss separately, so nothing cancels.

This file states the reserve and carries a bound charged at an update to the source's weights.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork}

/-- An assumption on the runs from a source: its window voters gain little effective balance.

They gain at most `rise` by each update up to `high`.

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

/-! ## The rise per key

Gain charges entrants, and the boundary charges the voters that leave the core.

Both read the weights of a later reached state.

Their bounds hold at the weights of the update that adds or removes the voter.

So the charge is each key's rise from that update, or a reached state, to a later reached state.

Every key it charges at a reached state lies in a core that the state reads.

So the cap reads only those keys, and their caps sum once over a window. -/

/-- A state that a run from the source reaches by the epoch `high + 1`. -/
def ReachedUpTo (config : Config) (checks : SignatureChecks)
    (source state : BeaconState preset fork) (high : ℕ) : Prop :=
  Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) ∧
    (getCurrentEpoch state).toNat ≤ high + 1

/-- An update input by `high`, as in `UpdateInputUpTo`, and a later state.

A run reaches `later` from the end of the update's slot, by the epoch `high + 1`. -/
def UpdateInputBeforeUpTo (config : Config) (checks : SignatureChecks)
    (source update later : BeaconState preset fork) (high : ℕ) : Prop :=
  ∃ (state : BeaconState preset fork) (slotRun : AdvanceSlotRun config checks state) (next : _),
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) ∧
    (getCurrentEpoch state).toNat ≤ high ∧
    processEpoch config checks slotRun.cached = .ok slotRun.epoched ∧
    EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesBefore .attestingSetUpdate) slotRun.cached update ∧
    EpochStage.action config checks .attestingSetUpdate update = .ok next ∧
    Nonempty (Run config checks ⟨fork, slotRun.result⟩ ⟨fork, later⟩) ∧
    (getCurrentEpoch later).toNat ≤ high + 1

/-- An update input followed by a later state is an update input. -/
theorem UpdateInputBeforeUpTo.input {config : Config} {checks : SignatureChecks}
    {source update later : BeaconState preset fork} {high : ℕ}
    (input : UpdateInputBeforeUpTo config checks source update later high) :
    UpdateInputUpTo config checks source update high :=
  let ⟨state, slotRun, next, run, epoch, epoched, trace, action, _⟩ := input
  ⟨state, slotRun, next, run, epoch, epoched, trace, action⟩

/-- A key of a core that `y` reads, for its current or for its previous epoch.

Before PQ no state has a core, so no key is one. -/
def CoreKeyAt (y : BeaconState preset fork) (v : ValidatorIndex) : Prop :=
  if pq : .pq ≤ fork then
    (∃ s, getAttestingSet y pq (getCurrentEpoch y) = .ok s ∧ v ∈ s.core.data.toList) ∨
      (∃ s, getAttestingSet y pq (getPreviousEpoch y) = .ok s ∧ v ∈ s.core.data.toList)
  else False

/-- An assumption on the runs from a source: no core key gains more than its `riseOf`.

It caps each key of a core that the later state reads.

The rise runs from an update input by `high`, or from a reached state.

It runs to a state reached later by the epoch `high + 1`. -/
def RunKeyRiseUpTo (config : Config) (checks : SignatureChecks)
    (source : BeaconState preset fork) (high : ℕ) (riseOf : ValidatorIndex → ℕ) : Prop :=
  (∀ start later, ReachedUpTo config checks source start high →
    Nonempty (Run config checks ⟨fork, start⟩ ⟨fork, later⟩) →
    (getCurrentEpoch later).toNat ≤ high + 1 →
    ∀ v, CoreKeyAt later v → effectiveBalanceNat later v - effectiveBalanceNat start v ≤ riseOf v) ∧
  (∀ update later, UpdateInputBeforeUpTo config checks source update later high →
    ∀ v, CoreKeyAt later v → effectiveBalanceNat later v - effectiveBalanceNat update v ≤ riseOf v)

/-- A cap per key of total mass `m` on the keys that satisfy `P`.

Every set of such keys sums to at most `m`. -/
def KeyMassOn (P : ValidatorIndex → Prop) (f : ValidatorIndex → ℕ) (m : ℕ) : Prop :=
  ∀ T : Finset ValidatorIndex, (∀ v ∈ T, P v) → ∑ v ∈ T, f v ≤ m

/-- A set weighs at most its weight before plus the caps of its keys. -/
private theorem stake_le_add_caps {w w' f : ValidatorIndex → ℕ} {S : Finset ValidatorIndex}
    (cap : ∀ v ∈ S, w' v - w v ≤ f v) : stake w' S ≤ stake w S + ∑ v ∈ S, f v := by
  unfold stake
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v member => by have := cap v member; omega

/-- A set of core keys of a later reached state weighs there little more than earlier.

It weighs at most its weight at a reached state plus its caps. -/
theorem RunKeyRiseUpTo.stake_le {config : Config} {checks : SignatureChecks}
    {source start later : BeaconState preset fork} {high : ℕ} {riseOf : ValidatorIndex → ℕ}
    (rises : RunKeyRiseUpTo config checks source high riseOf)
    (reached : ReachedUpTo config checks source start high)
    (run : Nonempty (Run config checks ⟨fork, start⟩ ⟨fork, later⟩))
    (within : (getCurrentEpoch later).toNat ≤ high + 1) {S : Finset ValidatorIndex}
    (cored : ∀ v ∈ S, CoreKeyAt later v) :
    stake (effectiveBalanceNat later) S ≤
      stake (effectiveBalanceNat start) S + ∑ v ∈ S, riseOf v :=
  stake_le_add_caps fun v member => rises.1 start later reached run within v (cored v member)

/-- A set of core keys of a later reached state weighs there little more than at an update.

It weighs at most its weight at an update input plus its caps. -/
theorem RunKeyRiseUpTo.stake_le_update {config : Config} {checks : SignatureChecks}
    {source update later : BeaconState preset fork} {high : ℕ} {riseOf : ValidatorIndex → ℕ}
    (rises : RunKeyRiseUpTo config checks source high riseOf)
    (input : UpdateInputBeforeUpTo config checks source update later high)
    {S : Finset ValidatorIndex} (cored : ∀ v ∈ S, CoreKeyAt later v) :
    stake (effectiveBalanceNat later) S ≤
      stake (effectiveBalanceNat update) S + ∑ v ∈ S, riseOf v :=
  stake_le_add_caps fun v member => rises.2 update later input v (cored v member)

end EthLib.Consensus.Models.Network
