module

public import EthLib.Consensus.Proofs.DirectSafety.CoreDrift
public import EthLib.Consensus.Proofs.DirectSafety.IntervalFunding
import EthLib.Consensus.Proofs.Transition.ChainRoots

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

/-! ## The rise per key

Gain charges entrants, and the boundary charges the voters that leave the core. Both read the
weights of a later reached state, while their bounds hold at the weights of the update that adds
or removes the voter.

So the charge is each key's rise from that update, or from a reached state, to a later reached
state. A cap per key sums once over a window, as `RunKeyFallUpTo` does for the fall. -/

/-- A state that a run from the source reaches by the epoch `high + 1`. -/
def ReachedUpTo (config : Config) (checks : SignatureChecks)
    (source state : BeaconState preset fork) (high : ℕ) : Prop :=
  Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) ∧
    (getCurrentEpoch state).toNat ≤ high + 1

/-- An update input by `high`, as in `UpdateInputUpTo`, and a state `later` that a run reaches
from the end of the update's slot, by the epoch `high + 1`. -/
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

/-- An assumption on the runs from a source: no key gains more than its `riseOf`.

It reads every key, not only window voters. The rise runs from an update input by `high`, or
from a reached state, to a state reached later by the epoch `high + 1`. -/
def RunKeyRiseUpTo (config : Config) (checks : SignatureChecks)
    (source : BeaconState preset fork) (high : ℕ) (riseOf : ValidatorIndex → ℕ) : Prop :=
  (∀ start later, ReachedUpTo config checks source start high →
    Nonempty (Run config checks ⟨fork, start⟩ ⟨fork, later⟩) →
    (getCurrentEpoch later).toNat ≤ high + 1 →
    ∀ v, effectiveBalanceNat later v - effectiveBalanceNat start v ≤ riseOf v) ∧
  (∀ update later, UpdateInputBeforeUpTo config checks source update later high →
    ∀ v, effectiveBalanceNat later v - effectiveBalanceNat update v ≤ riseOf v)

/-- A cap per key of total mass `m`: every set of keys sums to at most `m`. -/
def KeyMass (f : ValidatorIndex → ℕ) (m : ℕ) : Prop :=
  ∀ T : Finset ValidatorIndex, ∑ v ∈ T, f v ≤ m

/-- A set weighs at most its weight before plus the caps of its keys. -/
private theorem stake_le_add_caps {w w' f : ValidatorIndex → ℕ} {S : Finset ValidatorIndex}
    (cap : ∀ v ∈ S, w' v - w v ≤ f v) : stake w' S ≤ stake w S + ∑ v ∈ S, f v := by
  unfold stake
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v member => by have := cap v member; omega

/-- Any set weighs at a later reached state at most its weight at a reached state plus its caps.
-/
theorem RunKeyRiseUpTo.stake_le {config : Config} {checks : SignatureChecks}
    {source start later : BeaconState preset fork} {high : ℕ} {riseOf : ValidatorIndex → ℕ}
    (rises : RunKeyRiseUpTo config checks source high riseOf)
    (reached : ReachedUpTo config checks source start high)
    (run : Nonempty (Run config checks ⟨fork, start⟩ ⟨fork, later⟩))
    (within : (getCurrentEpoch later).toNat ≤ high + 1) (S : Finset ValidatorIndex) :
    stake (effectiveBalanceNat later) S ≤
      stake (effectiveBalanceNat start) S + ∑ v ∈ S, riseOf v :=
  stake_le_add_caps fun v _ => rises.1 start later reached run within v

/-- Any set weighs at a later reached state at most its weight at an update input plus its caps.
-/
theorem RunKeyRiseUpTo.stake_le_update {config : Config} {checks : SignatureChecks}
    {source update later : BeaconState preset fork} {high : ℕ} {riseOf : ValidatorIndex → ℕ}
    (rises : RunKeyRiseUpTo config checks source high riseOf)
    (input : UpdateInputBeforeUpTo config checks source update later high)
    (S : Finset ValidatorIndex) :
    stake (effectiveBalanceNat later) S ≤
      stake (effectiveBalanceNat update) S + ∑ v ∈ S, riseOf v :=
  stake_le_add_caps fun v _ => rises.2 update later input v

/-! ## The rise of a key along a run, from its credits

At every fork a key's effective balance rises along a run by at most its excess balance at the
start plus the credits that the run's balance events record for it. -/

/-- Along a run from a reached state, a key's effective balance rises by at most its excess
balance at the start plus its replayed credits.

A key new in the run starts from nothing, and its admission is funded by its own credits. -/
theorem _root_.EthLib.Consensus.Run.effective_rise_le_events {config : Config}
    {checks : SignatureChecks} {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (shared : Run config checks g x)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (run : Run config checks x y) (high : ℕ)
    (endEpoch : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (DirectSafety.BalanceEvent preset)}
    (replayed : run.balanceEvents high = .ok events) (i : ℕ) :
    effectiveAt y i - effectiveAt x i ≤ (actualBalanceAt x i - effectiveAt x i) +
      (events.map fun e => DirectSafety.coverageDelta false e.before e.after i).sum := by
  have covered := DirectSafety.coverage_run_any_fork run high endEpoch replayed false i
  simp only [DirectSafety.coveragePath, Bool.false_eq_true, ↓reduceIte] at covered
  by_cases present : i < x.state.validators.data.size
  · have gain := effective_gain_from_balance run (shared.invariant genesis.invariant) i present
    omega
  · have join := joining_growth_from_admission shared run genesis delay i (by omega)
    omega

end EthLib.Consensus.Models.Network
