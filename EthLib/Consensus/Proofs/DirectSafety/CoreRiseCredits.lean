module

public import EthLib.Consensus.Proofs.DirectSafety.CoreRise
public import EthLib.Consensus.Proofs.DirectSafety.IntervalFunding

/-!
# Proofs: the rise of a core key from its gap and its credits

Take a run from a state reached from genesis (`Run.effective_rise_le_events`).

Along it, a key's effective balance rises by at most its gap at the start plus its credits.

The gap is its balance above its effective balance.

The credits are those that the run's replayed balance events record for it.

So a cap on each gap and on each key's credits gives the per-key rise cap `RunKeyRiseUpTo`.

Its cap is `riseOf v = gapOf v + creditOf v`.

Both caps read only the keys of a core that the later state reads, as `RunKeyRiseUpTo` does.

From an update input the rise is the rise from the end of its slot.

The attesting-set update and the stages after it keep the validators.

That is `processEpoch_validators_of_attestingSetUpdate`.

These are derived facts, not protocol rules.

The stage order is `process_epoch` of the PQ consensus spec.

`processEpochAltair` and `EpochStage.epochStages` follow it.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork}

/-- An assumption on the runs from a source: the gap of a core key is at most its `gapOf`.

Take a state on a run from the source, and a run from it to a later state.

The later state is at an epoch at most `high + 1`.

At the first state, a key of a core that the later state reads has a small gap.

Its balance is at most `gapOf` above its effective balance.
-/
def RunKeyGapUpTo (config : Config) (checks : SignatureChecks)
    (source : BeaconState preset fork) (high : ℕ) (gapOf : ValidatorIndex → ℕ) : Prop :=
  ∀ start later : BeaconState preset fork,
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, start⟩) →
    Nonempty (Run config checks ⟨fork, start⟩ ⟨fork, later⟩) →
    (getCurrentEpoch later).toNat ≤ high + 1 →
    ∀ v, CoreKeyAt later v →
      actualBalanceAt ⟨fork, start⟩ v.toNat - effectiveAt ⟨fork, start⟩ v.toNat ≤ gapOf v

/-- An assumption on the runs from a source: the credits of a core key are at most `creditOf`.

Take a state on a run from the source, and a run from it to a state by `high + 1`.

Its replayed balance events credit a key of a core that the later state reads.

They credit it at most `creditOf`. -/
def RunKeyCreditUpTo (config : Config) (checks : SignatureChecks)
    (source : BeaconState preset fork) (high : ℕ) (creditOf : ValidatorIndex → ℕ) : Prop :=
  ∀ start later : BeaconState preset fork,
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, start⟩) →
    ∀ (run : Run config checks ⟨fork, start⟩ ⟨fork, later⟩) events,
      (getCurrentEpoch later).toNat ≤ high + 1 →
      run.balanceEvents high = .ok events →
      ∀ v, CoreKeyAt later v →
        (events.map fun e => coverageDelta false e.before e.after v.toNat).sum ≤ creditOf v

/-- No fork follows PQ, so no upgrade is due at PQ.

A copy of the private `upgradeDue_of_pq` in ConsolidationMono, until that one is public. -/
private theorem upgradeDue_of_pq {config : Config} {x : ForkedBeaconState preset}
    (pq : .pq ≤ x.fork) : upgradeDue config x = false := by
  obtain ⟨fork, s⟩ := x
  dsimp only at pq
  cases fork <;> first
    | exact absurd pq (by decide)
    | simp [upgradeDue, Config.nextFork]

/-- A rise from a state on a run from the source is at most the gap and the credits. -/
private theorem rise_le_gap_credit {config : Config} {checks : SignatureChecks}
    {g : ForkedBeaconState preset} {source start later : BeaconState preset fork} {high : ℕ}
    {gapOf creditOf : ValidatorIndex → ℕ}
    (genesis : Genesis config checks g) (anchor : Run config checks g ⟨fork, source⟩)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (gaps : RunKeyGapUpTo config checks source high gapOf)
    (credits : RunKeyCreditUpTo config checks source high creditOf)
    (reached : Run config checks ⟨fork, source⟩ ⟨fork, start⟩)
    (run : Run config checks ⟨fork, start⟩ ⟨fork, later⟩)
    (within : (getCurrentEpoch later).toNat ≤ high + 1) (v : ValidatorIndex)
    (core : CoreKeyAt later v) :
    effectiveBalanceNat later v - effectiveBalanceNat start v ≤ gapOf v + creditOf v := by
  obtain ⟨events, replayed⟩ := run.balanceEvents_ok_any_fork high
  have rise := Run.effective_rise_le_events genesis (anchor.append reached) delay run high
    within replayed v.toNat
  have gap := gaps start later ⟨reached⟩ ⟨run⟩ within v core
  have credit := credits start later ⟨reached⟩ run events within replayed v core
  rw [effectiveBalanceNat_eq_balanceAt, effectiveBalanceNat_eq_balanceAt]
  change effectiveAt ⟨fork, later⟩ v.toNat - effectiveAt ⟨fork, start⟩ v.toNat ≤ _
  omega

/-- Caps on the gaps and the credits of core keys give the per-key rise cap.

The source is reached from genesis. -/
theorem RunKeyRiseUpTo.of_gaps_credits {config : Config} {checks : SignatureChecks}
    {g : ForkedBeaconState preset} {source : BeaconState preset fork} {high : ℕ}
    {gapOf creditOf : ValidatorIndex → ℕ}
    (genesis : Genesis config checks g) (anchor : Run config checks g ⟨fork, source⟩)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (gaps : RunKeyGapUpTo config checks source high gapOf)
    (credits : RunKeyCreditUpTo config checks source high creditOf) :
    RunKeyRiseUpTo config checks source high (fun v => gapOf v + creditOf v) := by
  refine ⟨fun start later reached run within v core => ?_,
    fun update later input v core => ?_⟩
  · exact rise_le_gap_credit genesis anchor delay gaps credits (Classical.choice reached.1)
      (Classical.choice run) within v core
  -- Before PQ no key is a core key.
  by_cases pq : .pq ≤ fork
  swap
  · simp [CoreKeyAt, pq] at core
  -- From an update input the rise is the rise from the end of its slot.
  obtain ⟨state, slotRun, next, ⟨reached⟩, -, epochOk, trace, action, ⟨run⟩, within⟩ := input
  have validators := processEpoch_validators_of_attestingSetUpdate epochOk trace action
  have slotOk : advanceSlotAcross config checks ⟨fork, state⟩ = .ok ⟨fork, slotRun.result⟩ := by
    have kept : processUpgrades config checks ⟨fork, slotRun.result⟩ =
        .ok ⟨fork, slotRun.result⟩ := by
      unfold processUpgrades
      rw [upgradeDue_of_pq (x := ⟨fork, slotRun.result⟩) pq]
      rfl
    unfold advanceSlotAcross
    rw [advanceSlot_eq_result slotRun]
    exact kept
  have rise := rise_le_gap_credit genesis anchor delay gaps credits
    (reached.snoc (.slot slotOk)) run within v core
  have same : effectiveBalanceNat slotRun.result v = effectiveBalanceNat update v := by
    simp only [effectiveBalanceNat, effectiveBalanceAt, getValidator, validators]
  rw [same] at rise
  exact rise

end EthLib.Consensus.Models.Network
