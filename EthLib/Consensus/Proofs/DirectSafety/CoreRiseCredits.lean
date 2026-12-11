module

public import EthLib.Consensus.Proofs.DirectSafety.CoreRise
public import EthLib.Consensus.Proofs.DirectSafety.IntervalFunding

/-!
# Proofs: the rise of a core key from its gap and its credits

Along a run from a state reached from genesis, a key's effective balance rises by at most its gap
at the start, its balance above its effective balance, plus the credits that the run's replayed
balance events record for it (`Run.effective_rise_le_events`).

So a cap on each gap and a cap on each key's credits give the per-key rise cap
`RunKeyRiseUpTo`, with `riseOf v = gapOf v + creditOf v`.

Both caps read only the keys of a core that the later state reads, as `RunKeyRiseUpTo` does.

From an update input the rise is the rise from the end of its slot. The attesting-set update and
the stages after it keep the validators (`processEpoch_validators_of_attestingSetUpdate`).
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork}

/-- An assumption on the runs from a source: the gap of a core key is at most its `gapOf`.

At a state on a run from the source, before a later state that a run reaches by `high + 1`, a key
of a core that the later state reads has a balance at most `gapOf` above its effective balance.
-/
def RunKeyGapUpTo (config : Config) (checks : SignatureChecks)
    (source : BeaconState preset fork) (high : ℕ) (gapOf : ValidatorIndex → ℕ) : Prop :=
  ∀ start later : BeaconState preset fork,
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, start⟩) →
    Nonempty (Run config checks ⟨fork, start⟩ ⟨fork, later⟩) →
    (getCurrentEpoch later).toNat ≤ high + 1 →
    ∀ v, CoreKeyAt later v →
      actualBalanceAt ⟨fork, start⟩ v.toNat - effectiveAt ⟨fork, start⟩ v.toNat ≤ gapOf v

/-- An assumption on the runs from a source: the credits of a core key are at most its
`creditOf`.

Over a run from a state on a run from the source to a state by `high + 1`, the replayed balance
events credit a key of a core that the later state reads at most `creditOf`. -/
def RunKeyCreditUpTo (config : Config) (checks : SignatureChecks)
    (source : BeaconState preset fork) (high : ℕ) (creditOf : ValidatorIndex → ℕ) : Prop :=
  ∀ start later : BeaconState preset fork,
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, start⟩) →
    ∀ (run : Run config checks ⟨fork, start⟩ ⟨fork, later⟩) events,
      (getCurrentEpoch later).toNat ≤ high + 1 →
      run.balanceEvents high = .ok events →
      ∀ v, CoreKeyAt later v →
        (events.map fun e => coverageDelta false e.before e.after v.toNat).sum ≤ creditOf v

/-- The effective balance that the core reads is the one at the registry position. -/
theorem effectiveBalanceNat_eq_effectiveAt (state : BeaconState preset fork)
    (v : ValidatorIndex) : effectiveBalanceNat state v = effectiveAt ⟨fork, state⟩ v.toNat :=
  effectiveBalanceNat_eq_balanceAt state v

/-- A trace of epoch stages from a state ends at one state. -/
theorem _root_.EthLib.Consensus.EpochTrace.unique {σ ε : Type}
    {action : EpochStage → σ → Except ε σ} {ks : List EpochStage} {s t t' : σ}
    (one : EpochTrace action ks s t) (two : EpochTrace action ks s t') : t = t' := by
  induction one generalizing t' with
  | nil => cases two; rfl
  | cons first _ ih =>
    cases two with
    | cons first' rest' =>
      cases Except.ok.inj (first.symm.trans first')
      exact ih rest'

/-- The attesting-set update and the stages after it keep the validators.

So an update input has the validators of the end of its slot. -/
theorem processEpoch_validators_of_attestingSetUpdate {config : Config} {checks : SignatureChecks}
    {cached epoched update next : BeaconState preset fork}
    (epochOk : processEpoch config checks cached = .ok epoched)
    (trace : EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesBefore .attestingSetUpdate) cached update)
    (action : EpochStage.action config checks .attestingSetUpdate update = .ok next) :
    epoched.validators = update.validators := by
  obtain ⟨before, next', head, step, tail⟩ := processEpoch_cut .attestingSetUpdate epochOk
  obtain rfl := head.unique trace
  obtain rfl := Except.ok.inj (step.symm.trans action)
  have kept := EpochTrace.transport
    (R := fun a b : BeaconState preset fork => b.validators = a.validators)
    (fun _ => rfl) (fun one two => two.trans one) (fun k member a b computed => by
      have edge := EpochStage.action_cases.mp computed
      cases k
      case rewards | registry | slashings | pendingDeposits | pendingConsolidations
        | effectiveBalances => exact absurd member (by decide)
      all_goals exact (edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩).1)
    (EpochTrace.cons action tail)
  exact kept

/-- No fork follows PQ, so no upgrade is due at PQ. -/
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
  rw [effectiveBalanceNat_eq_effectiveAt, effectiveBalanceNat_eq_effectiveAt]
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
