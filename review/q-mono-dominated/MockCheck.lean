import EthLib.Consensus.Proofs.Transition.ConsolidationCappedRun
open EthLib EthLib.Consensus
namespace Mock
-- Copies of the RunBounds / ChainHolds / RunStep definitions the patch reads.
structure RunStart where
  supply : Nat
  effective : Nat
  load : Nat
  scores : Nat
  ceiling : Nat
  history : Nat
  depositChurn : Nat
  exitChurn : Nat
  slashed : Nat
def RunStart.exitStep (preset : Preset) (start : RunStart) (budget : Nat) : Nat :=
  budget / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + start.load + 1
structure ChainSpend where
  deposits : Nat
  load : Nat
instance : Zero ChainSpend := ⟨⟨0, 0⟩⟩
structure BlockStep where
  supply : Nat
  effective : Nat
  ceiling : Nat
  rewards : Nat
  departures : Nat
  cap : Nat
  whistle : Nat
  slashed : Nat
  allowance : ChainSpend
  reserve : ChainSpend
def RunStart.spend (start : RunStart) (spent : ChainSpend) : RunStart :=
  { start with
    supply := start.supply + spent.deposits
    load := start.load + 2 * spent.load }
@[simp] theorem RunStart.spend_zero (start : RunStart) : start.spend 0 = start := by
  cases start
  rfl
def RunStart.afterBlocks (start : RunStart) (step : BlockStep) (blocks : Nat) : RunStart :=
  { start with
    supply := start.supply + blocks * step.supply
    effective := start.effective + blocks * step.effective
    ceiling := start.ceiling + blocks * step.ceiling }
def RunStart.afterChain (start : RunStart) (step : BlockStep) (blocks elapsed : Nat) : RunStart :=
  { start.afterBlocks step blocks with
    supply := (start.afterBlocks step blocks).supply + (elapsed + 1) * step.rewards +
      step.departures + step.cap + step.whistle
    slashed := start.slashed + step.slashed }
def RunStart.mainnet (startEpoch : Nat) : RunStart :=
  { supply := 36 * 10 ^ 15, effective := 36 * 10 ^ 15, load := 2 ^ 22, scores := 0,
    ceiling := startEpoch + 2 ^ 20, history := 2 ^ 20, depositChurn := 36 * 10 ^ 15,
    exitChurn := 36 * 10 ^ 15, slashed := 36 * 10 ^ 15 }

variable {preset : Preset} {config : Config}

-- The tactic of the third component of ChainConditions.spend.
example {start : RunStart} {budget : Nat} {spent : ChainSpend}
    (this : epochConsolidationChargeAt preset config budget +
      preset.SLOTS_PER_EPOCH.toNat * blockChargeAt preset + 1 ≤ start.exitStep preset budget) :
    epochConsolidationChargeAt preset config budget +
      preset.SLOTS_PER_EPOCH.toNat * blockChargeAt preset + 1 ≤
        (start.spend spent).exitStep preset budget := by
  simp only [RunStart.exitStep, RunStart.spend] at this ⊢
  omega

-- consolidationDominated_atSpend.
example {start : RunStart} {step : BlockStep} {budget blocks elapsed : Nat} {spent : ChainSpend}
    (this : epochConsolidationChargeAt preset config budget +
      preset.SLOTS_PER_EPOCH.toNat * blockChargeAt preset + 1 ≤ start.exitStep preset budget) :
    epochConsolidationChargeAt preset config budget +
        preset.SLOTS_PER_EPOCH.toNat * blockChargeAt preset + 1 ≤
      ((start.afterChain step blocks elapsed).spend spent).exitStep preset budget := by
  simp only [RunStart.exitStep, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks]
    at this ⊢
  omega

-- consolidationDominated_at.
example {start : RunStart} {step : BlockStep} {budget blocks elapsed : Nat}
    (atSpend : ∀ spent : ChainSpend, epochConsolidationChargeAt preset config budget +
        preset.SLOTS_PER_EPOCH.toNat * blockChargeAt preset + 1 ≤
      ((start.afterChain step blocks elapsed).spend spent).exitStep preset budget) :
    epochConsolidationChargeAt preset config budget +
        preset.SLOTS_PER_EPOCH.toNat * blockChargeAt preset + 1 ≤
      (start.afterChain step blocks elapsed).exitStep preset budget := by
  have := atSpend 0
  rwa [RunStart.spend_zero] at this

-- consolidationDominated_mainnet.
theorem consolidationDominated_mainnet (startEpoch : Nat) :
    epochConsolidationChargeAt Preset.mainnet Config.mainnet (2 ^ 57) +
        Preset.mainnet.SLOTS_PER_EPOCH.toNat * blockChargeAt Preset.mainnet + 1 ≤
      (RunStart.mainnet startEpoch).exitStep Preset.mainnet (2 ^ 57) := by
  have step : (RunStart.mainnet startEpoch).exitStep Preset.mainnet (2 ^ 57) = 148309493 := by
    dsimp only [RunStart.exitStep, RunStart.mainnet]; decide
  rw [step]
  decide
#print axioms consolidationDominated_mainnet
end Mock
