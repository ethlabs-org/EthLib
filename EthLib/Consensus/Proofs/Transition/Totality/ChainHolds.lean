module

public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
public import EthLib.Consensus.Proofs.Transition.OrbitSizes
public import EthLib.Consensus.Proofs.Transition.PqUnqueuedExit
public import EthLib.Consensus.Proofs.Transition.RegisteredEligible
public import EthLib.Consensus.Proofs.Transition.RingHolds
public import EthLib.Consensus.Proofs.Transition.RunAttestingSets
public import EthLib.Consensus.Proofs.Transition.SlashedExit
public import EthLib.Consensus.Proofs.Transition.TargetUpgrades
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.Totality.Departures
public import EthLib.Consensus.Proofs.Transition.Totality.FlagsActive
public import EthLib.Consensus.Proofs.Transition.Totality.PendingBlock
public import EthLib.Consensus.Proofs.Transition.Totality.PotentialBlock
public import EthLib.Consensus.Proofs.Transition.Totality.PotentialEpoch
public import EthLib.Consensus.Proofs.Transition.Totality.PotentialUpgrades
public import EthLib.Consensus.Proofs.Transition.Totality.PqQuietRun
public import EthLib.Consensus.Proofs.Transition.Totality.RunStep
public import EthLib.Consensus.Proofs.Transition.Totality.RunUpgrades
public import EthLib.Consensus.Proofs.Transition.Totality.Slot
public import EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock
public import EthLib.Consensus.Proofs.Transition.Totality.UpgradePqRun
import EthLib.Consensus.Proofs.Transition.FinalizedEpoch
import EthLib.Consensus.Proofs.Transition.PendingDepositActivity
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.UpgradeAttestingSets
import Std.Data.TreeSet.Lemmas

/-!
# Proofs: the facts that a chain of slots and blocks keeps

A chain alternates runs of slots and blocks.

Its states keep the invariant, the shape of the state and the bounds of a run.

A block may raise some of those bounds, by at most a fixed amount for each block.

The rewards that blocks pay for attestations raise the supply once in each epoch instead.

The rewards for the attestations of a validator that leaves the active set are charged once.

The deposits, the slashings and the load of the blocks are charged over the whole chain.

What a block spends of them moves from an allowance into the start of the bounds.

At most one block lands in each slot, so the slots since the start bound the number of blocks.

Each empty slot keeps these facts, and succeeds, under hypotheses on the state it reaches.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The bounds that blocks raise -/

/-- Amounts that blocks spend over a whole chain, or may still spend. -/
structure ChainSpend where
  /-- The Gwei of the deposits and the deposit requests. -/
  deposits : Nat
  /-- The rise of the validators plus the pending deposits. -/
  load : Nat

/-- Nothing spent. -/
instance : Zero ChainSpend := ⟨{ deposits := 0, load := 0 }⟩

/-- Two amounts spent, added field by field. -/
instance : Add ChainSpend :=
  ⟨fun s t => { deposits := s.deposits + t.deposits, load := s.load + t.load }⟩

/-- What is left of an amount after spending another, field by field, and at least zero. -/
instance : Sub ChainSpend :=
  ⟨fun s t => { deposits := s.deposits - t.deposits, load := s.load - t.load }⟩

/-- One amount is within another in each field. -/
instance : LE ChainSpend :=
  ⟨fun s t => s.deposits ≤ t.deposits ∧ s.load ≤ t.load⟩

/-- One amount is within another when each of its fields is. -/
theorem ChainSpend.le_def {s t : ChainSpend} :
    s ≤ t ↔ s.deposits ≤ t.deposits ∧ s.load ≤ t.load :=
  Iff.rfl

/-- Nothing spent has no deposits. -/
@[simp] theorem ChainSpend.zero_deposits : (0 : ChainSpend).deposits = 0 := rfl

/-- Nothing spent raises no load. -/
@[simp] theorem ChainSpend.zero_load : (0 : ChainSpend).load = 0 := rfl

/-- The deposits of a sum are the sum of the deposits. -/
@[simp] theorem ChainSpend.add_deposits (s t : ChainSpend) :
    (s + t).deposits = s.deposits + t.deposits := rfl

/-- The load of a sum is the sum of the loads. -/
@[simp] theorem ChainSpend.add_load (s t : ChainSpend) : (s + t).load = s.load + t.load := rfl

/-- The deposits left are the difference of the deposits. -/
@[simp] theorem ChainSpend.sub_deposits (s t : ChainSpend) :
    (s - t).deposits = s.deposits - t.deposits := rfl

/-- The load left is the difference of the loads. -/
@[simp] theorem ChainSpend.sub_load (s t : ChainSpend) : (s - t).load = s.load - t.load := rfl

/-- The amounts by which blocks may raise the bounds of a run.

Some are charged in each block, one in each epoch, and the rest over the whole chain.

The slashings are not charged: the whistle and slashed bounds cover all that a chain can slash. -/
structure BlockStep where
  /-- The rise of the balances plus the pending deposits in each block, beyond what it spends. -/
  supply : Nat
  /-- The rise of the sum of the effective balances in each block. -/
  effective : Nat
  /-- The rise of the exit ceiling in each block. -/
  ceiling : Nat
  /-- The rise of the supply in each epoch, from what its blocks pay for attestations.

  It does not count the attestations of the validators that leave the active set at the epoch. -/
  rewards : Nat
  /-- From PQ, the rise of the supply in each epoch beyond the issuance of the budget.

  Together, the budget's issuance and this allowance cover a sum (`PqIssuanceFits`).

  The sum is the slack issuance plus the smaller orbit bound.

  A chain before PQ may set it to 0. -/
  epochOrbit : Nat
  /-- A bound on what the whole chain pays for the attestations of validators that leave. -/
  departures : Nat
  /-- A bound on what one block may pay for attestations, at the budget. -/
  cap : Nat
  /-- From PQ, a bound on the weight of the orbit's flags, which the rewards and the cap cover.

  A chain reads it only at a PQ block, so a chain before PQ may set it to 0. -/
  orbit : Nat
  /-- A bound on the whistleblower rewards of the whole chain and one more block. -/
  whistle : Nat
  /-- A bound on the rise of the slashed balances over the whole chain and one more block. -/
  slashed : Nat
  /-- What the blocks of the chain may still spend, in all. -/
  allowance : ChainSpend
  /-- What one more block may spend beyond the allowance, which the conditions of a chain cover. -/
  reserve : ChainSpend

/-- The block step that raises no bound. -/
def BlockStep.zero : BlockStep :=
  { supply := 0, effective := 0, ceiling := 0, rewards := 0, epochOrbit := 0, departures := 0,
    cap := 0, orbit := 0, whistle := 0, slashed := 0, allowance := 0, reserve := 0 }

/-- The block step after some blocks spent part of its allowance. -/
def BlockStep.spend (step : BlockStep) (spent : ChainSpend) : BlockStep :=
  { step with allowance := step.allowance - spent }

/-- Spending one amount and then another leaves what spending their sum leaves. -/
theorem ChainSpend.sub_sub (whole first second : ChainSpend) :
    whole - first - second = whole - (first + second) := by
  obtain ⟨_, _⟩ := whole
  obtain ⟨_, _⟩ := first
  obtain ⟨_, _⟩ := second
  show ChainSpend.mk _ _ = ChainSpend.mk _ _
  simp only [ChainSpend.mk.injEq, ChainSpend.sub_deposits, ChainSpend.sub_load,
    ChainSpend.add_deposits, ChainSpend.add_load]
  omega

/-- Spending nothing leaves the step unchanged. -/
@[simp] theorem BlockStep.spend_zero (step : BlockStep) : step.spend 0 = step := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, _⟩ := step
  simp only [BlockStep.spend, BlockStep.mk.injEq, and_true, true_and]
  show ChainSpend.mk _ _ = ChainSpend.mk _ _
  simp

/-- Spending twice is spending the sum. -/
theorem BlockStep.spend_spend (step : BlockStep) (first second : ChainSpend) :
    (step.spend first).spend second = step.spend (first + second) := by
  simp only [BlockStep.spend, ChainSpend.sub_sub]

/-- The bounds at the start of a run, raised by what some blocks spend.

The supply rises by the deposits.

The load rises by twice its rise, its weight before Electra. -/
def RunStart.spend (start : RunStart) (spent : ChainSpend) : RunStart :=
  { start with
    supply := start.supply + spent.deposits
    load := start.load + 2 * spent.load }

/-- Spending nothing leaves the start unchanged. -/
@[simp] theorem RunStart.spend_zero (start : RunStart) : start.spend 0 = start := by
  cases start
  simp [RunStart.spend]

/-- Spending twice is spending the sum. -/
theorem RunStart.spend_spend (start : RunStart) (first second : ChainSpend) :
    (start.spend first).spend second = start.spend (first + second) := by
  simp only [RunStart.spend, ChainSpend.add_deposits, ChainSpend.add_load, Nat.mul_add]
  congr 1 <;> omega

/-- The bounds at the start of a run, raised by some number of blocks. -/
def RunStart.afterBlocks (start : RunStart) (step : BlockStep) (blocks : Nat) : RunStart :=
  { start with
    supply := start.supply + blocks * step.supply
    effective := start.effective + blocks * step.effective
    ceiling := start.ceiling + blocks * step.ceiling }

/-- Blocks that raise no bound leave the start unchanged. -/
theorem RunStart.afterBlocks_zero (start : RunStart) (blocks : Nat) :
    start.afterBlocks BlockStep.zero blocks = start := by
  cases start
  simp [RunStart.afterBlocks, BlockStep.zero]

/-- One more block adds the step to the supply, effective and ceiling bounds.

The other fields of the start stay as they are. -/
theorem RunStart.afterBlocks_succ (start : RunStart) (step : BlockStep) (blocks : Nat) :
    start.afterBlocks step (blocks + 1) =
      { start.afterBlocks step blocks with
        supply := (start.afterBlocks step blocks).supply + step.supply
        effective := (start.afterBlocks step blocks).effective + step.effective
        ceiling := (start.afterBlocks step blocks).ceiling + step.ceiling } := by
  simp only [RunStart.afterBlocks, Nat.add_mul, Nat.one_mul, Nat.add_assoc]

/-- The bounds at the start of a run, raised by some blocks, epochs and the slashings of a chain.

The supply rises by the rewards of each epoch so far and of the current one.

It also rises by the departure bound, the cap of one block and the whistle bound.

The slashed balances rise by the slashed bound. -/
def RunStart.afterChain (start : RunStart) (step : BlockStep) (blocks elapsed : Nat) : RunStart :=
  { start.afterBlocks step blocks with
    supply := (start.afterBlocks step blocks).supply +
      (elapsed + 1) * (step.rewards + step.epochOrbit) + step.departures + step.cap + step.whistle
    slashed := start.slashed + step.slashed }

/-- Blocks that raise no bound leave the start unchanged, after any number of epochs. -/
theorem RunStart.afterChain_zero (start : RunStart) (blocks elapsed : Nat) :
    start.afterChain BlockStep.zero blocks elapsed = start := by
  cases start
  simp [RunStart.afterChain, RunStart.afterBlocks, BlockStep.zero]

/-- Spending before the blocks and the epochs is spending after them. -/
theorem RunStart.spend_afterChain (step : BlockStep) (start : RunStart)
    (spent : ChainSpend) (blocks elapsed : Nat) :
    (start.spend spent).afterChain (step.spend spent) blocks elapsed =
      (start.afterChain step blocks elapsed).spend spent := by
  simp only [RunStart.spend, RunStart.afterChain, RunStart.afterBlocks, BlockStep.spend]
  congr 1
  omega

/-- The bounds of a run hold for a start with larger bounds on the supply and the slashings. -/
theorem RunBounded.raise {fork : Fork} {state : BeaconState preset fork}
    {start : RunStart} {budget elapsed : Nat}
    (holds : RunBounded config start budget elapsed state) {supply slashed : Nat}
    (supplyLe : start.supply ≤ supply) (slashedLe : start.slashed ≤ slashed) :
    RunBounded config { start with supply := supply, slashed := slashed } budget elapsed state := by
  refine ⟨?_, ?_, holds.load, holds.scores, holds.exits, holds.queue, holds.consolidations,
    holds.roots, holds.summaries, holds.depositChurn, holds.exitChurn, holds.consolidationChurn,
    holds.consolidationQueue,
    holds.slashed.trans slashedLe, holds.coreEntry, holds.builderWithdrawals, holds.builders,
    holds.partialWithdrawals⟩
  · have := holds.supply
    dsimp only
    omega
  · -- The ratio of the hysteresis reads the bound on the supply, which only grows.
    rcases holds.effective with low | ratio
    · exact Or.inl low
    · exact Or.inr (ratio.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right supplyLe _)))

/-- The bounds of a run hold for a start with a larger bound on the supply. -/
theorem RunBounded.raiseSupply {fork : Fork} {state : BeaconState preset fork}
    {start : RunStart} {budget elapsed : Nat}
    (holds : RunBounded config start budget elapsed state) {supply : Nat}
    (le : start.supply ≤ supply) :
    RunBounded config { start with supply := supply } budget elapsed state :=
  holds.raise le (Nat.le_refl _)

/-- The bounds of a run raised by a chain hold with the rewards of more epochs. -/
theorem RunBounded.afterChain_mono {fork : Fork} {state : BeaconState preset fork}
    {start : RunStart} {step : BlockStep} {budget blocks elapsed later counted : Nat}
    (holds : RunBounded config (start.afterChain step blocks elapsed) budget counted state)
    (le : elapsed ≤ later) :
    RunBounded config (start.afterChain step blocks later) budget counted state :=
  holds.raiseSupply (by
    have := Nat.mul_le_mul_right (step.rewards + step.epochOrbit) (Nat.add_le_add_right le 1)
    simp only [RunStart.afterChain]
    omega)

/-- The most blocks in the first epoch of a run and the epochs after it, one in each slot. -/
def Preset.chainBlocks (preset : Preset) (epochs : Nat) : Nat :=
  (epochs + 1) * preset.SLOTS_PER_EPOCH.toNat

/-- The bounds at the start of a chain, raised by the most that the chain and one more block reach.

They count the most blocks, the rewards of the epochs, the allowance and the reserve.

They also count the departure bound, the cap of one block and the whistle bound in the supply.

They count the slashed bound in the slashed balances.

The rewards count two epochs more than the epochs after the first one.

One is the first epoch, and one is the epoch after a block, where the bound on its own cap reads. -/
def RunStart.chainTop (start : RunStart) (preset : Preset) (step : BlockStep) (epochs : Nat) :
    RunStart :=
  (start.afterChain step (preset.chainBlocks epochs) (epochs + 1)).spend
    (step.allowance + step.reserve)

/-- Spending part of the allowance moves it into the start, and keeps the top of the chain. -/
theorem RunStart.chainTop_spend (start : RunStart) (preset : Preset) (step : BlockStep)
    (epochs : Nat) {spent : ChainSpend} (within : spent ≤ step.allowance) :
    (start.spend spent).chainTop preset (step.spend spent) epochs =
      start.chainTop preset step epochs := by
  obtain ⟨deposits, load⟩ := within
  simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks,
    BlockStep.spend, ChainSpend.add_deposits, ChainSpend.add_load,
    ChainSpend.sub_deposits, ChainSpend.sub_load]
  congr 1 <;> omega

/-- A bound on the potential of a chain without the slashed balances, plus their rise.

It does not count the whistleblower rewards.

It counts the start of the supply, the allowance of deposits and the most blocks.

It counts the rewards and the issuance of each epoch after the first, and of one more.

That one more epoch covers the weight of the flags.

It counts the departure bound, for the validators that leave the active set.

It also counts twice the budget.

One covers the effective balances when the chain starts, one what the upgrade to Electra queues.

From Izar it also counts what the upgrade to Izar can add for the largest registry of the chain. -/
def RunStart.potentialTop (start : RunStart) (preset : Preset) (step : BlockStep)
    (budget epochs : Nat) (fork : Fork) : Nat :=
  start.supply + step.allowance.deposits + preset.chainBlocks epochs * step.supply +
    (epochs + 1) * (step.rewards + step.epochOrbit + preset.epochIssuanceBeforeAltair budget) +
      step.departures + 2 * budget +
        if .izar ≤ fork then izarPotentialRise preset (start.load + 2 * step.allowance.load) else 0

/-- Spending part of the allowance moves it into the start, and keeps the top of the potential. -/
theorem RunStart.potentialTop_spend (start : RunStart) (preset : Preset) (step : BlockStep)
    (budget epochs : Nat) (fork : Fork) {spent : ChainSpend} (within : spent ≤ step.allowance) :
    (start.spend spent).potentialTop preset (step.spend spent) budget epochs fork =
      start.potentialTop preset step budget epochs fork := by
  obtain ⟨deposits, loads⟩ := within
  have load : (start.spend spent).load + 2 * (step.spend spent).allowance.load =
      start.load + 2 * step.allowance.load := by
    simp only [RunStart.spend, BlockStep.spend, ChainSpend.sub_load]
    omega
  unfold RunStart.potentialTop
  rw [load]
  simp only [RunStart.spend, BlockStep.spend, ChainSpend.sub_deposits]
  omega

/-- The conditions on a chain of slots and blocks that make each of its epochs and upgrades succeed.

They are the conditions of a run, at the most that the chain and one more block reach.

The exit ceiling at the start must still cover the first epoch, with no block. -/
structure ChainConditions (preset : Preset) (config : Config) (start : RunStart)
    (step : BlockStep) (budget epochs lastEpoch : Nat) : Prop where
  /-- The conditions of a run, at the most that the chain and one more block reach. -/
  run : RunConditions preset config (start.chainTop preset step epochs) budget epochs lastEpoch
  /-- The exit ceiling at the start covers the first epoch, plus one and the longest lookahead. -/
  firstStart : lastEpoch - epochs + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ start.ceiling
  /-- From PQ, the consolidation charge of an epoch at the budget fits one step of the exit ceiling.

  It reads the step at the start, the smallest along the chain, since the load only grows. -/
  consolidationFits : epochConsolidationChargeAt preset config budget ≤ start.exitStep preset budget

/-- The conditions of a chain still hold after its blocks spent part of the allowance. -/
theorem ChainConditions.spend {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch : Nat}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    {spent : ChainSpend} (within : spent ≤ step.allowance) :
    ChainConditions preset config (start.spend spent) (step.spend spent) budget epochs
      lastEpoch :=
  ⟨(start.chainTop_spend preset step epochs within).symm ▸ conditions.run, conditions.firstStart,
    by
      have := conditions.consolidationFits
      simp only [RunStart.exitStep, RunStart.spend] at this ⊢
      omega⟩

/-- The conditions of a chain hold for its start raised by blocks, rewards and some spending.

The blocks are at most the most blocks of the chain.

The epochs are at most one more than the epochs after the first one.

The spending is at most the allowance plus the reserve. -/
theorem ChainConditions.atSpend {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch blocks elapsed : Nat}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (within : blocks ≤ preset.chainBlocks epochs) (early : elapsed ≤ epochs + 1)
    {spent : ChainSpend} (spentLe : spent ≤ step.allowance + step.reserve) :
    RunConditions preset config ((start.afterChain step blocks elapsed).spend spent)
      budget epochs lastEpoch := by
  have run := conditions.run
  obtain ⟨depositsLe, loadLe⟩ := spentLe
  -- Each raised bound is monotone in the number of blocks, the epochs and the spending.
  have raised : ∀ base rise, base + blocks * rise ≤ base + preset.chainBlocks epochs * rise :=
    fun base rise => Nat.add_le_add_left (Nat.mul_le_mul_right rise within) base
  have supply : ((start.afterChain step blocks elapsed).spend spent).supply ≤
      (start.chainTop preset step epochs).supply := by
    have := raised start.supply step.supply
    have := Nat.mul_le_mul_right (step.rewards + step.epochOrbit) (Nat.succ_le_succ early)
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks,
      Nat.succ_eq_add_one] at this ⊢
    omega
  have effective := raised start.effective step.effective
  have load : ((start.afterChain step blocks elapsed).spend spent).load ≤
      (start.chainTop preset step epochs).load := by
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks]
    omega
  have ceiling := raised start.ceiling step.ceiling
  have slashed : ((start.afterChain step blocks elapsed).spend spent).slashed ≤
      (start.chainTop preset step epochs).slashed := by
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks]
    omega
  have exitStep :
      ((start.afterChain step blocks elapsed).spend spent).exitStep preset budget ≤
        (start.chainTop preset step epochs).exitStep preset budget := by
    unfold RunStart.exitStep
    exact Nat.add_le_add_right (Nat.add_le_add_left load _) _
  have exitRoom := run.exitRoom
  have headroomRoom := run.headroomRoom
  have loadRoom := run.loadRoom
  unfold RunStart.ceilingAt at exitRoom headroomRoom
  exact { run with
    effectiveStart := le_trans (max_le_max le_rfl effective) run.effectiveStart
    supplyRatio := le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right supply _))
      run.supplyRatio
    supplyRoom := lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right supply _) _)
      run.supplyRoom
    firstStart := le_trans conditions.firstStart (Nat.le_add_right _ _)
    exitRoom := lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add ceiling (Nat.mul_le_mul_left epochs exitStep)) exitStep)
      _) _) exitRoom
    headroomRoom := lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add ceiling (Nat.mul_le_mul_left epochs exitStep)) exitStep)
      _) _) headroomRoom
    slashed := fun fork => lt_of_le_of_lt (Nat.mul_le_mul_right _ slashed) (run.slashed fork)
    load := ⟨le_trans load run.load.1, le_trans load run.load.2.1, le_trans load run.load.2.2⟩
    loadRoom := ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ load) loadRoom.1,
      lt_of_le_of_lt (Nat.mul_le_mul_left _ load) loadRoom.2.1,
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ load)) loadRoom.2.2⟩ }

/-- The conditions of a chain hold for its start raised by blocks and the rewards of epochs.

The blocks are at most the most blocks of the chain.

The epochs are at most one more than the epochs after the first one. -/
theorem ChainConditions.at {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch blocks elapsed : Nat}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (within : blocks ≤ preset.chainBlocks epochs) (early : elapsed ≤ epochs + 1) :
    RunConditions preset config (start.afterChain step blocks elapsed) budget epochs lastEpoch := by
  have run := conditions.atSpend within early (spent := 0) ⟨Nat.zero_le _, Nat.zero_le _⟩
  rwa [RunStart.spend_zero] at run

/-- The consolidation charge of an epoch fits the step at every start that the chain reaches.

Blocks and epochs keep the load, and spending only raises it, so the step only grows. -/
theorem ChainConditions.consolidationFits_atSpend {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch : Nat}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (blocks elapsed : Nat) (spent : ChainSpend) :
    epochConsolidationChargeAt preset config budget ≤
      ((start.afterChain step blocks elapsed).spend spent).exitStep preset budget := by
  have := conditions.consolidationFits
  simp only [RunStart.exitStep, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks]
    at this ⊢
  omega

/-- The consolidation charge of an epoch fits the step after blocks and epochs, with no spending.
-/
theorem ChainConditions.consolidationFits_at {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch : Nat}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (blocks elapsed : Nat) :
    epochConsolidationChargeAt preset config budget ≤
      (start.afterChain step blocks elapsed).exitStep preset budget := by
  have := conditions.consolidationFits_atSpend blocks elapsed 0
  rwa [RunStart.spend_zero] at this

/-- The conditions of a run are those of a chain whose blocks raise no bound. -/
theorem RunConditions.toChain {start : RunStart} {budget epochs lastEpoch : Nat}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (consolidation : epochConsolidationChargeAt preset config budget ≤
      start.exitStep preset budget) :
    ChainConditions preset config start BlockStep.zero budget epochs lastEpoch := by
  refine ⟨?_, conditions.firstStart, consolidation⟩
  have zero : BlockStep.zero.allowance + BlockStep.zero.reserve = 0 := rfl
  rw [RunStart.chainTop, zero, RunStart.spend_zero, RunStart.afterChain_zero]
  exact conditions

/-- On mainnet at a budget of `2^57`, the consolidation charge of an epoch fits the step.

It is 4 521 007 against a step of 148 309 493, at the start of `runConditions_mainnet`. -/
theorem consolidationFits_mainnet (startEpoch : Nat) :
    epochConsolidationChargeAt Preset.mainnet Config.mainnet (2 ^ 57) ≤
      (RunStart.mainnet startEpoch).exitStep Preset.mainnet (2 ^ 57) := by
  have step : (RunStart.mainnet startEpoch).exitStep Preset.mainnet (2 ^ 57) = 148309493 := by
    dsimp only [RunStart.exitStep, RunStart.mainnet]; decide
  rw [step]
  decide

/-! ## The facts of a chain -/

/-- What a validator that leaves the active set costs the chain at most, once.

It is the bound on the weight of its flags over 448, rounded up.

The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.

The Altair beacon chain specification sets these weights, §Constants, Incentivization weights. -/
def Preset.departureReward (preset : Preset) (fork : Fork) : Nat :=
  (preset.departureWeight fork + 447) / 448

/-- The departure allowance keeps the larger cap and the flag weights never decrease. -/
private theorem departureReward_mono {first last : Fork} (le : first ≤ last) :
    preset.departureReward first ≤ preset.departureReward last := by
  unfold Preset.departureReward Preset.departureWeight
  apply Nat.div_le_div_right
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul_right
    apply Nat.div_le_div_right
    apply Nat.sub_le_sub_right
    apply Nat.add_le_add_right
    by_cases izar : Fork.izar ≤ first
    · rw [preset.largestCapAt_of_izar izar, preset.largestCapAt_of_izar (Nat.le_trans izar le)]
    · rw [preset.largestCapAt_of_lt_izar (Nat.lt_of_not_le izar), Nat.max_self]
      exact Nat.le_max_left _ _
  unfold flagWeightTotal
  by_cases pq : Fork.pq ≤ first
  · have late : Fork.pq ≤ last := Nat.le_trans pq le
    simp only [pq, late, ↓reduceIte, Nat.le_refl]
  · simp only [pq, ↓reduceIte]
    split <;> decide

/-- What the slashings of a chain have charged so far, and the bounds that it keeps.

The whistleblower rewards so far are `whistled`, and the rise of the slashed balances `raised`.

In an epoch, the blocks pay at most the weight of the flags over 448 for attestations.

So the supply and the potential count that weight, capped.

The cap is the rewards of one epoch, plus a share for each validator that leaves at the epoch.

Those that left in past epochs count in the bound so far.

The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.

The Altair beacon chain specification sets these weights, §Constants, Incentivization weights. -/
structure ChainCharge (config : Config) (start : RunStart) (step : BlockStep)
    (budget startEpoch blocks : Nat)
    {fork : Fork} (state : BeaconState preset fork) (whistled raised : Nat) : Prop where
  /-- A whistleblower reward is at most the slashed effective balance over 512.

  The Phase 0 beacon chain specification sets 512, §Presets, Rewards and penalties. -/
  quotient : 512 * whistled ≤ raised
  /-- The slashed balances are within their start plus their rise. -/
  slashed : slashedBalanceSum state ≤ start.slashed + raised
  /-- Times 448, the supply is within the bound so far times 448, plus the capped weight.

  The bound so far counts the blocks, and the rewards and the issuance of the past epochs.

  It also counts the whistleblower rewards so far, and a share for each validator that left. -/
  supply : 448 * (balanceSum state + pendingDepositSum state) ≤
    448 * ((start.afterBlocks step blocks).supply + ((getCurrentEpoch state).toNat - startEpoch) *
      (step.rewards + step.epochOrbit + preset.epochIssuanceBeforeAltair budget) + whistled +
        preset.departureReward fork * departedSince state startEpoch) +
    min (flagRewardWeight preset (blockPerIncrement preset config state) state +
        orbitFlagWeight preset (blockPerIncrement preset config state) state)
      (448 * (step.rewards +
        preset.departureReward fork * departingAt state (getCurrentEpoch state).toNat))
  /-- Times 448, the potential without the slashed balances, plus their rise, is within a bound.

  The bound is that of the supply plus twice the budget, times 448, plus the capped weight.

  Before Electra the left side also counts the budget, for what the upgrade to Electra queues.

  From Izar the bound also counts what the upgrade to Izar can add for each validator. -/
  potential : 448 * (sharedPotential state (getCurrentEpoch state).toNat + raised +
      if fork < .pectra then budget else 0) ≤
    448 * ((start.afterBlocks step blocks).supply + 2 * budget +
      (if .izar ≤ fork then izarPotentialRise preset start.load else 0) +
      ((getCurrentEpoch state).toNat - startEpoch) *
        (step.rewards + step.epochOrbit + preset.epochIssuanceBeforeAltair budget) + whistled +
          preset.departureReward fork * departedSince state startEpoch) +
    min (flagRewardWeight preset (blockPerIncrement preset config state) state +
        orbitFlagWeight preset (blockPerIncrement preset config state) state)
      (448 * (step.rewards +
        preset.departureReward fork * departingAt state (getCurrentEpoch state).toNat))

/-- The facts that each state of a chain of slots and blocks keeps.

The chain starts at a given epoch, and the bounds count the epochs since then.

They start from the bounds of the run, raised by the blocks of the chain so far.

The supply is also raised by the rewards that blocks pay for attestations, once in each epoch. -/
structure ChainHolds (config : Config) (start : RunStart) (step : BlockStep)
    (budget startEpoch blocks : Nat) {fork : Fork} (state : BeaconState preset fork) : Prop where
  /-- The state is at the first epoch of the chain or later. -/
  started : startEpoch ≤ (getCurrentEpoch state).toNat
  /-- The state keeps the invariant of the state transition. -/
  invariant : Invariant state
  /-- The state keeps its shape. -/
  shaped : Shaped state
  -- Before Altair, the pending attestations are as block processing stored and checked them.
  /-- Each pending attestation has its slot in its epoch, a nonzero delay, and a known proposer. -/
  wellFormed : PendingWellFormed state
  /-- The committee and the signers of each pending attestation succeed. -/
  resolved : PendingResolved state
  /-- In the first two epochs after genesis, the two justified checkpoints are equal. -/
  early : JustifiedEarly state
  /-- Each pending attestation has the target and the source that its block checked. -/
  voted : PendingVoted Set.univ state
  -- At most one block lands in each slot, so the slots since the start bound the number of blocks.
  /-- The blocks so far are at most one for each slot since the start of the first epoch. -/
  counted : blocks ≤ state.slot.toNat + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat
  /-- The bounds hold after the epochs since the first one.

  They are raised by the blocks so far, and by the rewards of those epochs and the current one. -/
  bounded : RunBounded config
    (start.afterChain step blocks ((getCurrentEpoch state).toNat - startEpoch)) budget
    ((getCurrentEpoch state).toNat - startEpoch) state
  -- In an epoch, the blocks pay at most the rise of the weight of the flags, over 448.
  --
  -- That weight starts at zero or more, so the rises add up to at most the weight now.
  --
  -- The bounds then count the rewards of the past epochs, and not the current one.
  --
  -- The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.
  --
  -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
  /-- Some whistleblower rewards and some rise of the slashed balances bound the slashings so far.

  The supply and the potential stay within the bounds that they raise. -/
  charged : ∃ whistled raised,
    ChainCharge config start step budget startEpoch blocks state whistled raised
  /-- Each slashed validator has an assigned exit. -/
  exiting : SlashedExitAssigned state
  /-- The pending consolidations are ordered, and each names two different validators. -/
  queued : PendingConsolidationsSound config state
  /-- Each validator with a participation flag set is active at the epoch of the flag. -/
  flagged : FlagsActive state
  /-- At Heze each registration has execution credentials and each owner occurs once. -/
  registrations : ∀ (heze : .hegota ≤ fork) (before : fork < .izar),
    RegistrationsReachable state ⟨heze, before⟩
  /-- From PQ the attesting sets are well formed:

  - no repeats;
  - members in the registry and active at the epoch of their set;
  - each set with a member near the current epoch. -/
  sets : AttestingSetsWellFormed state
  /-- Each pool fits the registry and each orbit draws as many members as fit. -/
  orbitSizes : OrbitSizes config state
  /-- From PQ the ring holds exactly the sets of the window around the current epoch. -/
  ring : RingHolds state (getCurrentEpoch state).toNat
  /-- The state does not have the tag `.izar`.

  No upgrade returns that tag (`upgradeNext_fork_ne_izar`), and genesis has the tag of Phase 0.

  So this holds at every state that a run from genesis reaches. -/
  scheduled : fork ≠ .izar

/-- Each stored candidate count fits the registry. -/
theorem ChainHolds.setsCounted
    (holds : ChainHolds config start step budget startEpoch blocks state) :
    AttestingSetsCounted state := fun pq e set ok => (holds.orbitSizes pq e set ok).1

/-- Before any block, the slashings of a chain have charged nothing. -/
theorem ChainCharge.zero
    -- The start of the bounds, the block step, the budget and the first epoch of the chain.
    {start : RunStart} {step : BlockStep} {budget startEpoch : Nat}
    {fork : Fork} {state : BeaconState preset fork}
    -- The supply is within the start plus the issuance of the epochs since the first one.
    (supplied : balanceSum state + pendingDepositSum state ≤
      start.supply + ((getCurrentEpoch state).toNat - startEpoch) *
        preset.epochIssuanceBeforeAltair budget)
    -- The slashed balances are within the start.
    (slashed : slashedBalanceSum state ≤ start.slashed)
    -- Each validator has a balance.
    (matched : BalancesMatch state)
    -- The effective balances are within the budget.
    (budgeted : effectiveBalanceSum state ≤ budget) :
    -- With no block, no whistleblower reward and no rise of the slashed balances, the charge holds.
    ChainCharge config start step budget startEpoch 0 state 0 0 := by
  have shared := sharedPotential_le_supply state (getCurrentEpoch state).toNat matched
  have slack : (if fork < .pectra then budget else 0) ≤ budget := by split <;> omega
  have split := Nat.mul_add ((getCurrentEpoch state).toNat - startEpoch)
      (step.rewards + step.epochOrbit)
    (preset.epochIssuanceBeforeAltair budget)
  refine ⟨Nat.le_refl _, by omega, ?_, ?_⟩ <;> simp only [RunStart.afterBlocks] <;> omega

/-- Within the blocks and the epochs of a chain, the charge stays within the top of the potential.
-/
theorem ChainCharge.le_top
    -- The start of the bounds, the block step, the counts of the chain and the charge so far.
    {start : RunStart} {step : BlockStep}
    {budget epochs startEpoch blocks whistled raised : Nat} {fork : Fork}
    {state : BeaconState preset fork}
    -- The slashings so far charged `whistled` rewards and a rise `raised` of the slashed balances.
    (charge : ChainCharge config start step budget startEpoch blocks state whistled raised)
    -- The blocks are at most the most blocks of the epochs.
    (within : blocks ≤ preset.chainBlocks epochs)
    -- The epochs since the first one are at most `epochs`.
    (le : (getCurrentEpoch state).toNat - startEpoch ≤ epochs)
    -- The shares of the validators that left the active set, or leave now, fit the departure bound.
    (departed : preset.departureReward fork *
      (departedSince state startEpoch + departingAt state (getCurrentEpoch state).toNat) ≤
        step.departures) :
    -- Times 511, the whistleblower rewards are at most the top of the potential.
    --
    -- 512 times the rewards is at most the rise, which is at most the top plus the rewards.
    --
    -- The 512: Phase 0 beacon chain specification, §Presets, Rewards and penalties.
    511 * whistled ≤ start.potentialTop preset step budget epochs fork ∧
      -- The rise of the slashed balances is at most that top plus the whistleblower rewards.
      raised ≤ start.potentialTop preset step budget epochs fork + whistled := by
  have potential := charge.potential
  have quotient := charge.quotient
  -- The capped weight is at most the rewards of one epoch and the shares leaving now, times 448.
  --
  -- The 448 is `(64 - 8) * 64 / 8`, from the weights 8 and 64.
  --
  -- The weights: Altair beacon chain specification, §Constants, Incentivization weights.
  have capped := Nat.min_le_right
    (flagRewardWeight preset (blockPerIncrement preset config state) state +
      orbitFlagWeight preset (blockPerIncrement preset config state) state)
    (448 * (step.rewards +
      preset.departureReward fork * departingAt state (getCurrentEpoch state).toNat))
  rw [Nat.mul_add] at departed
  have blocksLe := Nat.mul_le_mul_right step.supply within
  have epochsLe := Nat.mul_le_mul_right
    (step.rewards + step.epochOrbit + preset.epochIssuanceBeforeAltair budget) le
  have split := Nat.add_one_mul epochs
    (step.rewards + step.epochOrbit + preset.epochIssuanceBeforeAltair budget)
  -- The registry of the start is at most the largest registry of the chain.
  have riseLe : (if .izar ≤ fork then izarPotentialRise preset start.load else 0) ≤
      if .izar ≤ fork then izarPotentialRise preset (start.load + 2 * step.allowance.load)
        else 0 := by
    split
    · exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    · exact Nat.le_refl _
  simp only [RunStart.afterBlocks] at potential
  unfold RunStart.potentialTop
  constructor <;> omega

/-! ## One empty slot -/

/-- The caching of a slot keeps the pending attestations resolved. -/
private theorem PendingResolved.of_processSlot {fork : Fork}
    {state cached : BeaconState preset fork}
    (resolved : PendingResolved state) (computed : processSlot state = .ok cached) :
    PendingResolved cached := by
  obtain ⟨_, cachedEq⟩ := processSlot_ok computed
  intro before attestation member
  rw [cachedEq] at member
  obtain ⟨signers, ok⟩ := resolved before attestation member
  refine ⟨signers, ?_⟩
  unfold getPendingAttestingIndices at ok ⊢
  rw [CommitteesKept.of_eq (state := state) (other := cached) (by rw [cachedEq])
    (by rw [cachedEq]) (computeEpochAtSlot preset attestation.data.slot) Iff.rfl
    (fun _ _ => by rw [cachedEq]; rfl) attestation.data.slot attestation.data.index rfl]
  exact ok

/-- The caching of a slot keeps the facts of a chain. -/
theorem ChainHolds.of_processSlot {start : RunStart} {step : BlockStep}
    {budget startEpoch blocks : Nat} {fork : Fork} {state cached : BeaconState preset fork}
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (holds : ChainHolds config start step budget startEpoch blocks state)
    (computed : processSlot state = .ok cached) :
    ChainHolds config start step budget startEpoch blocks cached := by
  have frame := frame_processSlot computed
  have resolved := holds.resolved.of_processSlot computed
  have voted := holds.voted.of_processSlot computed
  have blocksLe := holds.counted
  have bounded := holds.bounded.of_processSlot computed
  have invariant := frame.invariant holds.invariant
  have early := holds.early.of_frame frame
  obtain ⟨whistled, raised, charge⟩ := holds.charged
  have ring : RingHolds cached (getCurrentEpoch cached).toNat := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok computed
    refine RingHolds.window_eq ?_ (holds.ring.of_setsKept (by rw [cachedEq]; exact .of_eq))
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, processSlot_slot computed]
  -- Caching the slot writes roots, the header and the availability bits.
  have sets : AttestingSetsWellFormed cached ∧ OrbitSizes config cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok computed
    exact ⟨holds.sets.of_kept lookahead (by rw [cachedEq]; exact .of_eq)
        (by rw [cachedEq])
        (UInt64.le_of_eq (by simp only [getCurrentEpoch, cachedEq]))
        (ActiveKept.of_validators (by rw [cachedEq]) _),
      holds.orbitSizes.kept (by rw [cachedEq]; exact .of_eq) (by rw [cachedEq])⟩
  -- The shape reads none of the fields that the caching writes.
  have shaped : Shaped cached := by
    obtain ⟨_, cachedEq⟩ := processSlot_ok computed
    have shaped := holds.shaped
    rw [cachedEq]
    constructor <;> first
      | exact shaped.balancesMatch
      | exact shaped.participationMatches
      | exact shaped.inactivityScoresMatch
      | exact shaped.capped
      | exact shaped.storedBound
      | exact shaped.inside
  obtain ⟨_, rfl⟩ := processSlot_ok computed
  exact ⟨holds.started, invariant, shaped, holds.wellFormed, resolved, early, voted, blocksLe,
    bounded, ⟨whistled, raised, charge.quotient, charge.slashed, charge.supply, charge.potential⟩,
    holds.exiting, holds.queued, holds.flagged, holds.registrations, sets.1, sets.2,
    ring, holds.scheduled⟩

/-- A state of a chain within its epochs counts at most the blocks of those epochs. -/
theorem ChainHolds.blocks_le
    -- The start of the bounds, the block step, the counts of the chain, and a state.
    {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch startEpoch blocks : Nat} {fork : Fork}
    {state : BeaconState preset fork}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks state)
    -- The current epoch is at most the first epoch of the chain plus `epochs`.
    (counted : (getCurrentEpoch state).toNat ≤ startEpoch + epochs) :
    -- The conditions of a run hold, raised by the blocks so far and the epochs since the first.
    blocks ≤ preset.chainBlocks epochs := by
  have blocksLe := holds.counted
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := conditions.run.slots
    omega
  rw [getCurrentEpoch_toNat] at counted
  -- The slot is before the end of the last epoch of the chain.
  have below := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_of_le counted)
  have split : (startEpoch + epochs + 1) * preset.SLOTS_PER_EPOCH.toNat =
      startEpoch * preset.SLOTS_PER_EPOCH.toNat + preset.chainBlocks epochs := by
    unfold Preset.chainBlocks
    rw [Nat.add_assoc, Nat.add_mul]
  rw [Nat.succ_eq_add_one, split] at below
  omega

/-- A state of a chain within its epochs meets the conditions of a run at its blocks. -/
theorem ChainHolds.run {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch startEpoch blocks : Nat} {fork : Fork}
    {state : BeaconState preset fork}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (holds : ChainHolds config start step budget startEpoch blocks state)
    (counted : (getCurrentEpoch state).toNat ≤ startEpoch + epochs) :
    RunConditions preset config
      (start.afterChain step blocks ((getCurrentEpoch state).toNat - startEpoch)) budget epochs
      lastEpoch :=
  conditions.at (holds.blocks_le conditions counted) (by omega)

/-- An epoch of the run, plus one and the longest lookahead, is at most the exit ceiling there. -/
theorem RunConditions.first_le_ceilingAt {start : RunStart}
    {budget epochs lastEpoch startEpoch epoch : Nat}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch) (started : startEpoch ≤ epoch) :
    epoch + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
      start.ceilingAt preset budget (epoch - startEpoch) := by
  have firstStart := conditions.firstStart
  have step : epoch - startEpoch ≤ (epoch - startEpoch) * start.exitStep preset budget :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold RunStart.ceilingAt
  omega

/-- A chain of upgrades extends by one more due upgrade. -/
private theorem UpgradesPass.snoc {first reached : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // reached.fork < post.fork}}
    (pass : UpgradesPass config checks first reached) (due : upgradeDue config reached = true)
    (computed : upgradeNext config checks reached = .ok next) :
    UpgradesPass config checks first next.val := by
  induction pass with
  | refl forked => exact .step due computed (.refl _)
  | step stepDue stepOk rest ih => exact .step stepDue stepOk (ih due computed)

/-- What the slashings of a chain have charged, at the first slot of an epoch.

The bounds need no weight of the flags there: the rewards of the epochs so far count them. -/
private structure FreshCharge (start : RunStart) (step : BlockStep) (budget startEpoch blocks : Nat)
    {fork : Fork} (state : BeaconState preset fork) (whistled raised : Nat) : Prop where
  /-- A whistleblower reward is at most the slashed effective balance over 512.

  The Phase 0 beacon chain specification sets 512, §Presets, Rewards and penalties. -/
  quotient : 512 * whistled ≤ raised
  /-- The slashed balances are within their start plus their rise. -/
  slashed : slashedBalanceSum state ≤ start.slashed + raised
  /-- The supply is within the bound so far. -/
  supply : balanceSum state + pendingDepositSum state ≤
    (start.afterBlocks step blocks).supply + ((getCurrentEpoch state).toNat - startEpoch) *
      (step.rewards + step.epochOrbit + preset.epochIssuanceBeforeAltair budget) + whistled +
        preset.departureReward fork * departedSince state startEpoch
  /-- The potential without the slashed balances, plus their rise, is within its bound so far. -/
  potential : sharedPotential state (getCurrentEpoch state).toNat + raised +
      (if fork < .pectra then budget else 0) ≤
    (start.afterBlocks step blocks).supply + 2 * budget +
      (if .izar ≤ fork then izarPotentialRise preset start.load else 0) +
      ((getCurrentEpoch state).toNat - startEpoch) *
        (step.rewards + step.epochOrbit + preset.epochIssuanceBeforeAltair budget) + whistled +
          preset.departureReward fork * departedSince state startEpoch

/-- The bounds at the first slot of an epoch give those of a chain, with any weight. -/
private theorem FreshCharge.charge {start : RunStart} {step : BlockStep}
    {budget startEpoch blocks whistled raised : Nat} {fork : Fork}
    {state : BeaconState preset fork}
    (fresh : FreshCharge start step budget startEpoch blocks state whistled raised) :
    ChainCharge config start step budget startEpoch blocks state whistled raised := by
  have supply := fresh.supply
  have potential := fresh.potential
  exact ⟨fresh.quotient, fresh.slashed, by omega, by omega⟩

/-- The upgrades due at a slot raise the potential without slashed balances by one amount at most.

Both sides count a slack, which is the budget before Electra, and zero from Electra.

The amount counts when the slot crosses Izar: the downward band of each validator.

The supply must be within the budget, which covers what the upgrade to Electra queues. -/
private theorem processUpgrades_sharedPotential_le {forked after : ForkedBeaconState preset}
    {budget : Nat} (caps : CapOrder preset)
    (order : forked.fork < .izar → .izar ≤ after.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (shaped : Shaped forked.state)
    (budgeted : balanceSum forked.state + pendingDepositSum forked.state ≤ budget)
    (computed : processUpgrades config checks forked = .ok after) (epoch : Nat) :
    sharedPotential after.state epoch + (if after.fork < .pectra then budget else 0) ≤
      sharedPotential forked.state epoch + (if forked.fork < .pectra then budget else 0) +
        if forked.fork < .izar ∧ .izar ≤ after.fork then
          izarPotentialRise preset after.state.validators.data.size else 0 := by
  refine ((processUpgrades_induction
    (property := fun state => forked.fork ≤ state.fork ∧ (state.fork ≤ after.fork →
      Shaped state.state ∧ balanceSum state.state + pendingDepositSum state.state ≤ budget ∧
      sharedPotential state.state epoch + (if state.fork < .pectra then budget else 0) ≤
        sharedPotential forked.state epoch + (if forked.fork < .pectra then budget else 0) +
          if forked.fork < .izar ∧ .izar ≤ state.fork then
            izarPotentialRise preset state.state.validators.data.size else 0))
    (fun {pre post} ⟨ordered, reached⟩ stepOk =>
      ⟨Nat.le_trans ordered (Nat.le_of_lt post.property), fun later => ?_⟩)
    ⟨Nat.le_refl _, fun _ => ⟨shaped, budgeted, Nat.le_add_right _ _⟩⟩ computed).2
      (Nat.le_refl _)).2.2
  have forward := post.property
  obtain ⟨held, supplied, bound⟩ := reached (Nat.le_trans (Nat.le_of_lt forward) later)
  obtain ⟨supplyLe, slashedEq⟩ := upgradeNext_supply_le held.balancesMatch stepOk
  have grows := (upgradeFrame_upgradeNext stepOk).registryGrows
  refine ⟨upgradeNext_shaped caps (fun early izar => order
    (Nat.lt_of_le_of_lt ordered early) (Nat.le_trans izar later)) stepOk held,
    supplyLe.trans supplied, ?_⟩
  have rise := upgradeNext_supplyPotential_le caps held stepOk epoch
  rw [supplyPotential_eq_shared, supplyPotential_eq_shared, slashedEq] at rise
  by_cases heze : pre.fork = .hegota
  -- Only the upgrade from Heze crosses Izar.
  · have after : Fork.hegota < post.val.fork := heze ▸ forward
    have later : ¬post.val.fork < .pectra := fun lt =>
      absurd (Nat.lt_trans after lt) (by decide)
    have reached : Fork.izar ≤ post.val.fork := by
      revert after
      generalize post.val.fork = fork
      cases fork <;> decide
    have start : forked.fork < .izar := Nat.lt_of_le_of_lt ordered (by rw [heze]; decide)
    rw [ite_eq_right (by rw [heze]; decide), ite_eq_left heze] at rise
    rw [ite_eq_right (show ¬pre.fork < .pectra by rw [heze]; decide),
      ite_eq_right (show ¬(forked.fork < .izar ∧ .izar ≤ pre.fork) from fun both =>
        absurd (heze ▸ both.2) (by decide))] at bound
    rw [ite_eq_right later, ite_eq_left
      (show forked.fork < .izar ∧ .izar ≤ post.val.fork from ⟨start, reached⟩)]
    have wider : izarPotentialRise preset pre.state.validators.data.size ≤
        izarPotentialRise preset post.val.state.validators.data.size :=
      Nat.mul_le_mul_right _ grows
    omega
  have carried : (if forked.fork < .izar ∧ .izar ≤ pre.fork then
        izarPotentialRise preset pre.state.validators.data.size else 0) ≤
      if forked.fork < .izar ∧ .izar ≤ post.val.fork then
        izarPotentialRise preset post.val.state.validators.data.size else 0 := by
    split
    · rename_i both
      rw [ite_eq_left ⟨both.1, Nat.le_trans both.2 (Nat.le_of_lt forward)⟩]
      exact Nat.mul_le_mul_right _ grows
    · exact Nat.zero_le _
  refine Nat.le_trans ?_ (bound.trans (Nat.add_le_add_left carried _))
  by_cases dencun : pre.fork = .dencun
  -- The upgrade to Electra queues at most the balances, within the budget, and the slack goes.
  · have later : ¬ post.val.fork < .pectra := by
      have after : Fork.dencun < post.val.fork := dencun ▸ forward
      revert after
      generalize post.val.fork = fork
      cases fork <;> decide
    have excess := slashedExcess_le_balanceSum held.balancesMatch
    rw [ite_eq_left dencun] at rise
    rw [ite_eq_right later, ite_eq_left (by rw [dencun]; decide)]
    omega
  · rw [ite_eq_right dencun, ite_eq_right heze] at rise
    by_cases early : post.val.fork < .pectra
    · rw [ite_eq_left early, ite_eq_left (show pre.fork < .pectra from Nat.lt_trans forward early)]
      omega
    · rw [ite_eq_right early]
      omega

/-! ## Departures across an epoch and an upgrade -/

/-- The departure test of one position at one epoch, as `departingAt` counts it. -/
private def departs {f : Fork} (state : BeaconState preset f) (y p : Nat) : Bool :=
  isActiveAt state (UInt64.ofNat (y - 1)) p && !isActiveAt state (UInt64.ofNat y) p

private theorem departingAt_eq_countP {f : Fork} (state : BeaconState preset f) (y : Nat) :
    departingAt state y = (List.range state.validators.data.size).countP (departs state y) := by
  rw [List.countP_eq_length_filter]
  rfl

private theorem active_iff_toNat {v : Validator} {y : Nat} (lt : y < 2 ^ 64) :
    isActiveValidator v (UInt64.ofNat y) = true ↔
      v.activationEpoch.toNat ≤ y ∧ y < v.exitEpoch.toNat := by
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
    UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' lt]

private theorem far_toNat : (FAR_FUTURE_EPOCH : Epoch).toNat = 2 ^ 64 - 1 := rfl

/-- A step keeps each departure below the far-future epoch when it keeps the assigned exits.

It must keep the assigned epochs of each validator with an assigned exit. -/
private theorem departs_of_finiteExit {f g : Fork} {s : BeaconState preset f}
    {t : BeaconState preset g} (life : FiniteExitLifecycle s t) {y p : Nat}
    (lt : y < 2 ^ 64 - 1) (d : departs s y p = true) : departs t y p = true := by
  unfold departs isActiveAt at d ⊢
  cases found : s.validators.data[p]? with
  | none => simp [found] at d
  | some v =>
    simp only [found, Option.map_some, Option.getD_some, Bool.and_eq_true,
      Bool.not_eq_true'] at d
    obtain ⟨d1, d2⟩ := d
    rw [active_iff_toNat (by omega)] at d1
    rw [← Bool.not_eq_true, active_iff_toNat (by omega)] at d2
    have finite : v.exitEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
      rw [far, far_toNat] at d2 d1
      omega
    have assigned : v.activationEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
      rw [far, far_toNat] at d1
      omega
    obtain ⟨w, later, step⟩ := life.validators p v found finite
    have exit := step.exitEpoch finite
    have activation := step.activationEpoch assigned
    simp only [later, Option.map_some, Option.getD_some, Bool.and_eq_true, Bool.not_eq_true']
    rw [active_iff_toNat (by omega), ← Bool.not_eq_true, active_iff_toNat (by omega), exit,
      activation]
    omega

private theorem departingAt_le_of_finiteExit {f g : Fork} {s : BeaconState preset f}
    {t : BeaconState preset g} (life : FiniteExitLifecycle s t) {y : Nat}
    (lt : y < 2 ^ 64 - 1) : departingAt s y ≤ departingAt t y := by
  rw [departingAt_eq_countP, departingAt_eq_countP]
  calc (List.range s.validators.data.size).countP (departs s y)
      ≤ (List.range s.validators.data.size).countP (departs t y) :=
        List.countP_mono_left fun p _ d => departs_of_finiteExit life lt d
    _ ≤ (List.range t.validators.data.size).countP (departs t y) :=
        (List.range_sublist.mpr life.size_le).countP_le

private theorem sum_map_le {f g : Nat → Nat} :
    ∀ {l : List Nat}, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | x :: l, le => by
    simp only [List.map_cons, List.sum_cons]
    have := le x List.mem_cons_self
    have := sum_map_le (l := l) (fun y m => le y (List.mem_cons_of_mem _ m))
    omega

/-- The epoch step keeps the assigned epochs of each validator with an assigned exit. -/
private theorem finiteExitLifecycle_processEpoch {f : Fork} {s t : BeaconState preset f}
    (computed : processEpoch config checks s = .ok t) : FiniteExitLifecycle s t := by
  apply (processEpoch_trace computed).transport FiniteExitLifecycle .refl (fun a b => a.trans b)
  intro k _ a b ok
  exact (EpochStage.action_cases.mp ok).finiteExitLifecycle

/-- At every fork, a step into the next epoch through the epoch step counts the departures.

It counts at least the departures so far and those at the epoch it ends. -/
private theorem departedSince_add_departingAt_le_of_processEpoch {f : Fork}
    {cached epoched t : BeaconState preset f}
    (computed : processEpoch config checks cached = .ok epoched)
    (validators : t.validators.data = epoched.validators.data)
    (next : (getCurrentEpoch t).toNat = (getCurrentEpoch cached).toNat + 1) {first : Nat}
    (started : first ≤ (getCurrentEpoch cached).toNat) :
    departedSince cached first + departingAt cached (getCurrentEpoch cached).toNat ≤
      departedSince t first := by
  have life := (finiteExitLifecycle_processEpoch computed).trans
    (RegistryLifecycle.of_data validators).finiteExit
  have bound := UInt64.toNat_lt (getCurrentEpoch t)
  unfold departedSince
  rw [next, show (getCurrentEpoch cached).toNat + 1 - first =
      (getCurrentEpoch cached).toNat - first + 1 by omega, List.range'_concat, List.map_append,
    List.sum_append]
  simp only [Nat.one_mul,
    show first + ((getCurrentEpoch cached).toNat - first) = (getCurrentEpoch cached).toNat by omega,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have rest := sum_map_le (f := departingAt cached) (g := departingAt t)
    (l := List.range' first ((getCurrentEpoch cached).toNat - first)) fun y member => by
      rw [List.mem_range'_1] at member
      exact departingAt_le_of_finiteExit life (by omega)
  have last := departingAt_le_of_finiteExit life (y := (getCurrentEpoch cached).toNat) (by omega)
  omega

private theorem min_toNat (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  rw [UInt64.min_def]
  split
  · rename_i h
    rw [UInt64.le_iff_toNat_le] at h
    omega
  · rename_i h
    rw [UInt64.le_iff_toNat_le] at h
    omega

/-- Even when Izar brings an exit forward, it cannot move it before the upgrade epoch. -/
private theorem legacy_exit_before (v : Validator) (epoch withdrawal : Epoch) {y : Nat}
    (early : y < epoch.toNat) :
    y < (legacyValidatorExit epoch withdrawal v v).exitEpoch.toNat ↔ y < v.exitEpoch.toNat := by
  unfold legacyValidatorExit
  split
  · exact Iff.rfl
  split
  · exact Iff.rfl
  split
  · rename_i far
    have := UInt64.toNat_lt epoch
    rw [far, far_toNat]
    exact iff_of_true early (by omega)
  · change y < (min v.exitEpoch epoch).toNat ↔ _
    rw [min_toNat]
    omega

private theorem departedSince_upgradeIzar {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) (pq : .pq ≤ post.val.fork)
    (slot : post.val.state.slot = pre.state.slot) (first : Nat) :
    departedSince post.val.state first = departedSince pre.state first := by
  have fresh := fun {i w} (new : pre.state.validators.data.size ≤ i)
    (later : post.val.state.validators.data[i]? = some w) =>
    upgradeNext_new_of_pq ok pq new later
  obtain ⟨state, rfl, -, size, dates⟩ := upgradeNext_validators_of_pq ok pq
  have epoch : getCurrentEpoch post.val.state = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  unfold departedSince
  rw [epoch]
  congr 1
  refine List.map_congr_left fun y member => ?_
  rw [List.mem_range'_1] at member
  rw [departingAt_eq_countP, departingAt_eq_countP]
  -- A validator that the upgrade adds never activates, so it never departs.
  have inactive : ∀ p, state.validators.data.size ≤ p → ∀ e, isActiveAt post.val.state e p =
      false := by
    intro p new e
    unfold isActiveAt
    cases read : post.val.state.validators.data[p]? with
    | none => rfl
    | some w => exact active_false_of_far (fork := .pq) (fresh new read).2.2.1
  obtain ⟨extra, grown⟩ := Nat.exists_eq_add_of_le size.1
  have none : (List.map (state.validators.data.size + ·) (List.range extra)).countP
      (departs post.val.state y) = 0 := List.countP_eq_zero.mpr fun p member => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp member
    simp [departs, inactive _ (Nat.le_add_right _ q)]
  rw [grown, List.range_add, List.countP_append, none, Nat.add_zero]
  congr 1
  funext p
  by_cases hi : p < state.validators.data.size
  case neg =>
    have old : ∀ e, isActiveAt state e p = false := fun e => by
      simp [isActiveAt, Array.getElem?_eq_none (Nat.le_of_not_lt hi)]
    simp only [departs, inactive p (Nat.le_of_not_lt hi), old]
  unfold departs isActiveAt
  have ho : p < post.val.state.validators.data.size := by omega
  obtain ⟨-, -, active, exit, -⟩ := dates p _ _ (Array.getElem?_eq_getElem hi)
    (Array.getElem?_eq_getElem ho)
  rw [Array.getElem?_eq_getElem ho, Array.getElem?_eq_getElem hi]
  simp only [Option.map_some, Option.getD_some]
  have before : ∀ t ≤ y, isActiveValidator post.val.state.validators.data[p] (UInt64.ofNat t) =
      isActiveValidator state.validators.data[p] (UInt64.ofNat t) := by
    intro t le
    have := UInt64.toNat_lt (getCurrentEpoch state)
    apply Bool.eq_iff_iff.mpr
    rw [active_iff_toNat (by omega), active_iff_toNat (by omega), active, exit]
    split
    · rw [legacy_exit_before _ _ _ (by omega)]
    · exact Iff.rfl
  rw [before _ (Nat.sub_le _ _), before _ (Nat.le_refl _)]

/-- Each upgrade keeps the departures before its epoch. -/
private theorem processUpgrades_departedSince {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) (first : Nat) :
    departedSince after.state first = departedSince forked.state first :=
  (processUpgrades_induction
    (property := fun z => departedSince z.state first = departedSince forked.state first ∧
      z.state.slot = forked.state.slot)
    (fun {pre post} ⟨count, slot⟩ stepOk => by
      have slotNext := (upgradeFrame_upgradeNext stepOk).slot
      refine ⟨?_, slotNext.trans slot⟩
      by_cases early : post.val.fork < .izar
      · have epoch : getCurrentEpoch post.val.state = getCurrentEpoch pre.state := by
          simp only [getCurrentEpoch, slotNext]
        rw [← count]
        exact departedSince_of_activeKept (activeKept_upgradeNext stepOk early)
          (congrArg UInt64.toNat epoch)
          (UInt64.le_iff_toNat_le.mp (getCurrentEpoch_le_activityFixedEpoch pre.state)) first
      have pq : .pq ≤ post.val.fork := by
        have scheduled := upgradeNext_consensus stepOk
        generalize post.val.fork = f at scheduled early ⊢
        cases f <;> first
          | decide
          | exact absurd (by decide) early
          | exact absurd scheduled (by decide)
      exact (departedSince_upgradeIzar stepOk pq slotNext first).trans count)
    ⟨rfl, rfl⟩ computed).1

/-- From PQ the extra epoch allowance pays both the ordinary excess and the orbit once. -/
def PqIssuanceFits (config : Config) (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (budget extra scale count bound : Nat) : Prop :=
  ∃ slack, ParticipatingWithin config state (Nat.le_trans (by decide) pq) slack ∧
    ∀ curve, getBaseRewardTotal config state = .ok curve →
      preset.pqSlackIssuance curve.toNat slack + min (orbitIssuance count bound)
        (orbitIssuanceRootSlack preset scale budget slack curve.toNat) ≤
          preset.epochIssuanceBeforeAltair budget + extra

/-- From PQ, the first three steps of an epoch raise a measure by at most a sum.

The sum is the issuance of the budget plus `extra`.

With that issuance, `extra` covers the slack issuance and the smaller of the orbit's two bounds.

The two bounds are the count form and the root form.

The scored state supplies the orbit facts, and the cached state bounds the previous signers. -/
theorem measure_le_of_head_pq {config : Config} {checks : SignatureChecks} {fork : Fork}
    {state after : BeaconState preset fork} {budget scale count bound : Nat}
    {measure : BeaconState preset fork → Nat} (raise : DeltasRaise measure)
    (reads : ReadsSupply measure) (pq : .pq ≤ fork)
    -- The registry must be within its limit, and the increment positive.
    (within : state.RegistryWithinLimit)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- One increment times the base reward factor fits in 64 bits.
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The sum fits in 64 bits, and the budget covers it and one increment.
    (summed : effectiveBalanceSum state < 2 ^ 64)
    (budgeted : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) ≤ budget)
    -- The participation lists match the registry, and the ring holds the sets of the window.
    (sized : ParticipationMatches state) (inRange : AttestingSetsInRange state)
    (ring : RingHolds state (getCurrentEpoch state).toNat)
    {extra : Nat} (fits : PqIssuanceFits config state pq budget extra scale count bound)
    -- At the state after the scores, the orbit fits its count form.
    --
    -- At that state `C ≤ scale · K` also holds for the previous set.
    (head : ∀ scored, EpochTrace (EpochStage.action config checks) [.justification, .inactivity]
        state scored →
      OrbitHeadFit config scored pq count bound ∧
        ∀ set, getAttestingSet scored pq (getPreviousEpoch scored) = .ok set →
          set.orbitCandidateCount.toNat ≤ scale * set.orbit.data.size)
    (trace : EpochTrace (EpochStage.action config checks) [.justification, .inactivity, .rewards]
      state after) :
    measure after ≤ measure state + preset.epochIssuanceBeforeAltair budget + extra := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨total, active, _, _⟩ :=
    getTotalActiveBalance_exists_ok within summed inRange ring.held_current
  obtain ⟨slack, participating, fits⟩ := fits
  obtain ⟨curve, read, _, _⟩ := getTotalActiveStake_exists_ok within summed
  have based : getBaseRewardTotal config state = .ok curve := by
    simpa only [getBaseRewardTotal, pq, ↓reduceIte] using read
  choose indices listed inside using fun flagIndex : Fin PARTICIPATION_FLAG_WEIGHTS.length =>
    getUnslashedParticipatingIndices_exists_ok within altair flagIndex.val.toUInt64
      (flagIndex_lt_eight flagIndex) (Or.inl rfl) sized inRange ring.held_previous
  choose participatingBalance weighed _ using fun flagIndex =>
    getTotalBalance_exists_ok (inside flagIndex) summed
  have weighs : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state altair flagIndex.val.toUInt64
          (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex) :=
    fun flagIndex => ⟨indices flagIndex, listed flagIndex, weighed flagIndex⟩
  -- The checkpoints and the scores keep the registry, so the sum of the effective balances.
  have summedScored : ∀ scored, EpochTrace (EpochStage.action config checks)
      [.justification, .inactivity] state scored →
      effectiveBalanceSum scored = effectiveBalanceSum state := by
    intro scored trace
    cases trace with
    | cons first rest =>
      cases rest with
      | cons second tail =>
        cases tail
        have justified := EpochStage.action_cases.mp first
        have scoredOk := EpochStage.action_cases.mp second
        simp only [EpochStage.Edge, altair, ↓reduceDIte] at justified scoredOk
        unfold effectiveBalanceSum
        rw [processInactivityUpdates_frame scoredOk,
          processJustificationAndFinalization_eq justified]
  have byCount := measure_le_of_head_slack raise reads altair pq within increment perIncrement
    active weighs participating based count bound (fun scored trace => (head scored trace).1) trace
  have byRoot := measure_le_of_head_root_slack raise reads altair pq within increment perIncrement
    active weighs participating based scale budget (fun scored trace =>
      ⟨(head scored trace).1.wellFormed, (head scored trace).2,
        (summedScored scored trace).le.trans ((le_max_right _ _).trans budgeted)⟩) trace
  have issued := fits curve based
  omega

/-- From PQ, an epoch raises the supply by at most a sum.

The sum is the issuance of the budget plus `extra`.

This holds under the inputs of `measure_le_of_head_pq`. -/
theorem processEpoch_supply_le_pq {config : Config} {checks : SignatureChecks} {fork : Fork}
    {state after : BeaconState preset fork} {budget scale count bound : Nat} (pq : .pq ≤ fork)
    (within : state.RegistryWithinLimit)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (summed : effectiveBalanceSum state < 2 ^ 64)
    (budgeted : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) ≤ budget)
    (sized : ParticipationMatches state) (inRange : AttestingSetsInRange state)
    (ring : RingHolds state (getCurrentEpoch state).toNat)
    {extra : Nat} (fits : PqIssuanceFits config state pq budget extra scale count bound)
    (head : ∀ scored, EpochTrace (EpochStage.action config checks) [.justification, .inactivity]
        state scored →
      OrbitHeadFit config scored pq count bound ∧
        ∀ set, getAttestingSet scored pq (getPreviousEpoch scored) = .ok set →
          set.orbitCandidateCount.toNat ≤ scale * set.orbit.data.size)
    (computed : processEpoch config checks state = .ok after) :
    balanceSum after + pendingDepositSum after ≤
      balanceSum state + pendingDepositSum state + preset.epochIssuanceBeforeAltair budget +
        extra := by
  obtain ⟨scored, rewarded, before, rewardedOk, tail⟩ := processEpoch_cut .rewards computed
  have raised := measure_le_of_head_pq deltasRaise_supply readsSupply_supply pq within increment
    perIncrement summed budgeted sized inRange ring fits head
    (EpochTrace.append_iff.mpr ⟨scored, before, .cons rewardedOk .nil⟩)
  have lowered := supply_le_of_tail (Nat.le_trans (by decide) pq) tail
  omega

/-- From PQ, the rewards of an epoch raise the potential by at most a sum.

The potential is the one without the slashed balances, read at the next epoch.

The sum is the issuance of the budget plus `extra`.

This holds under the inputs of `measure_le_of_head_pq`. -/
theorem sharedPotential_le_of_head_pq {config : Config} {checks : SignatureChecks} {fork : Fork}
    {state rewarded : BeaconState preset fork} {budget scale count bound : Nat} (pq : .pq ≤ fork)
    (within : state.RegistryWithinLimit)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (summed : effectiveBalanceSum state < 2 ^ 64)
    (budgeted : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) ≤ budget)
    (sized : ParticipationMatches state) (inRange : AttestingSetsInRange state)
    (ring : RingHolds state (getCurrentEpoch state).toNat)
    {extra : Nat} (fits : PqIssuanceFits config state pq budget extra scale count bound)
    (head : ∀ scored, EpochTrace (EpochStage.action config checks) [.justification, .inactivity]
        state scored →
      OrbitHeadFit config scored pq count bound ∧
        ∀ set, getAttestingSet scored pq (getPreviousEpoch scored) = .ok set →
          set.orbitCandidateCount.toNat ≤ scale * set.orbit.data.size)
    (trace : EpochTrace (EpochStage.action config checks) [.justification, .inactivity, .rewards]
      state rewarded) :
    sharedPotential rewarded ((getCurrentEpoch state).toNat + 1) ≤
      sharedPotential state ((getCurrentEpoch state).toNat + 1) +
        preset.epochIssuanceBeforeAltair budget + extra :=
  measure_le_of_head_pq (deltasRaise_shared _) (readsSupply_shared _) pq within increment
    perIncrement summed budgeted sized inRange ring fits head trace

/-- From PQ, the inputs of `processEpoch_supply_le_pq` at the state that ends an epoch.

The chain does not prove these inputs.

The inputs are for an orbit scale, candidate count and base-reward bound.

The slack issuance plus the smaller of the orbit's two issuance bounds must fit a sum.

The sum is the issuance of the budget plus `extra`, the epoch orbit term. -/
structure PqEpochSupplyInputs (config : Config) (checks : SignatureChecks) (budget extra : Nat)
    {fork : Fork} (state : BeaconState preset fork) (pq : .pq ≤ fork) (scale count bound : Nat) :
    Prop where
  /-- At the state after the scores, the orbit fits its count form.

  At that state the previous set has at most `scale` candidates per orbit seat. -/
  head : ∀ scored, EpochTrace (EpochStage.action config checks) [.justification, .inactivity]
      state scored →
    OrbitHeadFit config scored pq count bound ∧
      ∀ set, getAttestingSet scored pq (getPreviousEpoch scored) = .ok set →
        set.orbitCandidateCount.toNat ≤ scale * set.orbit.data.size
  /-- The epoch orbit term covers the orbit's issuance in one epoch. -/
  fits : PqIssuanceFits config state pq budget extra scale count bound

/-- From PQ, the epoch that a state ends meets `PqEpochSupplyInputs` at `extra`.

Here `extra` is the epoch orbit term of the chain.

The inputs hold for some orbit scale, candidate count and base-reward bound.

From them the epoch raises the supply (`processEpoch_supply_le_pq`) by at most a sum.

From them it raises the potential (`sharedPotential_le_of_head_pq`) by at most the same sum.

The sum is the issuance of the budget plus `extra`.

The fields of the inputs are open. -/
def PqEpochSupplyOpenAt (config : Config) (checks : SignatureChecks) (budget extra : Nat)
    {fork : Fork} (state : BeaconState preset fork) : Prop :=
  ∀ pq : .pq ≤ fork, ∃ scale count bound,
    PqEpochSupplyInputs config checks budget extra state pq scale count bound

/-- Take two states with one registry, one set ring, the same flags and the same epoch.

They have the same weight of the orbit's flags, at any base reward per increment. -/
private theorem orbitFlagWeight_congr {fork : Fork} {a b : BeaconState preset fork}
    (validators : b.validators = a.validators) (sets : b.attestingSets = a.attestingSets)
    (previous : b.previousEpochParticipation = a.previousEpochParticipation)
    (current : b.currentEpochParticipation = a.currentEpochParticipation)
    (epoch : getCurrentEpoch b = getCurrentEpoch a) (perIncrement : Nat) :
    orbitFlagWeight preset perIncrement b = orbitFlagWeight preset perIncrement a := by
  have previousEpoch : getPreviousEpoch b = getPreviousEpoch a := by
    unfold getPreviousEpoch
    rw [epoch]
  unfold orbitFlagWeight orbitBase getAttestingSet
  simp only [validators, sets, previous, current, epoch, previousEpoch]

/-- One slot keeps the facts of a chain, before the upgrades of the slot it reaches.

From PQ it takes, at the end of an epoch, that no flag is set (`Quiet`) or `PqEpochSupplyOpenAt`.
-/
private theorem ChainHolds.of_advanceSlot
    -- The start of the bounds, the block step, the counts of the chain, and two states.
    {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch startEpoch blocks : Nat} {fork : Fork}
    {state advanced : BeaconState preset fork}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks state)
    -- The epoch of the next slot is at most the first epoch of the chain plus the epochs.
    (within : (state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- At the end of an epoch before PQ, the signers hold at most the active balance.
    (signers : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot state = .ok cached → fork < .pq →
        SignersWithinActive cached ∨ StakeCovers budget
          (preset.epochIssuanceBeforeAltair budget + step.epochOrbit) cached)
    (pqOpen : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot state = .ok cached → .pq ≤ fork →
        Quiet cached ∨ PqEpochSupplyOpenAt config checks budget step.epochOrbit cached)
    -- An epoch end from Izar needs Izar's largest effective balance in whole increments.
    --
    -- The increment must be below `2^48`.
    (izarAligned : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      IzarAlignment preset fork)
    -- The slot takes `state` to `advanced`.
    (computed : advanceSlot config checks state = .ok advanced) :
    -- The state reached keeps the facts of the chain.
    ChainHolds config start step budget startEpoch blocks advanced ∧
      -- Take the case that the slot reached starts an epoch.
      (advanced.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 →
        -- A stronger bound on the supply holds there, with the rewards of past epochs only.
        (∃ whistled raised, FreshCharge start step budget startEpoch blocks advanced whistled
          raised) ∧
        -- Each effective balance is within the hysteresis multiple of its balance.
        EffectiveWithinBalances advanced) := by
  have stateEpoch := getCurrentEpoch_toNat state
  have advancedEpoch := getCurrentEpoch_toNat advanced
  have slot := advanceSlot_slot computed
  have bounded := holds.bounded
  have run := holds.run conditions (by
    rw [stateEpoch]
    exact (Nat.div_le_div_right (Nat.le_succ _)).trans within)
  have invariant := (advanceSlot_invariant holds.invariant computed).1
  have shaped := advanceSlot_shaped computed holds.shaped
  have wellFormed := holds.wellFormed.of_advanceSlot computed
  have flagged := holds.flagged.of_advanceSlot computed
  have resolved := holds.resolved.of_advanceSlot run.apart holds.wellFormed computed
  have early := holds.early.of_advanceSlot computed
  have voted : PendingVoted Set.univ advanced := by
    by_cases before : fork < .altair
    · exact holds.voted.of_advanceSlot before run.apart holds.early computed
    · exact PendingVoted.of_altair (Nat.le_of_not_lt before) advanced
  -- The epoch moves on by at most one.
  have moves : (getCurrentEpoch advanced).toNat = (getCurrentEpoch state).toNat ∨
      (getCurrentEpoch advanced).toNat = (getCurrentEpoch state).toNat + 1 := by
    rw [advancedEpoch, stateEpoch, slot, Nat.succ_div]
    split <;> simp
  have started : startEpoch ≤ (getCurrentEpoch advanced).toNat := by
    have := holds.started
    omega
  -- An empty slot keeps the count of blocks, and the bound on it only grows.
  have counted : blocks ≤ advanced.slot.toNat + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat := by
    have := holds.counted
    rw [slot]
    omega
  obtain ⟨whistled, raised, charge⟩ := holds.charged
  -- A slot keeps the assigned exits of slashed validators and the order of the pending queue.
  have exiting := (Internal.CapStep.advanceSlot computed).slashed_exit_assigned run.withdrawable
    holds.exiting
  have queued := holds.queued.advanceSlot computed
  have registrations : ∀ (heze : .hegota ≤ fork) (before : fork < .izar),
      RegistrationsReachable advanced ⟨heze, before⟩ := fun heze before =>
    advanceSlot_registrationsReachable computed (holds.registrations heze before)
  have sets : AttestingSetsWellFormed advanced := by
    by_cases pq : .pq ≤ fork
    · exact holds.sets.of_advanceSlot run.ring.seedRoom pq computed
    · exact .of_lt (Nat.lt_of_not_le pq) _
  have sizes : OrbitSizes config advanced := by
    by_cases pq : .pq ≤ fork
    · exact holds.orbitSizes.slot pq computed
    · exact fun late => (pq late).elim
  have ring : RingHolds advanced (getCurrentEpoch advanced).toNat := by
    by_cases pq : .pq ≤ fork
    · exact RingHolds.of_advanceSlot run.ring.1 run.ring.2 pq computed holds.ring
    · exact .of_lt (Nat.lt_of_not_le pq) _ _
  have fixedLe := UInt64.le_iff_toNat_le.mp (getCurrentEpoch_le_activityFixedEpoch state)
  obtain ⟨slotRun, advancedEq⟩ := advanceSlot_steps computed
  have sum := slotRun.next_toNat
  have cachedHolds := holds.of_processSlot run.ring.seedRoom slotRun.cachedOk
  have cachedBounded := bounded.of_processSlot slotRun.cachedOk
  have cachedEpoch : (getCurrentEpoch slotRun.cached).toNat = (getCurrentEpoch state).toNat := by
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, processSlot_slot slotRun.cachedOk]
  have nextEpoch : (getCurrentEpoch advanced).toNat =
      slotRun.next.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [advancedEq]
    exact getCurrentEpoch_toNat _
  obtain ⟨boundary, epochedOk⟩ | ⟨inside, unchanged⟩ :=
    processEpochIfLastSlot_cases slotRun.epochedOk
  · subst advancedEq
    have crossed := nextSlot_epoch_of_boundary sum boundary
    have nextIs : (state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat =
        (getCurrentEpoch state).toNat + 1 := by
      rw [← sum, crossed, stateEpoch]
    have startedState := holds.started
    have boundaryNat : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 := by
      have := congrArg UInt64.toNat boundary
      rwa [UInt64.toNat_mod, sum] at this
    -- The epoch keeps the bounds at the rewards of the epochs so far, one epoch further on.
    --
    -- From PQ the supply bound reads the open inputs of the epoch, and the potential bound is open.
    have opened := pqOpen boundaryNat slotRun.cached slotRun.cachedOk
    have cachedSigners := signers boundaryNat slotRun.cached slotRun.cachedOk
    -- After the epoch, each effective balance is within the multiple of its balance.
    have effectiveWithin : EffectiveWithinBalances slotRun.result := by
      have epoched : EffectiveWithinBalances slotRun.epoched :=
        EffectiveWithinBalances.of_processEpoch cachedHolds.invariant run.aligned
          (izarAligned boundaryNat) epochedOk
      exact epoched
    have elapsed : (getCurrentEpoch slotRun.result).toNat - startEpoch =
        (getCurrentEpoch state).toNat - startEpoch + 1 := by
      omega
    have advancedIs : (getCurrentEpoch slotRun.result).toNat =
        (getCurrentEpoch state).toNat + 1 := by
      omega
    -- The epoch raises the supply and the potential by at most the issuance.
    have effectiveLe := cachedBounded.effective_le run (by omega)
    have budgeted :
        max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum slotRun.cached) ≤
        budget := max_le ((le_max_left _ _).trans run.effectiveStart) effectiveLe
    have tripled := run.tripled
    have within := (RunBounded.size_le cachedBounded).trans run.load.1
    have perIncrement := (run.fit .phase0 (by decide)).perIncrement
    -- Before PQ, the rewards raise each measure by at most the issuance plus the epoch orbit term.
    have headRaised : fork < .pq → ∀ {measure : BeaconState preset fork → Nat},
        DeltasRaise measure → ReadsSupply measure → ∀ rewarded,
        EpochTrace (EpochStage.action config checks) [.justification, .inactivity, .rewards]
          slotRun.cached rewarded →
        measure rewarded ≤ measure slotRun.cached +
          (preset.epochIssuanceBeforeAltair budget + step.epochOrbit) :=
      fun early _ raise reads _ trace =>
        measure_le_of_head_of_signers_or_stake raise reads within early
          (increment_pos run.positive) perIncrement (by omega) budgeted
          cachedHolds.shaped.participationMatches cachedHolds.resolved (cachedSigners early) trace
    have supplied : balanceSum slotRun.epoched + pendingDepositSum slotRun.epoched ≤
        balanceSum slotRun.cached + pendingDepositSum slotRun.cached +
          preset.epochIssuanceBeforeAltair budget + step.epochOrbit := by
      by_cases pq : .pq ≤ fork
      · rcases opened pq with quiet | opened
        · -- With no flag set, the first three stages raise no supply, and the rest none either.
          obtain ⟨scored, rewarded, before, rewardedOk, tail⟩ := processEpoch_cut .rewards epochedOk
          have raised := measure_le_of_head_quiet deltasRaise_supply readsSupply_supply pq within
            quiet (EpochTrace.append_iff.mpr ⟨scored, before, .cons rewardedOk .nil⟩)
          have lowered := supply_le_of_tail (Nat.le_trans (by decide) pq) tail
          omega
        -- The chain gives the registry, the ring and the budget; the inputs give the rest.
        obtain ⟨scale, count, bound, inputs⟩ := opened pq
        have raised := processEpoch_supply_le_pq pq within (increment_pos run.positive)
          perIncrement (by omega) budgeted cachedHolds.shaped.participationMatches
          (cachedHolds.sets.inRange) cachedHolds.ring inputs.fits inputs.head epochedOk
        exact raised
      · have early := Nat.lt_of_not_le pq
        rcases cachedSigners early with withinActive | ⟨altair, -⟩
        · exact (processEpoch_supply_le_of_signers within early (increment_pos run.positive)
            perIncrement (by omega) budgeted cachedHolds.shaped.participationMatches
            cachedHolds.resolved withinActive epochedOk).trans (Nat.le_add_right _ _)
        obtain ⟨scored, rewarded, before, rewardedOk, tail⟩ := processEpoch_cut .rewards epochedOk
        have raised := headRaised early deltasRaise_supply readsSupply_supply rewarded
          (EpochTrace.append_iff.mpr ⟨scored, before, .cons rewardedOk .nil⟩)
        have lowered := supply_le_of_tail altair tail
        omega
    have epochBounded := RunBounded.of_processEpoch_of_run run cachedBounded
      cachedHolds.invariant (izarAligned boundaryNat) cachedHolds.shaped
      (by omega)
      (by rw [cachedEpoch]; exact run.first_le_ceilingAt fits holds.started)
      supplied cachedHolds.sets.inRange epochedOk
    have potential := processEpoch_supplyPotential_le (extra := step.epochOrbit)
      (budget := budget) cachedHolds.invariant.balancesMatch cachedHolds.queued.invariant
      (fun rewarded trace => by
        by_cases pq : .pq ≤ fork
        swap
        · have raised := headRaised (Nat.lt_of_not_le pq)
            (deltasRaise_shared ((getCurrentEpoch slotRun.cached).toNat + 1))
            (readsSupply_shared _) rewarded trace
          beta_reduce at raised
          omega
        rcases opened pq with quiet | opened
        · -- With no flag set, the rewards raise no potential.
          have raised := measure_le_of_head_quiet
            (deltasRaise_shared ((getCurrentEpoch slotRun.cached).toNat + 1))
            (readsSupply_shared _) pq within quiet trace
          beta_reduce at raised
          omega
        -- From PQ the rewards read the same inputs as the supply bound.
        obtain ⟨scale, count, bound, inputs⟩ := opened pq
        have raised := sharedPotential_le_of_head_pq pq within (increment_pos run.positive)
          perIncrement (by omega) budgeted cachedHolds.shaped.participationMatches
          cachedHolds.sets.inRange cachedHolds.ring inputs.fits inputs.head trace
        exact raised) epochedOk
    have slashedLe := processEpoch_slashedBalanceSum_le epochedOk
    rw [supplyPotential_eq_shared, supplyPotential_eq_shared, cachedEpoch] at potential
    -- Before the epoch, the capped weight is at most the rewards of one epoch.
    obtain ⟨whistled, raised, charge⟩ := cachedHolds.charged
    have capped := Nat.min_le_right
      (flagRewardWeight preset (blockPerIncrement preset config slotRun.cached) slotRun.cached +
        orbitFlagWeight preset (blockPerIncrement preset config slotRun.cached) slotRun.cached)
      (448 * (step.rewards +
        preset.departureReward fork *
          departingAt slotRun.cached (getCurrentEpoch slotRun.cached).toNat))
    -- The validators that leave at the epoch it ends join those that left before.
    have cachedKept : ActiveKept (activityFixedEpoch state) state slotRun.cached := by
      obtain ⟨writes, cachedEq⟩ := processSlot_ok slotRun.cachedOk
      rw [cachedEq]
      exact ActiveKept.of_validators rfl _
    have departingCached := departingAt_of_activeKept cachedKept (epoch :=
      (getCurrentEpoch state).toNat) fixedLe
    have departedCached := departedSince_of_activeKept cachedKept cachedEpoch fixedLe startEpoch
    -- At every fork the epoch keeps each departure so far and adds those at the epoch it ends.
    have departedNext := departedSince_add_departingAt_le_of_processEpoch epochedOk
      (t := slotRun.result) (first := startEpoch) rfl (by omega) (by omega)
    have shares : preset.departureReward fork * departedSince slotRun.cached startEpoch +
        preset.departureReward fork *
          departingAt slotRun.cached (getCurrentEpoch slotRun.cached).toNat ≤
        preset.departureReward fork * departedSince slotRun.result startEpoch := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ departedNext
    have supplyBefore := charge.supply
    have potentialBefore := charge.potential
    have slashedBefore := charge.slashed
    rw [cachedEpoch] at supplyBefore potentialBefore capped shares
    have splitBefore := Nat.mul_add ((getCurrentEpoch state).toNat - startEpoch)
      (step.rewards + step.epochOrbit)
      (preset.epochIssuanceBeforeAltair budget)
    have splitAfter := Nat.mul_add ((getCurrentEpoch state).toNat - startEpoch + 1)
      (step.rewards + step.epochOrbit)
      (preset.epochIssuanceBeforeAltair budget)
    have rewardsAfter := Nat.add_one_mul ((getCurrentEpoch state).toNat - startEpoch)
      (step.rewards + step.epochOrbit)
    have issuanceAfter := Nat.add_one_mul ((getCurrentEpoch state).toNat - startEpoch)
      (preset.epochIssuanceBeforeAltair budget)
    have fresh : FreshCharge start step budget startEpoch blocks slotRun.result
        whistled raised := by
      refine ⟨charge.quotient, ?_, ?_, ?_⟩
      · exact slashedLe.trans slashedBefore
      · show balanceSum slotRun.epoched + pendingDepositSum slotRun.epoched ≤ _
        rw [elapsed]
        omega
      · show sharedPotential slotRun.epoched _ + raised + _ ≤ _
        rw [elapsed, advancedIs]
        omega
    refine ⟨⟨started, invariant, shaped, wellFormed, resolved, early, voted, counted, ?_,
      ⟨whistled, raised, fresh.charge⟩, exiting, queued, flagged, registrations, sets,
      sizes, ring, holds.scheduled⟩, fun _ => ⟨⟨whistled, raised, fresh⟩, effectiveWithin⟩⟩
    rw [elapsed]
    -- The epoch raised the supply of the start by the epoch orbit term, one epoch's share.
    have raisedLe :
        (start.afterChain step blocks ((getCurrentEpoch state).toNat - startEpoch)).supply +
          step.epochOrbit ≤
        (start.afterChain step blocks ((getCurrentEpoch state).toNat - startEpoch + 1)).supply := by
      simp only [RunStart.afterChain, Nat.add_one_mul]
      omega
    exact (epochBounded.withSlot slotRun.next).raiseSupply raisedLe
  · -- Without the epoch step, the state after the slot is the cached state at the next slot.
    obtain ⟨writes, cachedEq⟩ := processSlot_ok slotRun.cachedOk
    have resultEq : advanced = { writes.apply state with slot := slotRun.next } := by
      rw [advancedEq, AdvanceSlotRun.result, unchanged, cachedEq]
    subst resultEq
    rw [cachedEq] at cachedBounded
    have same := nextSlot_epoch_of_inside sum inside
    have elapsed :
        (getCurrentEpoch { writes.apply state with slot := slotRun.next }).toNat - startEpoch =
        (getCurrentEpoch state).toNat - startEpoch := by
      omega
    have insideNat : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0 := by
      intro zero
      apply inside
      rw [← UInt64.toNat_inj, UInt64.toNat_mod, sum]
      simpa using zero
    obtain ⟨validatorsSame, epochSame, previousSame, currentSame, -, perIncrement, weight⟩ :=
      advanceSlot_flagsKept computed insideNat
    -- It keeps the sets, so the orbit's flags weigh the same.
    have orbitWeight := orbitFlagWeight_congr validatorsSame
      (SetsKept.of_eq (state := state) (after := writes.apply state)).2 previousSame currentSame
      epochSame
    -- Inside an epoch the slot keeps the registry, so who left the active set stays.
    have kept : ActiveKept (activityFixedEpoch state) state
        { writes.apply state with slot := slotRun.next } := ActiveKept.of_validators rfl _
    refine ⟨⟨started, invariant, shaped, wellFormed, resolved, early, voted, counted, ?_,
      ⟨whistled, raised, ?_⟩, exiting, queued, flagged, registrations, sets, sizes,
      ring, holds.scheduled⟩,
      fun zero => absurd (by rw [← sum]; exact zero) insideNat⟩
    · rw [elapsed]
      exact cachedBounded.withSlot slotRun.next
    · -- A slot inside an epoch keeps the supply, the potential and the weight of the flags.
      have epochEq : (getCurrentEpoch { writes.apply state with slot := slotRun.next }).toNat =
          (getCurrentEpoch state).toNat := by
        rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
        exact same
      have departed := departedSince_of_activeKept kept epochEq fixedLe startEpoch
      have departing := departingAt_of_activeKept kept (epoch := (getCurrentEpoch state).toNat)
        fixedLe
      refine ⟨charge.quotient, charge.slashed, ?_, ?_⟩
      · rw [elapsed, perIncrement, weight, orbitWeight, departed, epochEq, departing]
        exact charge.supply
      · rw [epochEq, perIncrement, weight, orbitWeight, departed, departing]
        exact charge.potential

/-- The upgrades due at a slot keep the attesting sets well formed.

They also keep the counts of the sets within the registry.

Before PQ no set is read, and the upgrade to PQ writes well formed sets within the registry. -/
private theorem AttestingSetsWellFormed.of_processUpgrades
    {forked after : ForkedBeaconState preset}
    (sets : AttestingSetsWellFormed forked.state ∧ OrbitSizes config forked.state)
    (computed : processUpgrades config checks forked = .ok after) :
    AttestingSetsWellFormed after.state ∧ OrbitSizes config after.state :=
  processUpgrades_induction
    (property := fun z => AttestingSetsWellFormed z.state ∧ OrbitSizes config z.state)
    (fun {_ post} _ stepOk => by
      by_cases crossed : Fork.pq ≤ post.val.fork
      · obtain ⟨_, _, -, reached, ok⟩ := upgradeNext_toPq stepOk crossed
        rw [reached]
        exact ⟨upgradeToIzar1880_attestingSetsWellFormed ok, upgradeToIzar1880_sizes ok⟩
      · exact ⟨.of_lt (Nat.lt_of_not_le crossed) _, fun late => (crossed late).elim⟩)
    sets computed

/-- The upgrades due at a slot keep the window of the ring at the current epoch.

Before PQ no set is read, and the upgrade to PQ writes the window of its epoch. -/
private theorem RingHolds.of_processUpgrades (three : preset.ATTESTING_SET_EPOCHS = 3)
    {forked after : ForkedBeaconState preset}
    (hold : RingHolds forked.state (getCurrentEpoch forked.state).toNat)
    (computed : processUpgrades config checks forked = .ok after) :
    RingHolds after.state (getCurrentEpoch after.state).toNat :=
  processUpgrades_induction
    (property := fun z => RingHolds z.state (getCurrentEpoch z.state).toNat)
    (fun {_ post} _ stepOk => by
      by_cases crossed : Fork.pq ≤ post.val.fork
      · obtain ⟨_, _, -, reached, ok⟩ := upgradeNext_toPq stepOk crossed
        rw [reached]
        exact RingHolds.of_upgradeToIzar1880 three ok
      · exact .of_lt (Nat.lt_of_not_le crossed) _ _)
    hold computed

/-- The upgrades due at a slot keep the facts of a chain, while the epoch is within the chain. -/
private theorem ChainHolds.of_processUpgrades
    -- The start of the bounds, the block step, the counts of the chain, and two forked states.
    {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch startEpoch blocks : Nat} {forked after : ForkedBeaconState preset}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The current epoch is at most the first epoch of the chain plus `epochs`.
    (counted : (getCurrentEpoch forked.state).toNat ≤ startEpoch + epochs)
    -- The state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    -- At the first slot of an epoch, the stronger bound on the supply holds.
    --
    -- Each effective balance is then also within the hysteresis multiple of its balance.
    (fresh : forked.state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 →
      (∃ whistled raised, FreshCharge start step budget startEpoch blocks forked.state whistled
        raised) ∧ EffectiveWithinBalances forked.state)
    -- An upgrade to Izar needs a positive unregistered delay, at least the withdrawal delay.
    (delays : .izar ≤ after.fork → config.UpgradeDelayFits)
    -- It also needs Electra's largest effective balance to be at most Izar's.
    (order : forked.fork < .izar → .izar ≤ after.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- At the first slot of an epoch, no validator has signed in it yet.
    (quiet : forked.state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 →
      QuietCurrent forked.state ∧ 0 < (getCurrentEpoch forked.state).toNat)
    -- The upgrades due take `forked` to `after`.
    (computed : processUpgrades config checks forked = .ok after) :
    -- The state after the upgrades keeps the facts of the chain.
    ChainHolds config start step budget startEpoch blocks after.state := by
  by_cases first : forked.state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0
  swap
  · -- Off the first slot of an epoch, no upgrade is due.
    have notDue : upgradeDue config forked = false := by
      unfold upgradeDue
      have : (forked.state.slot % preset.SLOTS_PER_EPOCH == 0) = false := by
        rw [beq_eq_false_iff_ne]
        intro zero
        apply first
        rw [← UInt64.toNat_mod, zero]
        rfl
      rw [this, Bool.false_and]
    rw [processUpgrades] at computed
    simp only [notDue, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
      at computed
    subst computed
    exact holds
  obtain ⟨⟨whistled, raised, charge⟩, -⟩ := fresh first
  have slotEq := processUpgrades_slot computed
  have epochEq : getCurrentEpoch after.state = getCurrentEpoch forked.state := by
    unfold getCurrentEpoch
    rw [slotEq]
  have bounded := holds.bounded
  have run := holds.run conditions counted
  have budgeted := bounded.effective_le run (by omega)
  have firstLe := run.first_le_ceilingAt fits holds.started
  -- The supply before the upgrades is within the budget, which covers what Electra queues.
  have supplyBudget := run.supply_le_budget
  have supplyBounded := bounded.supply
  have issuanceLe := Nat.mul_le_mul_right (preset.epochIssuanceBeforeAltair budget)
    (by omega : (getCurrentEpoch forked.state).toNat - startEpoch ≤ epochs)
  have potentialLe := processUpgrades_sharedPotential_le (budget := budget) run.caps order
    holds.shaped (by omega) computed (getCurrentEpoch forked.state).toNat
  obtain ⟨supplyLe, slashedEq⟩ := processUpgrades_supply_le holds.shaped.balancesMatch computed
  have supplyBefore := charge.supply
  have potentialBefore := charge.potential
  -- The upgrades keep who left the active set.
  --
  -- Before PQ they keep activity, and the upgrade to PQ preserves every departure before its epoch.
  have departed := processUpgrades_departedSince computed startEpoch
  have shareLe := Nat.mul_le_mul_right (departedSince forked.state startEpoch)
    (departureReward_mono (preset := preset) (processUpgrades_fork_le computed))
  -- An upgrade to Izar uses the room that the bound has from Izar, within the registry's load.
  have size : after.state.validators.data.size ≤ start.load :=
    -- An upgrade adds a validator only in the place of a pending deposit.
    have load := processUpgrades_induction
      (property := fun z => registryLoadFactor z.fork * registryLoad z.state ≤ start.load)
      (fun held ok => (upgradeNext_weightedRegistryLoad_le ok).trans held) bounded.load computed
    have factor : 1 ≤ registryLoadFactor after.fork := one_le_registryLoadFactor _
    (Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_left _ factor).trans load)
  have room : (if .izar ≤ forked.fork then izarPotentialRise preset start.load else 0) +
      (if forked.fork < .izar ∧ .izar ≤ after.fork then
        izarPotentialRise preset after.state.validators.data.size else 0) ≤
      if .izar ≤ after.fork then izarPotentialRise preset start.load else 0 := by
    by_cases started : .izar ≤ forked.fork
    · rw [ite_eq_left started, ite_eq_left
        (show .izar ≤ after.fork from Nat.le_trans started (processUpgrades_fork_le computed)),
        ite_eq_right fun both => absurd both.1 (Nat.not_lt_of_le started)]
      exact Nat.le_refl _
    · rw [ite_eq_right started, Nat.zero_add]
      by_cases late : .izar ≤ after.fork
      · rw [ite_eq_left ⟨Nat.lt_of_not_le started, late⟩, ite_eq_left late]
        exact Nat.mul_le_mul_right _ size
      · rw [ite_eq_right fun both => late both.2]
        exact Nat.zero_le _
  have fresh : FreshCharge start step budget startEpoch blocks after.state whistled raised := by
    refine ⟨charge.quotient, slashedEq.trans_le charge.slashed, ?_, ?_⟩ <;>
      rw [epochEq, departed] <;> omega
  refine ⟨?_, (processUpgrades_invariant holds.invariant computed).1,
    processUpgrades_shaped run.caps order computed holds.shaped,
    holds.wellFormed.of_processUpgrades computed, holds.resolved.of_processUpgrades computed,
    holds.early.of_processUpgrades computed, holds.voted.of_processUpgrades computed,
    by rw [slotEq]; exact holds.counted, ?_, ⟨whistled, raised, fresh.charge⟩,
    (Internal.CapStep.processUpgrades run.caps order computed).slashed_exit_assigned
      run.withdrawable holds.exiting,
    holds.queued.processUpgrades
      (fun _ pq => ⟨(delays pq).delay, Nat.lt_of_lt_of_le run.withdrawable (delays pq).delay⟩)
      computed,
    holds.flagged.of_processUpgrades holds.wellFormed (fun _ _ => quiet first) computed,
    processUpgrades_induction
      (property := fun z => ∀ (heze : .hegota ≤ z.fork) (before : z.fork < .izar),
        RegistrationsReachable z.state ⟨heze, before⟩)
      (fun held stepOk late before => upgradeNext_registrationsReachable stepOk held late before)
      holds.registrations computed,
    (AttestingSetsWellFormed.of_processUpgrades ⟨holds.sets, holds.orbitSizes⟩ computed).1,
    (AttestingSetsWellFormed.of_processUpgrades ⟨holds.sets, holds.orbitSizes⟩ computed).2,
    RingHolds.of_processUpgrades run.ring.2 holds.ring computed,
    processUpgrades_induction (property := fun z => z.fork ≠ .izar)
      (fun _ ok => upgradeNext_fork_ne_izar ok) holds.scheduled computed⟩
  · rw [epochEq]
    exact holds.started
  · rw [epochEq]
    exact bounded.of_processUpgrades holds.invariant run.aligned
      (fun _ => run.effective_le_budget (by omega)) firstLe computed

/-- One slot of a chain keeps its facts, with the upgrades on the way.

From PQ it takes, at the end of an epoch, that no flag is set (`Quiet`) or `PqEpochSupplyOpenAt`.

A slot that crosses Izar needs Electra's largest effective balance to be at most Izar's (`order`).

Take a preset whose Izar maximum is 1,024 ETH, and a validator with 2,048 ETH.

The upgrade stores a maximum of at least its effective balance, which is then above 1,024 ETH. -/
theorem ChainHolds.of_advanceSlotAcross_quiet
    -- The start of the bounds, the block step, the counts of the chain, and two forked states.
    {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch startEpoch blocks : Nat} {forked next : ForkedBeaconState preset}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    -- The epoch of the next slot is at most the first epoch of the chain plus the epochs.
    (within : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- At the end of an epoch before PQ, the signers hold at most the active balance.
    (signers : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → forked.fork < .pq →
        SignersWithinActive cached ∨ StakeCovers budget
          (preset.epochIssuanceBeforeAltair budget + step.epochOrbit) cached)
    -- From PQ, the epoch sets no flag or meets the open inputs of its supply and potential bounds.
    (pqOpen : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → .pq ≤ forked.fork →
        Quiet cached ∨ PqEpochSupplyOpenAt config checks budget step.epochOrbit cached)
    -- An epoch end from Izar needs Izar's largest effective balance in whole increments.
    --
    -- The increment must be below `2^48`.
    (izarAligned : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      IzarAlignment preset forked.fork)
    -- An upgrade to Izar needs a positive unregistered delay, at least the withdrawal delay.
    (delays : .izar ≤ next.fork → config.UpgradeDelayFits)
    -- It also needs Electra's largest effective balance to be at most Izar's.
    (order : forked.fork < .izar → .izar ≤ next.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The slot and the upgrades due take `forked` to `next`.
    (computed : advanceSlotAcross config checks forked = .ok next) :
    -- The state reached keeps the facts of the chain.
    ChainHolds config start step budget startEpoch blocks next.state := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  have advancedEpoch : (getCurrentEpoch advanced).toNat ≤ startEpoch + epochs := by
    rw [getCurrentEpoch_toNat, advanceSlot_slot advancedOk]
    exact within
  obtain ⟨advancedHolds, fresh⟩ :=
    ChainHolds.of_advanceSlot conditions fits holds within signers pqOpen izarAligned
      advancedOk
  -- A slot that starts an epoch crossed it, so the epoch processing left no signer in it.
  have quiet : advanced.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 →
      QuietCurrent advanced ∧ 0 < (getCurrentEpoch advanced).toNat := by
    intro boundary
    have crossed : (getCurrentEpoch forked.state).toNat < (getCurrentEpoch advanced).toNat := by
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, advanceSlot_slot advancedOk]
      rw [advanceSlot_slot advancedOk] at boundary
      have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by have := conditions.run.slots; omega
      rw [Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero boundary)]
      omega
    exact ⟨advanceSlot_quietCurrent_of_lt advancedOk crossed, by omega⟩
  exact ChainHolds.of_processUpgrades (forked := ⟨forked.fork, advanced⟩) conditions fits
    advancedEpoch advancedHolds fresh delays order quiet upgraded

/-- One slot of a chain keeps its facts, with the upgrades on the way.

The epoch of the next slot is at most the first epoch of the chain plus the number of epochs.

The chain then ends by the last epoch of the conditions.

At the end of an epoch before PQ, the signers hold at most the active balance.

From PQ it takes `PqEpochSupplyOpenAt` at the end of an epoch.

A slot that crosses Izar needs Electra's largest effective balance to be at most Izar's (`order`).

Take a preset whose Izar maximum is 1,024 ETH, and a validator with 2,048 ETH.

The upgrade stores a maximum of at least its effective balance, which is then above 1,024 ETH. -/
theorem ChainHolds.of_advanceSlotAcross {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch startEpoch blocks : Nat} {forked next : ForkedBeaconState preset}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch)
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (within : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    (signers : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → forked.fork < .pq →
        SignersWithinActive cached)
    -- From PQ, the epoch meets the open inputs of its supply and potential bounds.
    (pqOpen : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → .pq ≤ forked.fork →
        PqEpochSupplyOpenAt config checks budget step.epochOrbit cached)
    -- An epoch end from Izar needs Izar's largest effective balance in whole increments.
    --
    -- The increment must be below `2^48`.
    (izarAligned : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      IzarAlignment preset forked.fork)
    -- An upgrade to Izar needs a positive unregistered delay, at least the withdrawal delay.
    (delays : .izar ≤ next.fork → config.UpgradeDelayFits)
    -- It also needs Electra's largest effective balance to be at most Izar's.
    (order : forked.fork < .izar → .izar ≤ next.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (computed : advanceSlotAcross config checks forked = .ok next) :
    ChainHolds config start step budget startEpoch blocks next.state :=
  ChainHolds.of_advanceSlotAcross_quiet conditions fits holds within
    (fun boundary cached cachedOk early => .inl (signers boundary cached cachedOk early))
    (fun boundary cached cachedOk pq => .inr (pqOpen boundary cached cachedOk pq)) izarAligned
    delays order computed

/-- From PQ, at the end of each epoch that a run of slots reaches, `PqEpochSupplyOpenAt` holds.

This is the open assumption of the PQ run supply bound in PQ-FORK. Before PQ nothing is assumed. -/
def PqEpochSupplyOpen (config : Config) (checks : SignatureChecks) (budget extra : Nat)
    (forked : ForkedBeaconState preset) (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
    ∀ cached, processSlot reached.state = .ok cached → .pq ≤ reached.fork →
      PqEpochSupplyOpenAt config checks budget extra cached

/-- The PQ run supply bound with an epoch orbit term holds with any larger one. -/
theorem PqEpochSupplyOpen.mono {config : Config} {checks : SignatureChecks}
    {budget extra more : Nat} {forked : ForkedBeaconState preset} {count : Nat}
    (opened : PqEpochSupplyOpen config checks budget extra forked count) (le : extra ≤ more) :
    PqEpochSupplyOpen config checks budget more forked count :=
  fun steps below reached reachedOk boundary cached cachedOk pq =>
    fun pq' => by
      obtain ⟨scale, count, bound, inputs⟩ :=
        opened steps below reached reachedOk boundary cached cachedOk pq pq'
      obtain ⟨slack, part, fits⟩ := inputs.fits
      exact ⟨scale, count, bound, { inputs with fits := ⟨slack, part, fun curve ok =>
        (fits curve ok).trans (Nat.add_le_add_left le _)⟩ }⟩

/-- From PQ, the inputs of the epoch of a chain that no proof covers yet.

They are read at the state that ends the epoch.

They are for an orbit scale, candidate count and base-reward bound.

`PqEpochOpenAt` asks for some.

The chain proves the other inputs of `PqRunInputs` itself (`PqRunInputs.of_chain`).

PQ-FORK lists each open field with its route. -/
structure PqEpochOpen (config : Config) (checks : SignatureChecks) (start : RunStart)
    (step : BlockStep) (budget epochs : Nat) {fork : Fork} (state : BeaconState preset fork)
    (pq : .pq ≤ fork) (scale count bound : Nat) : Prop where
  /-- The flag numerators fit at the PQ cap using the root of the base reward total. -/
  fit : RewardsFitRoot preset config (capMaxAt preset fork).toNat budget start.scores 0
  /-- The chain's epochs are within the horizon at the PQ cap. -/
  horizon : epochs ≤ preset.horizon config start.scores (capMaxAt preset fork).toNat
  /-- The rewards ceiling at the PQ cap fits 63 bits. -/
  half : preset.rewardsCeiling budget (capMaxAt preset fork).toNat < 2 ^ 63
  /-- The supply at the top of the chain, with one epoch and the orbit's issuance, fits 63 bits. -/
  orbitRoom : (start.chainTop preset step epochs).supply +
    epochs * preset.epochIssuanceBeforeAltair budget + preset.epochIssuanceBeforeAltair budget +
    step.epochOrbit < 2 ^ 63
  /-- At the state after the scores, the orbit fits its issuance bound and its scaling. -/
  head : ∀ scored, EpochTrace (EpochStage.action config checks) [.justification, .inactivity]
      state scored →
    OrbitHeadFit config scored pq count bound ∧ OrbitScaleFit scored pq scale ∧
      BaseRewardRoom scored
  /-- The epoch orbit term of the step covers the orbit's issuance in one epoch. -/
  fits : PqIssuanceFits config state pq budget step.epochOrbit scale count bound
  /-- The cached flag numerators fit before justification and the score updates. -/
  numerator : PqFlagNumeratorFits config state (capMaxAt preset fork).toNat
  /-- The scaled rewards fit at the PQ cap. -/
  rewardsFit : preset.baseRewardCeiling (capMaxAt preset fork).toNat * 26 < 2 ^ 38 * 64 ∧
    preset.rewardsCeilingPq budget scale (capMaxAt preset fork).toNat < 2 ^ 64
  /-- Before the attesting-set update, these fit 64 bits together:

  three times the largest PQ effective balance and one exit churn ceiling (pq-orbit 5f07d0fe8).

  That ceiling counts the effective balances. -/
  movedRoom : ∀ moved,
    EpochTrace.run (EpochStage.action config checks)
        (readyStages ++ [.syncCommittees, .proposerLookahead]) state = .ok moved →
      3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat + exitChurnCeiling config moved < 2 ^ 64

/-- From PQ, the open inputs of the epoch of a chain, for some scale, count and bound. -/
def PqEpochOpenAt (config : Config) (checks : SignatureChecks) (start : RunStart)
    (step : BlockStep) (budget epochs : Nat) {fork : Fork} (state : BeaconState preset fork)
    (pq : .pq ≤ fork) : Prop :=
  ∃ scale count bound, PqEpochOpen config checks start step budget epochs state pq scale count bound

/-- The inputs of the supply bound, projected from the open inputs of an epoch. -/
theorem PqEpochOpen.supplyInputs {config : Config} {checks : SignatureChecks} {start : RunStart}
    {step : BlockStep} {budget epochs : Nat} {fork : Fork} {state : BeaconState preset fork}
    {pq : .pq ≤ fork} {scale count bound : Nat}
    (opened : PqEpochOpen config checks start step budget epochs state pq scale count bound) :
    PqEpochSupplyInputs config checks budget step.epochOrbit state pq scale count bound :=
  ⟨fun scored trace =>
    ⟨(opened.head scored trace).1, fun set read => ((opened.head scored trace).2.1 set read).2.2⟩,
    opened.fits⟩

/-- The open inputs of an epoch give `PqEpochSupplyOpenAt`. -/
theorem PqEpochOpenAt.supplyOpen {config : Config} {checks : SignatureChecks} {start : RunStart}
    {step : BlockStep} {budget epochs : Nat} {fork : Fork} {state : BeaconState preset fork}
    {pq : .pq ≤ fork} (opened : PqEpochOpenAt config checks start step budget epochs state pq) :
    PqEpochSupplyOpenAt config checks budget step.epochOrbit state := fun _ => by
  obtain ⟨scale, count, bound, inputs⟩ := opened
  exact ⟨scale, count, bound, inputs.supplyInputs⟩

/-- From PQ, at the end of each epoch that a run of slots reaches, the epoch's open inputs hold.

Before PQ nothing is assumed. -/
def PqEpochsOpen (config : Config) (checks : SignatureChecks) (start : RunStart)
    (step : BlockStep) (budget epochs : Nat) (forked : ForkedBeaconState preset) (n : Nat) :
    Prop :=
  ∀ steps < n, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
    ∀ cached, processSlot reached.state = .ok cached → ∀ pq : .pq ≤ reached.fork,
      PqEpochOpenAt config checks start step budget epochs cached pq

/-- A checked arithmetic obstruction for the open PQ run supply bound.

The theorem fixes three numerical bounds and lets every witness exceed them.

The first bound is a previous set of 20,971,520 candidates, the registry at the chain's load bound.

The second is the base reward of a validator that holds the whole active stake of 10^12 Gwei.

That reward is `64 * 10^6` Gwei: 1000 increments at the rate of the 10^12 Gwei curve.

The third is the set's seats, 10,240 times the `min 2048` orbit.

At mainnet's 1,024-seat orbit those candidates give a scale of 20,480, which meets this bound.

Nothing bounds `slack` from below.

Every witness with at least those bounds fails the arithmetic of `PqIssuanceFits`.

Both issuance bounds only grow with each witness.

The theorem does not show that a state of a chain meets the three bounds.

Derivability of `PqEpochSupplyOpenAt` from the facts of a chain stays open.

So does reachability of the numbers from genesis. -/
theorem PqEpochSupplyOpenAt.counterexample_mainnet :
    ∀ count bound scale slack : Nat,
      20971520 ≤ count →
      64000000 ≤ bound →
      20971520 ≤ scale * 2048 →
      Preset.mainnet.pqSlackIssuance (10 ^ 12) slack +
          min (orbitIssuance count bound)
            (orbitIssuanceRootSlack Preset.mainnet scale (2 ^ 57) slack (10 ^ 12)) >
        Preset.mainnet.epochIssuanceBeforeAltair (2 ^ 57) + 10891518894144 := by
  intro count bound scale slack countLe boundLe scaleLe
  -- The first bound stands for a previous set at the registry load that the chain keeps.
  have increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 10 ^ 9 := by decide
  have factor : Preset.mainnet.BASE_REWARD_FACTOR.toNat = 64 := by decide
  have root : (10 ^ 12 : Nat).sqrt = 10 ^ 6 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have budgetRoot : (2 ^ 57 : Nat).sqrt = 379625062 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have maxBudget : max (10 ^ 9 : Nat) (2 ^ 57) = 2 ^ 57 := by
    decide
  -- No hypothesis bounds the slack, so zero is its smallest value.
  have ordLe : 56000112 ≤ Preset.mainnet.pqSlackIssuance (10 ^ 12) slack := by
    unfold Preset.pqSlackIssuance
    rw [increment, factor, root]
    have pos : 0 ≤ (slack + 10 ^ 9 - 1) / 10 ^ 9 * (64000000000 / 10 ^ 6) := Nat.zero_le _
    omega
  -- The count form at the witnesses the head forces, and its growth with each.
  have countForm : 1174405120000000 ≤ orbitIssuance count bound := by
    unfold orbitIssuance
    -- The reward is 1000 increments at the rate of the 10^12 Gwei curve.
    have perFlag : 64000000 * 56 / 64 ≤ bound * 56 / 64 :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ boundLe)
    calc 1174405120000000 = 20971520 * (64000000 * 56 / 64) := by omega
      _ ≤ 20971520 * (bound * 56 / 64) := Nat.mul_le_mul_left _ perFlag
      _ ≤ count * (bound * 56 / 64) := Nat.mul_le_mul_right _ countLe
  -- The root form at the witnesses the head forces, and its growth with each.
  have rootForm : 217692196700160 ≤
      orbitIssuanceRootSlack Preset.mainnet scale (2 ^ 57) slack (10 ^ 12) := by
    unfold orbitIssuanceRootSlack
    rw [increment, factor, maxBudget, budgetRoot, root]
    -- The seats bound the scale at 10,240, the candidates over 2048 seats; 1,024 seats give 20,480.
    have scaleRoom : 10240 ≤ scale := by omega
    have inner : 21259003584 ≤
        (64 * (379625062 + 2) + (slack + 10 ^ 9 - 1) / 10 ^ 9 * (64000000000 / 10 ^ 6)) *
          56 / 64 := by
      have pos : 0 ≤ (slack + 10 ^ 9 - 1) / 10 ^ 9 * (64000000000 / 10 ^ 6) := Nat.zero_le _
      omega
    calc 217692196700160 = 10240 * 21259003584 := by omega
      _ ≤ 10240 * ((64 * (379625062 + 2) + (slack + 10 ^ 9 - 1) / 10 ^ 9 *
            (64000000000 / 10 ^ 6)) * 56 / 64) := Nat.mul_le_mul_left _ inner
      _ ≤ scale * ((64 * (379625062 + 2) + (slack + 10 ^ 9 - 1) / 10 ^ 9 *
            (64000000000 / 10 ^ 6)) * 56 / 64) := Nat.mul_le_mul_right _ scaleRoom
  -- The allowance is 24,296,004,096 Gwei of issuance plus 10,891,518,894,144 Gwei of orbit term.
  have issuance : Preset.mainnet.epochIssuanceBeforeAltair (2 ^ 57) = 24296004096 := by
    unfold Preset.epochIssuanceBeforeAltair
    rw [factor, budgetRoot]
  rw [issuance]
  -- Both issuance bounds only grow with each witness, so the smallest ones fail first.
  have least : 217692196700160 ≤ min (orbitIssuance count bound)
      (orbitIssuanceRootSlack Preset.mainnet scale (2 ^ 57) slack (10 ^ 12)) :=
    le_min (le_trans (by omega) countForm) rootForm
  omega

/-- The PQ inputs of the run at a state of a chain: the chain proves all but the open ones.

The facts of the sets come from the chain.

The window, the core entry budget and the draws of the payload committees come from the run.

`PqRunInputs.epochInputs` gives them. -/
theorem PqRunInputs.of_chain {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch startEpoch blocks elapsed scale count bound : Nat} {fork : Fork}
    {state : BeaconState preset fork} {pq : .pq ≤ fork}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (holds : ChainHolds config start step budget startEpoch blocks state)
    (counted : blocks ≤ preset.chainBlocks epochs) (le : elapsed ≤ epochs)
    (opened : PqEpochOpen config checks start step budget epochs state pq scale count bound) :
    PqRunInputs config checks (start.afterChain step blocks elapsed) budget epochs elapsed state pq
      scale count bound := by
  have run := conditions.run
  -- The supply after the blocks and epochs so far is at most the supply at the top of the chain.
  have supplyLe : (start.afterChain step blocks elapsed).supply ≤
      (start.chainTop preset step epochs).supply := by
    have blocksLe := Nat.mul_le_mul_right step.supply counted
    have epochsLe := Nat.mul_le_mul_right (step.rewards + step.epochOrbit)
      (show elapsed + 1 ≤ epochs + 1 + 1 by omega)
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks]
    omega
  have room := opened.orbitRoom
  exact
    { fit := opened.fit
      horizon := opened.horizon
      half := opened.half
      orbitRoom := by
        obtain ⟨slack, part, fits⟩ := opened.fits
        refine ⟨slack, part, fun curve ok => ?_⟩
        have := fits curve ok
        omega
      inRange := holds.sets.inRange
      nodup := holds.sets.nodup
      ring := holds.ring
      head := opened.head
      numerator := opened.numerator
      rewardsFit := opened.rewardsFit
      movedRoom := opened.movedRoom }

/-- Each epoch that a run of slots ends before PQ.

It makes the theorems that take it cover only runs that end before PQ.

From PQ no proved bound keeps the rewards within 64 bits at the budget, so PQ-FORK records the cut.
-/
def EpochsBeforePq (config : Config) (checks : SignatureChecks)
    (forked : ForkedBeaconState preset) (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 → reached.fork < .pq

/-- At a due upgrade from Heze the indices must fit and the preset must satisfy three bounds.

Electra's cap is at most Izar's, Izar's cap is below `2^63` and the slots per epoch fit the orbit.

Mainnet and minimal prove all three. -/
def IzarUpgradeIndicesAt (config : Config) (checks : SignatureChecks)
    (forked : ForkedBeaconState preset) : Prop :=
  ∀ advanced, advanceSlot config checks forked.state = .ok advanced →
    ∀ upgrading, UpgradesPass config checks ⟨forked.fork, advanced⟩ upgrading →
      upgradeDue config upgrading = true →
      ∀ pre : BeaconState preset .hegota, upgrading = ⟨.hegota, pre⟩ →
        UpgradeIndicesInside pre ∧ IzarUpgradeBounds preset config

/-- Each due Heze upgrade needs the indices and three bounds, all proved for mainnet and minimal.

Electra's cap is at most Izar's, Izar's cap is below `2^63` and the slots per epoch fit the orbit.

A run with no such upgrade needs none of these facts. -/
def IzarUpgradeIndices (config : Config) (checks : SignatureChecks)
    (forked : ForkedBeaconState preset) (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    IzarUpgradeIndicesAt config checks reached

private theorem UpgradesPass.steps {x y : ForkedBeaconState preset}
    (pass : UpgradesPass config checks x y) :
    Relation.ReflTransGen (fun a b : ForkedBeaconState preset =>
      upgradeDue config a = true ∧ ∃ next, upgradeNext config checks a = .ok next ∧ next.val = b)
      x y := by
  induction pass with
  | refl => exact .refl
  | step due ok _ ih => exact .head ⟨due, _, ok, rfl⟩ ih

/-- The history from Phase 0 supplies the queue indices, including at a same-slot upgrade. -/
theorem IzarUpgradeIndices.of_genesis {g forked : ForkedBeaconState preset} {count : Nat}
    (genesis : Genesis config checks g) (run : Run config checks g forked)
    (bounds : IzarUpgradeBounds preset config) : IzarUpgradeIndices config checks forked count := by
  intro steps _ reached reachedOk advanced advancedOk upgrading passes _ pre same
  subst upgrading
  have history := run.chainSteps.trans (advanceSlotsAcross_chainSteps reachedOk)
  refine ⟨upgradeIndicesInside_of_steps genesis.phase0 ?_ advancedOk passes.steps, bounds⟩
  refine Relation.ReflTransGen.mono ?_ _ _ history
  intro x y step
  cases step with
  | slot ok => exact .inl ok
  | block engine signed validate ok => exact .inr ⟨_, _, _, engine, signed, validate, rfl, rfl, ok⟩

private theorem UpgradesPass.inside {x y : ForkedBeaconState preset}
    (pass : UpgradesPass config checks x y)
    (held : x.fork < .izar → UpgradeIndicesInside x.state) :
    y.fork < .izar → UpgradeIndicesInside y.state := by
  induction pass with
  | refl => exact held
  | @step _ _ next _ ok _ ih =>
    exact ih fun early => .upgradeNext early (held (Nat.lt_trans next.property early)) ok

/-- A checkpoint with valid indices supplies them for the whole run of slots.

A checkpoint from Izar needs none. -/
theorem IzarUpgradeIndices.of_start {forked : ForkedBeaconState preset} {count : Nat}
    (inside : forked.fork < .izar → UpgradeIndicesInside forked.state)
    (bounds : IzarUpgradeBounds preset config) :
    IzarUpgradeIndices config checks forked count := by
  intro steps _ reached reachedOk advanced advancedOk upgrading passes _ pre same
  subst upgrading
  have kept : reached.fork < .izar → UpgradeIndicesInside reached.state := by
    have history := advanceSlotsAcross_chainSteps reachedOk
    clear passes advancedOk advanced reachedOk
    induction history with
    | refl => exact inside
    | tail _ step ih =>
      cases step with
      | slot ok => exact UpgradeIndicesInside.advanceSlotAcross ih ok
      | block _ _ _ ok => exact fun early => (ih early).applySignedBlock early ok
  exact ⟨passes.inside (fun early => .advanceSlot early (kept early) advancedOk)
    (show Fork.hegota < .izar by decide), bounds⟩

/-- At a due Heze state that meets the run bounds, enough validators register and the draws end. -/
def IzarUpgradeInputsAt (config : Config) (checks : SignatureChecks)
    (forked : ForkedBeaconState preset) : Prop :=
  ∀ advanced, advanceSlot config checks forked.state = .ok advanced →
    ∀ upgrading, UpgradesPass config checks ⟨forked.fork, advanced⟩ upgrading →
      upgradeDue config upgrading = true →
      ∀ pre : BeaconState preset .hegota, upgrading = ⟨.hegota, pre⟩ →
        IzarUpgradeContext config pre →
          EnoughRegistered config pre ∧ IzarPqUpgradeDrawsEnd config pre

/-- Every successful prefix of the run meets the inputs of its next Izar upgrade. -/
def IzarUpgradeInputs (config : Config) (checks : SignatureChecks)
    (forked : ForkedBeaconState preset) (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    IzarUpgradeInputsAt config checks reached

/-- The same inputs without the guard on the run bounds. -/
def IzarUpgradeInputsTotal (config : Config) (checks : SignatureChecks)
    (forked : ForkedBeaconState preset) (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    ∀ advanced, advanceSlot config checks reached.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨reached.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true →
        ∀ pre : BeaconState preset .hegota, upgrading = ⟨.hegota, pre⟩ →
          EnoughRegistered config pre ∧ IzarPqUpgradeDrawsEnd config pre

theorem IzarUpgradeInputsTotal.toInputs {forked : ForkedBeaconState preset} {count : Nat}
    (total : IzarUpgradeInputsTotal config checks forked count) :
    IzarUpgradeInputs config checks forked count :=
  fun steps below reached ok advanced slot upgrading pass due pre same _ =>
    total steps below reached ok advanced slot upgrading pass due pre same

/-- A due upgrade from Heze starts in the epoch of the Izar fork. -/
private theorem heze_due_epoch {pre : BeaconState preset .hegota}
    (due : upgradeDue config ⟨.hegota, pre⟩ = true) :
    pre.slot.toNat / preset.SLOTS_PER_EPOCH.toNat = config.IZAR_FORK_EPOCH.toNat := by
  simp only [upgradeDue, Config.nextConsensusFork, Option.any_some, Bool.and_eq_true,
    beq_iff_eq] at due
  have epoch := congrArg UInt64.toNat due.2
  simpa only [computeEpochAtSlot, UInt64.toNat_div] using epoch

private theorem UpgradesPass.slot {x y : ForkedBeaconState preset}
    (pass : UpgradesPass config checks x y) : y.state.slot = x.state.slot := by
  induction pass with
  | refl => rfl
  | step _ ok _ ih => exact ih.trans (upgradeFrame_upgradeNext ok).slot

private theorem run_slot :
    ∀ (count : Nat) {forked next : ForkedBeaconState preset},
      advanceSlotsAcross config checks count forked = .ok next →
      next.state.slot.toNat = forked.state.slot.toNat + count
  | 0, _, _, computed => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    rfl
  | count + 1, _, _, computed => by
    simp only [advanceSlotsAcross, bind_ok_iff] at computed
    obtain ⟨middle, first, rest⟩ := computed
    obtain ⟨advanced, slot, upgraded⟩ := bind_ok_iff.mp first
    rw [run_slot count rest, processUpgrades_slot upgraded, advanceSlot_slot slot]
    omega

/-- A run of slots that ends before the epoch of the Izar fork meets no due upgrade from Heze. -/
private theorem heze_not_due_before {forked reached : ForkedBeaconState preset} {count steps : Nat}
    (before : (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat <
      config.IZAR_FORK_EPOCH.toNat)
    (below : steps < count) (ok : advanceSlotsAcross config checks steps forked = .ok reached)
    {advanced : BeaconState preset reached.fork}
    (slot : advanceSlot config checks reached.state = .ok advanced)
    {pre : BeaconState preset .hegota}
    (pass : UpgradesPass config checks ⟨reached.fork, advanced⟩ ⟨.hegota, pre⟩)
    (due : upgradeDue config ⟨.hegota, pre⟩ = true) : False := by
  have epoch := heze_due_epoch due
  have same : pre.slot.toNat = forked.state.slot.toNat + steps + 1 := by
    rw [show pre.slot = advanced.slot from pass.slot, advanceSlot_slot slot,
      run_slot steps ok]
  have := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat)
    (show pre.slot.toNat ≤ forked.state.slot.toNat + count by omega)
  omega

/-- A run that ends before the epoch of the Izar fork needs no indices and no bounds. -/
theorem IzarUpgradeIndices.of_before {forked : ForkedBeaconState preset} {count : Nat}
    (before : (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat <
      config.IZAR_FORK_EPOCH.toNat) : IzarUpgradeIndices config checks forked count := by
  intro steps below reached ok advanced slot upgrading pass due pre same
  subst upgrading
  exact (heze_not_due_before before below ok slot pass due).elim

/-- A run that ends before the epoch of the Izar fork needs no registrations and no draws. -/
theorem IzarUpgradeInputs.of_before {forked : ForkedBeaconState preset} {count : Nat}
    (before : (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat <
      config.IZAR_FORK_EPOCH.toNat) : IzarUpgradeInputs config checks forked count := by
  intro steps below reached ok advanced slot upgrading pass due pre same _
  subst upgrading
  exact (heze_not_due_before before below ok slot pass due).elim

private theorem heze_not_due (slots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (far : config.IZAR_FORK_EPOCH.toNat = 2 ^ 64 - 1) (pre : BeaconState preset .hegota)
    (due : upgradeDue config ⟨.hegota, pre⟩ = true) : False := by
  have epoch := heze_due_epoch due
  have := Nat.div_le_div_left slots (by decide : 0 < 2) (a := pre.slot.toNat)
  have := UInt64.toNat_lt pre.slot
  omega

theorem IzarUpgradeIndices.mainnet (checks : SignatureChecks)
    (forked : ForkedBeaconState Preset.mainnet) (count : Nat) :
    IzarUpgradeIndices Config.mainnet checks forked count := by
  intro _ _ _ _ _ _ upgrading _ due pre same
  subst upgrading
  exact (heze_not_due (by decide) (by decide) pre due).elim

theorem IzarUpgradeIndices.minimal (checks : SignatureChecks)
    (forked : ForkedBeaconState Preset.minimal) (count : Nat) :
    IzarUpgradeIndices Config.minimal checks forked count := by
  intro _ _ _ _ _ _ upgrading _ due pre same
  subst upgrading
  exact (heze_not_due (by decide) (by decide) pre due).elim

theorem IzarUpgradeInputs.mainnet (checks : SignatureChecks)
    (forked : ForkedBeaconState Preset.mainnet) (count : Nat) :
    IzarUpgradeInputs Config.mainnet checks forked count := by
  intro _ _ _ _ _ _ upgrading _ due pre same _
  subst upgrading
  exact (heze_not_due (by decide) (by decide) pre due).elim

theorem IzarUpgradeInputs.minimal (checks : SignatureChecks)
    (forked : ForkedBeaconState Preset.minimal) (count : Nat) :
    IzarUpgradeInputs Config.minimal checks forked count := by
  intro _ _ _ _ _ _ upgrading _ due pre same _
  subst upgrading
  exact (heze_not_due (by decide) (by decide) pre due).elim

/-- One slot succeeds, including a due Izar upgrade with enough registrations and finite draws.

From PQ, an epoch it ends meets its open inputs, or sets no flag (`Quiet`).

A quiet end reads `PqRunConditions` at the top of the chain instead of the open inputs.

There no orbit allowance is needed (`PqRunInputs.of_quiet`). -/
theorem ChainHolds.advanceSlotAcross_exists_ok_quiet
    -- The encoding of the state of each fork is lawful.
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    -- Three lengths of the preset are positive.
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    -- The start of the bounds, the block step, the counts of the chain, and a forked state.
    {start : RunStart} {step : BlockStep} {budget epochs lastEpoch startEpoch blocks : Nat}
    {forked : ForkedBeaconState preset}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    -- From Gloas, the state is sized, so that the slot can take its root.
    (sized : .glamsterdam ≤ forked.fork → Serialization.Ssz.SszType.Sized forked.state)
    -- The epoch of the next slot is at most the first epoch of the chain plus the epochs.
    (within : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- If the slot ends an epoch before PQ, the signers there hold at most the active balance.
    (signers : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → forked.fork < .pq →
        SignersWithinActive cached ∨ StakeCovers budget
          (preset.epochIssuanceBeforeAltair budget + step.epochOrbit) cached)
    -- From PQ, an epoch it ends is in one of two cases.
    --
    -- In the first, it meets its open inputs.
    --
    -- In the second, it sets no flag and the chain's top meets the arithmetic of a quiet end.
    (pqEpoch : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → ∀ pq : .pq ≤ forked.fork,
        PqEpochOpenAt config checks start step budget epochs cached pq ∨
          (Quiet cached ∧ PqRunConditions preset config (start.chainTop preset step epochs) budget
            epochs))
    -- An epoch end from Izar needs Izar's largest effective balance in whole increments.
    --
    -- The increment must be below `2^48`.
    (izarAligned : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      IzarAlignment preset forked.fork)
    -- At the end of an epoch, the draws of the epoch transition end.
    (draws : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → EpochDrawsEnd config checks cached)
    -- The draws of the upgrades due at the next slot end, except the direct Izar upgrade.
    (upgradeDraws : ∀ advanced, advanceSlot config checks forked.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨forked.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → upgrading.fork ≠ .hegota →
          upgrading.fork ≠ .izar → UpgradeDrawsEnd upgrading)
    -- The checkpoint or its history supplies the indices before the two open inputs.
    (indices : IzarUpgradeIndicesAt config checks forked)
    (izarInputs : IzarUpgradeInputsAt config checks forked)
    -- Before Altair, the epoch is within the limit before Altair.
    (limit : forked.fork < .altair →
      (getCurrentEpoch forked.state).toNat ≤ preset.epochLimitBeforeAltair) :
    -- The slot and the upgrades due succeed.
    ∃ next, advanceSlotAcross config checks forked = .ok next := by
  have started := holds.started
  have stateEpoch := getCurrentEpoch_toNat forked.state
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := conditions.run.slots
    omega
  have bounded := holds.bounded
  have run := holds.run conditions (by
    rw [stateEpoch]
    exact (Nat.div_le_div_right (Nat.le_succ _)).trans within)
  -- The next slot is before the end of the last epoch, so it fits in 64 bits.
  have slotFits : forked.state.slot.toNat + 1 < 2 ^ 64 := by
    have room := run.slotRoom
    have below := Nat.lt_div_mul_add (a := forked.state.slot.toNat + 1) positive
    have scaled : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat *
        preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat ≤
        (lastEpoch + preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  -- Before Gloas the preset bounds every count of the state.
  have stateSized : Serialization.Ssz.SszType.Sized forked.state :=
    if before : forked.fork < .glamsterdam then BeaconState.sized_of_lt before _
    else sized (Nat.le_of_not_lt before)
  -- Before PQ, the supply after the rewards keeps room, since the top of the chain counts them.
  have rewardsRoom : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → forked.fork < .pq → ∀ rewarded,
        EpochTrace (EpochStage.action config checks) [.justification, .inactivity, .rewards]
          cached rewarded →
        balanceSum rewarded + pendingDepositSum rewarded < 2 ^ 63 := by
    intro boundary cached cachedOk early rewarded trace
    have cachedHolds := holds.of_processSlot run.ring.seedRoom cachedOk
    have cachedEpoch : (getCurrentEpoch cached).toNat = (getCurrentEpoch forked.state).toNat := by
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, processSlot_slot cachedOk]
    have cachedBounded := bounded.of_processSlot cachedOk
    have nextIs : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat =
        (getCurrentEpoch forked.state).toNat + 1 := by
      rw [stateEpoch]
      exact Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero boundary)
    have blocksLe := cachedHolds.blocks_le conditions (by rw [cachedEpoch]; omega)
    have effectiveLe := cachedBounded.effective_le run (by omega)
    have tripled := run.tripled
    have raised := measure_le_of_head_of_signers_or_stake deltasRaise_supply readsSupply_supply
      ((RunBounded.size_le cachedBounded).trans run.load.1) early (increment_pos run.positive)
      (run.fit .phase0 (by decide)).perIncrement (by omega)
      (max_le ((le_max_left _ _).trans run.effectiveStart) effectiveLe)
      cachedHolds.shaped.participationMatches cachedHolds.resolved
      (signers boundary cached cachedOk early) trace
    have supplyLe := cachedBounded.supply
    have topRoom := conditions.run.supplyRoom
    have blocksMul := Nat.mul_le_mul_right step.supply blocksLe
    have epochsMul := Nat.mul_le_mul_right (step.rewards + step.epochOrbit)
      (show (getCurrentEpoch forked.state).toNat - startEpoch + 1 + 1 ≤ epochs + 1 + 1 by omega)
    have issuanceMul := Nat.mul_le_mul_right (preset.epochIssuanceBeforeAltair budget)
      (show (getCurrentEpoch forked.state).toNat - startEpoch + 1 ≤ epochs by omega)
    rw [Nat.add_one_mul] at epochsMul issuanceMul
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks]
      at supplyLe topRoom
    beta_reduce at raised
    omega
  obtain ⟨advanced, advancedOk⟩ := advanceSlot_exists_ok (config := config) (checks := checks)
    slotFits stateSized fun boundary cached cachedOk => by
      have cachedHolds := holds.of_processSlot run.ring.seedRoom cachedOk
      have cachedEpoch : (getCurrentEpoch cached).toNat = (getCurrentEpoch forked.state).toNat := by
        rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, processSlot_slot cachedOk]
      have cachedBounded := bounded.of_processSlot cachedOk
      have nextIs : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat =
          (getCurrentEpoch forked.state).toNat + 1 := by
        rw [stateEpoch]
        exact Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero boundary)
      have blocksLe := cachedHolds.blocks_le conditions (by rw [cachedEpoch]; omega)
      by_cases pq : .pq ≤ forked.fork
      · -- From PQ the chain proves all inputs of the epoch but the open ones.
        --
        -- At a quiet end the run's arithmetic at the top of the chain gives those too.
        have elapsedLt : (getCurrentEpoch forked.state).toNat - startEpoch < epochs := by omega
        obtain ⟨scale, count, bound, inputs⟩ : ∃ scale count bound, PqRunInputs config checks
            (start.afterChain step blocks ((getCurrentEpoch forked.state).toNat - startEpoch))
            budget epochs ((getCurrentEpoch forked.state).toNat - startEpoch) cached pq scale count
            bound := by
          rcases pqEpoch boundary cached cachedOk pq with ⟨scale, count, bound, opened⟩ |
            ⟨quiet, pqRun⟩
          · exact ⟨scale, count, bound,
              PqRunInputs.of_chain conditions cachedHolds blocksLe (by omega) opened⟩
          · -- The top of the chain has the start's scores and at least its supply and load.
            have supplyLe : (start.afterChain step blocks
                ((getCurrentEpoch forked.state).toNat - startEpoch)).supply ≤
                (start.chainTop preset step epochs).supply := by
              have blocksMul := Nat.mul_le_mul_right step.supply blocksLe
              have epochsMul := Nat.mul_le_mul_right (step.rewards + step.epochOrbit)
                (show (getCurrentEpoch forked.state).toNat - startEpoch + 1 ≤ epochs + 1 + 1 by
                  omega)
              simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain,
                RunStart.afterBlocks]
              omega
            exact PqRunInputs.of_quiet pq run pqRun rfl supplyLe
              (by simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain,
                RunStart.afterBlocks]; omega)
              cachedBounded elapsedLt cachedHolds.invariant cachedHolds.shaped cachedHolds.sets
              cachedHolds.orbitSizes cachedHolds.ring quiet
        exact processEpoch_exists_ok_of_run run cachedHolds.scheduled cachedBounded
          cachedHolds.invariant cachedHolds.shaped cachedHolds.wellFormed cachedHolds.resolved
          (by omega) (by omega) (by rwa [processSlot_slot cachedOk])
          (by rw [cachedEpoch]; exact run.first_le_ceilingAt fits holds.started)
          (rewardsRoom boundary cached cachedOk) (draws boundary cached cachedOk)
          (fun before => cachedEpoch ▸ limit before)
          scale count bound
          (fun _ => inputs)
      · exact processEpoch_exists_ok_of_run run cachedHolds.scheduled cachedBounded
          cachedHolds.invariant cachedHolds.shaped cachedHolds.wellFormed cachedHolds.resolved
          (by omega) (by omega) (by rwa [processSlot_slot cachedOk])
          (by rw [cachedEpoch]; exact run.first_le_ceilingAt fits holds.started)
          (rewardsRoom boundary cached cachedOk)
          (draws boundary cached cachedOk) (fun before => cachedEpoch ▸ limit before) 0 0 0
          (fun pq' => absurd pq' pq)
  obtain ⟨advancedHolds, -⟩ := ChainHolds.of_advanceSlot conditions fits holds within signers
    (fun boundary cached cachedOk pq => (pqEpoch boundary cached cachedOk pq).elim
      (fun opened => .inr opened.supplyOpen) (fun quiet => .inl quiet.1))
    izarAligned advancedOk
  have advancedEpoch : (getCurrentEpoch advanced).toNat ≤ startEpoch + epochs := by
    rw [getCurrentEpoch_toNat, advanceSlot_slot advancedOk]
    exact within
  have advancedSlot := advanceSlot_slot advancedOk
  -- The upgrades read the conditions of a run at the blocks of the state that the slot reaches.
  have advancedRun := advancedHolds.run conditions advancedEpoch
  have advancedBounded := advancedHolds.bounded
  -- Each due upgrade succeeds from a state that the upgrades pass through.
  obtain ⟨after, afterOk, -⟩ := processUpgrades_exists_ok (config := config) (checks := checks)
    (property := fun upgrading =>
      UpgradesPass config checks ⟨forked.fork, advanced⟩ upgrading ∧
        upgrading.state.slot = advanced.slot ∧
        RunBounded config
          (start.afterChain step blocks ((getCurrentEpoch advanced).toNat - startEpoch)) budget
          ((getCurrentEpoch advanced).toNat - startEpoch) upgrading.state ∧
        Shaped upgrading.state ∧ PendingResolved upgrading.state ∧
        PendingVoted Set.univ upgrading.state)
    ⟨.refl _, rfl, advancedBounded, advancedHolds.shaped, advancedHolds.resolved,
      advancedHolds.voted⟩
    (fun reached ⟨passes, slotEq, bounded, shaped, resolved, voted⟩ due => by
      have epochEq : getCurrentEpoch reached.state = getCurrentEpoch advanced := by
        unfold getCurrentEpoch
        rw [slotEq]
      have nonzero : reached.state.slot ≠ 0 := by
        intro zero
        have := congrArg UInt64.toNat (slotEq.symm.trans zero)
        simp only [UInt64.toNat_zero] at this
        omega
      obtain ⟨next, nextOk⟩ : ∃ next, upgradeNext config checks reached = .ok next := by
        obtain ⟨f, pre⟩ := reached
        apply upgradeNext_exists_ok (fun _ => advancedRun.configPositive.churn)
          (fun _ => advancedRun.positive.increment)
        by_cases heze : f = .hegota
        · subst f
          obtain ⟨inside, bounds⟩ := indices advanced advancedOk _ passes due pre rfl
          have context := IzarUpgradeContext.of_run advancedRun bounded (by omega)
            (by rw [epochEq]; omega) shaped
            (passes.invariant advancedHolds.invariant).finalized_le_currentEpoch inside bounds
          exact ⟨context.1, context.2, izarInputs advanced advancedOk _ passes due pre rfl context⟩
        have izar : f ≠ .izar := by
          intro same
          subst f
          simp [upgradeDue, Config.nextConsensusFork] at due
        exact UpgradeReady.of_run advancedRun bounded shaped resolved (by omega)
          (by rw [epochEq]; omega) (upgradeDraws advanced advancedOk _ passes due heze izar)
          due voted (fun _ => nonzero) heze
      -- Only the upgrade from Heze crosses Izar, and its bounds order the two maxima.
      have order (early : reached.fork < .izar) (izar : .izar ≤ next.val.fork) :
          preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR := by
        have heze := (upgradeNext_eq_pq_of_crossing nextOk early izar).1
        clear next nextOk izar
        obtain ⟨f, pre⟩ := reached
        dsimp only at heze
        subst heze
        exact (indices advanced advancedOk _ passes due pre rfl).2.electra
      have altair := (upgradeNext_altair nextOk).1
      refine ⟨next, nextOk, passes.snoc due nextOk,
        (upgradeFrame_upgradeNext nextOk).slot.trans slotEq,
        bounded.of_upgradeNext (passes.invariant advancedHolds.invariant) advancedRun.aligned
          (fun _ => advancedRun.effective_le_budget (by omega))
          (by rw [epochEq]; exact advancedRun.first_le_ceilingAt fits advancedHolds.started)
          nextOk,
        upgradeNext_shaped advancedRun.caps order nextOk shaped,
        PendingResolved.of_altair altair _, PendingVoted.of_altair altair _⟩)
  exact ⟨after, by simp only [advanceSlotAcross, advancedOk, bind, Except.bind]; exact afterOk⟩

/-- One slot succeeds, including a due Izar upgrade with enough registrations and finite draws. -/
theorem ChainHolds.advanceSlotAcross_exists_ok
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {step : BlockStep} {budget epochs lastEpoch startEpoch blocks : Nat}
    {forked : ForkedBeaconState preset}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    -- From Gloas, the state is sized, so that the slot can take its root.
    (sized : .glamsterdam ≤ forked.fork → Serialization.Ssz.SszType.Sized forked.state)
    -- The epoch of the next slot is at most the first epoch of the chain plus the epochs.
    (within : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- At the end of an epoch before PQ, the signers hold at most the active balance.
    --
    -- Blocks carry attestations, so this is a hypothesis at every epoch, not only early on.
    (signers : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → forked.fork < .pq →
        SignersWithinActive cached)
    -- From PQ, an epoch it ends meets its open inputs.
    (pqEpoch : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → ∀ pq : .pq ≤ forked.fork,
        PqEpochOpenAt config checks start step budget epochs cached pq)
    -- An epoch end from Izar needs Izar's largest effective balance in whole increments.
    --
    -- The increment must be below `2^48`.
    (izarAligned : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      IzarAlignment preset forked.fork)
    -- At the end of an epoch, the draws of the epoch transition end.
    (draws : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → EpochDrawsEnd config checks cached)
    -- The draws of the upgrades due at the next slot end, except the direct Izar upgrade.
    (upgradeDraws : ∀ advanced, advanceSlot config checks forked.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨forked.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → upgrading.fork ≠ .hegota →
          upgrading.fork ≠ .izar → UpgradeDrawsEnd upgrading)
    -- The checkpoint or its history supplies the indices before the two open inputs.
    (indices : IzarUpgradeIndicesAt config checks forked)
    (izarInputs : IzarUpgradeInputsAt config checks forked)
    -- Before Altair, the epoch is within the limit before Altair.
    (limit : forked.fork < .altair →
      (getCurrentEpoch forked.state).toNat ≤ preset.epochLimitBeforeAltair) :
    ∃ next, advanceSlotAcross config checks forked = .ok next :=
  ChainHolds.advanceSlotAcross_exists_ok_quiet conditions fits holds sized within
    (fun boundary cached cachedOk early => .inl (signers boundary cached cachedOk early))
    (fun boundary cached cachedOk pq => .inl (pqEpoch boundary cached cachedOk pq)) izarAligned
    draws upgradeDraws indices izarInputs limit

end EthLib.Consensus
