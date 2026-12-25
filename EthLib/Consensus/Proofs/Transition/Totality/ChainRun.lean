module

public import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.Slot
public import EthLib.Consensus.Proofs.Transition.Totality.AltairWitness
public import EthLib.Consensus.Proofs.Transition.Totality.ChainBlock
public import EthLib.Consensus.Proofs.Transition.Totality.PqQuietRun
public import EthLib.Consensus.Proofs.Transition.Totality.RunHypotheses
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.Totality.SignersBeforeAltair

/-!
# Proofs: every slot advance after a chain of bounded blocks succeeds

A chain starts from a state that keeps the facts of a chain.

Each of its blocks stays within the limits, and the transition accepts it.

Each block keeps the facts, with one more block in the count.

So the state at the end of the chain keeps them.

A run of slot steps and block steps keeps them too, and its next slot step succeeds.

From the state at the end of the chain, every slot advance within its epochs succeeds.

At the end of each epoch on the way, the signers must hold at most the active balance.

The draws must end, and a run before Altair must end within the epoch limit.

The legacy mainnet step covers the block limits for 6,500 epochs at a budget of `2^57` Gwei.
Its zero orbit allowance restricts the histories it covers. See the two mainnet theorems below.

The chain then spends at most the mainnet allowance.

Before Gloas, the types of a mainnet body keep it within three of those limits.

The chain may start at any epoch up to `2^40`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The chain -/

/-- The states that a chain of blocks reaches from a state, with its blocks and what they spend.

Each block stays within the limits, and the transition accepts it from the state before it.

At each pre-PQ epoch end crossed on the way to a block, the signers hold at most the active balance.

At each PQ epoch end on that advance, the cached state meets `PqEpochSupplyOpenAt` at `epochOrbit`.

From PQ each block's orbit charge is within `orbit` (`PqBlockCharge`).

From Izar no slashing names a validator with a derived key (`BlockSlashesUnderived`). -/
inductive ChainReaches (config : Config) (checks : SignatureChecks) (limits : BlockLimits)
    (budget orbit epochOrbit : Nat) (forked : ForkedBeaconState preset) :
    Nat → ChainSpend → ForkedBeaconState preset → Prop where
  /-- A chain with no block reaches the state it starts from, and spends nothing. -/
  | start : ChainReaches config checks limits budget orbit epochOrbit forked 0 0 forked
  /-- A chain extends by one block that the transition accepts, and adds what it spends. -/
  | block {count : Nat} {spent : ChainSpend} {reached : ForkedBeaconState preset} {fork : Fork}
      {engine : ExecutionEngine preset fork} {signed : SignedBeaconBlock preset fork}
      {validateResult : Bool} {after : BeaconState preset fork}
      (prior : ChainReaches config checks limits budget orbit epochOrbit forked count spent reached)
      (bounded : BlockBounded limits signed.message.body)
      (signers : SignersAtEnds config checks reached
        (signed.message.slot.toNat - reached.state.slot.toNat))
      (pqOpen : PqEpochSupplyOpen config checks budget epochOrbit reached
        (signed.message.slot.toNat - reached.state.slot.toNat))
      -- From PQ the orbit's charge before and after the block is within the orbit bound.
      (orbitCharge : PqBlockCharge config checks orbit reached signed after)
      -- From Izar the slashings name no validator with a derived key, for which nobody can sign.
      (underived : BlockSlashesUnderived config checks reached signed)
      (computed :
        stateTransitionAcross config checks engine reached signed validateResult = .ok after) :
      ChainReaches config checks limits budget orbit epochOrbit forked (count + 1)
        (spent + blockSpend signed.message.body)
        ⟨fork, after⟩

/-- A chain of blocks never moves the fork back. -/
theorem fork_le_of_chainReaches {limits : BlockLimits} {budget orbit epochOrbit count : Nat}
    {spent : ChainSpend} {forked reached : ForkedBeaconState preset}
    (reaches :
      ChainReaches config checks limits budget orbit epochOrbit forked count spent reached) :
    forked.fork ≤ reached.fork := by
  induction reaches with
  | start => exact Nat.le_refl _
  | block _ _ _ _ _ _ computed earlier =>
    exact Nat.le_trans earlier (fork_le_of_chainSteps (stateTransitionAcross_chainSteps computed))

/-- The first of two amounts spent is within what their sum is within. -/
private theorem ChainSpend.le_of_add_le {first second whole : ChainSpend}
    (spent : first + second ≤ whole) : first ≤ whole :=
  ⟨Nat.le_of_add_right_le spent.1, Nat.le_of_add_right_le spent.2⟩

/-- The second of two amounts within the allowance is within what the first leaves of it. -/
private theorem BlockStep.le_spend_allowance {step : BlockStep} {first second : ChainSpend}
    (spent : first + second ≤ step.allowance) : second ≤ (step.spend first).allowance := by
  obtain ⟨depositsLe, loadLe⟩ := spent
  simp only [ChainSpend.add_deposits, ChainSpend.add_load] at depositsLe loadLe
  simp only [BlockStep.spend, ChainSpend.le_def, ChainSpend.sub_deposits, ChainSpend.sub_load]
  omega

/-- A chain of blocks keeps the facts of a chain, with its blocks counted. -/
theorem ChainHolds.of_chainReaches
    -- The start of the bounds, the block step, the limits on a block, and the counts.
    {start : RunStart} {step : BlockStep} {limits : BlockLimits}
    {budget epochs lastEpoch startEpoch blocks count : Nat} {spent : ChainSpend}
    -- The forked states at the start and at the end of the chain of blocks.
    {forked reached : ForkedBeaconState preset}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The step covers the limits on a block body.
    (covers : ∀ fork, fork ≤ reached.fork → step.Covers preset limits start budget epochs fork)
    -- The least inclusion delay is positive.
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    -- The withdrawal delay is positive.
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The increment is at most the least balance to activate.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- Only a chain that reaches PQ needs the delays of the upgrade to PQ to fit.
    (delays : .izar ≤ reached.fork → config.UpgradeDelayFits)
    -- A chain that reaches Izar needs Izar's largest effective balance in whole increments.
    --
    -- The increment must be below `2^48`.
    (izarAligned : IzarAlignment preset reached.fork)
    -- A chain that crosses Izar needs Electra's largest effective balance to be at most Izar's.
    (order : forked.fork < .izar → .izar ≤ reached.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The state at the start keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    -- A chain of `count` blocks, which spend `spent`, takes `forked` to `reached`.
    (reaches : ChainReaches config checks limits budget orbit epochOrbit forked count spent reached)
    -- What the blocks spend is within the allowance.
    (spentLe : spent ≤ step.allowance)
    -- The last slot of the chain is within its epochs.
    (within : reached.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- The orbit bound of the chain's blocks is within that of the step.
    --
    -- So is the epoch orbit term of its epoch ends.
    (orbitLe : orbit ≤ step.orbit) (epochOrbitLe : epochOrbit ≤ step.epochOrbit) :
    -- The state reached keeps the facts, with what was spent moved from the allowance to the start.
    ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch
      (blocks + count) reached.state := by
  induction reaches with
  | start =>
    rw [RunStart.spend_zero, BlockStep.spend_zero]
    exact holds
  | @block count prior reached fork engine signed validateResult after earlier bounded
      signers pqOpen orbitCharge underived computed priorHolds =>
    obtain ⟨later, afterSlot⟩ := stateTransitionAcross_slot computed
    have blockWithin :
        signed.message.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs := by
      rw [← afterSlot]
      exact within
    have priorLe : prior ≤ step.allowance := ChainSpend.le_of_add_le spentLe
    -- The block spends at most what the blocks before it left of the allowance.
    have blockLe : blockSpend signed.message.body ≤ (step.spend prior).allowance :=
      BlockStep.le_spend_allowance spentLe
    have next := ChainHolds.of_stateTransitionAcross (conditions.spend priorLe) fits
      ((covers fork (Nat.le_refl _)).spend priorLe) inclusion withdrawable activationIncrement
      delays izarAligned
      (fun early => order (Nat.lt_of_le_of_lt (fork_le_of_chainReaches earlier) early))
      (priorHolds (fun f le => covers f (Nat.le_trans le
        (fork_le_of_chainSteps (stateTransitionAcross_chainSteps computed))))
        (fun pq => delays (Nat.le_trans pq
          (fork_le_of_chainSteps (stateTransitionAcross_chainSteps computed))))
        (fun izar => izarAligned (Nat.le_trans izar
          (fork_le_of_chainSteps (stateTransitionAcross_chainSteps computed))))
        (fun early izar => order early (Nat.le_trans izar
          (fork_le_of_chainSteps (stateTransitionAcross_chainSteps computed)))) priorLe
        ((Nat.div_le_div_right later.le).trans blockWithin))
      (fun pq => ⟨fun advanced ok => ((orbitCharge pq).1 advanced ok).trans orbitLe,
        ((orbitCharge pq).2).trans orbitLe⟩)
      underived bounded blockLe blockWithin signers (pqOpen.mono epochOrbitLe) computed
    rw [RunStart.spend_spend, BlockStep.spend_spend] at next
    rw [← Nat.add_assoc]
    exact next

/-! ## A run with blocks -/

/-- What a step of a run spends: the deposits and the load of a block, and nothing for a slot. -/
def Step.spent {before after : ForkedBeaconState preset} :
    Step config checks before after → ChainSpend
  | .slot _ => 0
  | .block _ signed _ _ => blockSpend signed.message.body

/-- What the blocks of a run spend, added up. -/
def Run.spent {first : ForkedBeaconState preset} :
    {last : ForkedBeaconState preset} → Run config checks first last → ChainSpend
  | _, .nil => 0
  | _, .snoc pre step => pre.spent + step.spent

/-- A run whose steps spend nothing spends nothing. -/
theorem Run.spent_eq_zero {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (zero : ∀ {before after : ForkedBeaconState preset} (step : Step config checks before after),
      run.Contains step → step.spent = 0) : run.spent = 0 := by
  induction run with
  | nil => rfl
  | snoc pre step ih =>
    simp only [Run.spent, ih fun other member => zero other (.earlier member _),
      zero step (.last pre step)]
    rfl

/-- A step within the limits: the body of a block is within them, and a slot always is. -/
def Step.BlockBounded (limits : BlockLimits) {before after : ForkedBeaconState preset} :
    Step config checks before after → Prop
  | .slot _ => True
  | .block _ signed _ _ => EthLib.Consensus.BlockBounded limits signed.message.body

/-- A run whose blocks all stay within the limits. -/
def Run.BlocksBounded (limits : BlockLimits) {first last : ForkedBeaconState preset}
    (run : Run config checks first last) : Prop :=
  ∀ {before after : ForkedBeaconState preset} (step : Step config checks before after),
    run.Contains step → step.BlockBounded limits

/-- At a slot step that ends an epoch before PQ, the signers hold at most the active balance.

The condition reads the state before the step, with the roots cached.

A block step meets it. -/
def Step.SignersAtEnd {before after : ForkedBeaconState preset} :
    Step config checks before after → Prop
  | .slot _ => (before.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
    ∀ cached, processSlot before.state = .ok cached → before.fork < .pq →
      SignersWithinActive cached
  | .block .. => True

/-- A run whose signers hold at most the active balance at each epoch end before PQ. -/
def Run.SignersAtEnds {first last : ForkedBeaconState preset}
    (run : Run config checks first last) : Prop :=
  ∀ {before after : ForkedBeaconState preset} (step : Step config checks before after),
    run.Contains step → step.SignersAtEnd

/-- The signers of a run hold at most the active balance at each epoch end. -/
theorem Run.signersAtEnds_of_noExitAtBoundary
    -- A run of slot steps and block steps from `first` to `last`.
    {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    -- Assume that, before Altair, the least inclusion delay is positive.
    (delay : first.fork < .altair → 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    -- Assume that the pending attestations of the first state are well formed.
    (wellFormed : PendingWellFormed first.state)
    -- At each epoch end, no unslashed validator active in the previous epoch exits at the current.
    (noExit : ∀ {before after : ForkedBeaconState preset}
      (ok : advanceSlotAcross config checks before = .ok after), run.Contains (.slot ok) →
      (before.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        NoExitAtBoundary before.state)
    -- The run ends before PQ, where a validator that is active attests.
    (beforePq : last.fork < .pq) :
    -- At each slot step that ends an epoch, the signers hold at most the active balance.
    run.SignersAtEnds := by
  intro before _ step member
  cases step with
  | slot ok =>
    intro ends cached cachedOk _
    -- The pending attestations stay well formed up to the step, and from Altair they always are.
    have formed : PendingWellFormed before.state := by
      by_cases altair : .altair ≤ first.fork
      · exact .of_altair (Nat.le_trans altair (run.fork_le_of_contains member)) before.state
      · obtain ⟨pre, -, -⟩ := run.contains_split (.slot ok) member
        exact pendingWellFormed_of_chainSteps (delay (Nat.lt_of_not_le altair)) pre.chainSteps
          wellFormed
    obtain ⟨-, post, -⟩ := run.contains_split (.slot ok) member
    have early : before.fork < .pq := Nat.lt_of_le_of_lt
      (fork_le_of_chainSteps (.head (Step.slot ok).chainStep post.chainSteps)) beforePq
    exact (noExit ok member ends).signersWithinActive_of_processSlot early formed cachedOk
  | block engine signed due ok => trivial

/-- A run that ends before Izar keeps the facts of a chain, with its blocks counted. -/
theorem ChainHolds.of_run
    -- The start of the bounds, the block step, the limits on a block, and the counts.
    {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs lastEpoch startEpoch blocks : Nat}
    -- The first and the last state of the run.
    {first last : ForkedBeaconState preset}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The step covers the limits on a block body.
    (covers : ∀ fork, fork ≤ last.fork → step.Covers preset limits start budget epochs fork)
    -- The least inclusion delay is positive.
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    -- The withdrawal delay is positive.
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The increment is at most the least balance to activate.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The first state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks first.state)
    -- If the first state is after its latest block header, one more block fits the count there.
    (room : first.state.latestBlockHeader.slot < first.state.slot →
      blocks + 1 ≤ first.state.slot.toNat + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat)
    -- A run of slot steps and block steps from `first` to `last`.
    (run : Run config checks first last)
    -- The run ends before Izar.
    (early : last.fork < .izar)
    -- Each block of the run stays within the limits.
    (bounded : run.BlocksBounded limits)
    -- What the blocks of the run spend is within the allowance.
    (spentLe : run.spent ≤ step.allowance)
    -- At each slot step that ends an epoch, the signers hold at most the active balance.
    (signers : run.SignersAtEnds)
    -- The last slot of the run is within the epochs of the chain.
    (within : last.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs) :
    -- The last state keeps the facts, with what was spent moved from the allowance to the start.
    ChainHolds config (start.spend run.spent) (step.spend run.spent) budget startEpoch
      (blocks + run.blockCount) last.state := by
  induction run with
  | nil =>
    simp only [Run.spent, Run.blockCount, RunStart.spend_zero, BlockStep.spend_zero,
      Nat.add_zero]
    exact holds
  | @snoc middle last pre next ih =>
    have priorLe : pre.spent ≤ step.allowance := ChainSpend.le_of_add_le spentLe
    cases next with
    | slot ok =>
      have moved := (advanceSlotAcross_cases ok).1
      -- The slot does not move the fork back, so the run so far is before Izar too.
      have forkLe := fork_le_of_chainSteps (.single (ChainStep.slot ok))
      have middleEarly : middle.fork < .izar := Nat.lt_of_le_of_lt forkLe early
      -- The slot keeps the facts, with the same count of blocks and nothing more spent.
      have priorHolds := ih (fun fork le => covers fork (Nat.le_trans le forkLe)) middleEarly
        (fun other member => bounded other (.earlier member _)) priorLe
        (fun other member => signers other (.earlier member _))
        ((Nat.div_le_div_right (by omega)).trans within)
      have same : pre.spent + (0 : ChainSpend) = pre.spent := rfl
      simp only [Run.spent, Run.blockCount, Step.spent, same]
      exact ChainHolds.of_advanceSlotAcross (conditions.spend priorLe) fits priorHolds
        (by rw [← moved]; exact within) (signers (.slot ok) (.last pre _))
        -- The run is before Izar, so the premises on Izar and PQ are empty.
        (fun _ _ _ pq => absurd (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)
          (Nat.not_le_of_lt middleEarly))
        (fun _ izar => absurd izar (Nat.not_le_of_lt middleEarly))
        (fun izar => absurd izar (Nat.not_le_of_lt early))
        (fun _ izar => absurd izar (Nat.not_le_of_lt early)) ok
    | @block fork before after engine signed due ok =>
      obtain ⟨applied, rfl⟩ := applySignedBlock_steps ok
      have blockOk := applied.processedOk
      obtain ⟨atSlot, fresh, -⟩ := processBlock_parentRoot blockOk
      have afterSlot : applied.result.slot = before.slot := (frame_processBlock blockOk).slot
      have priorHolds := ih covers early (fun other member => bounded other (.earlier member _))
        priorLe (fun other member => signers other (.earlier member _))
        (by rw [← afterSlot]; exact within)
      -- The block spends at most what the blocks before it left of the allowance.
      have blockLe : blockSpend signed.message.body ≤ (step.spend pre.spent).allowance :=
        BlockStep.le_spend_allowance spentLe
      -- The header check puts the block after the latest block header, at a slot with no block.
      --
      -- The blocks of the run so far left that slot free, so one more block fits the count.
      have counted : blocks + pre.blockCount + 1 ≤
          before.slot.toNat + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat := by
        have free : before.latestBlockHeader.slot < before.slot := atSlot ▸ fresh
        have slots := pre.blockCount_add_le
        simp only [free, ↓reduceIte] at slots
        have countedFirst := holds.counted
        have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
          have := conditions.run.slots
          omega
        have startSlot := startSlot_le_of_started positive holds.started
        split at slots
        · rename_i firstFree
          have := room firstFree
          omega
        · omega
      have next := ChainHolds.of_processBlock (conditions.spend priorLe) fits
        ((covers fork (Nat.le_refl _)).spend priorLe) inclusion withdrawable activationIncrement
        priorHolds
        -- Before PQ the block pays no uplift of the orbit.
        (fun pq => absurd (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)
          (Nat.not_le_of_lt early))
        (.of_lt_pq (Nat.lt_trans early (by decide)) _ _)
        (bounded (.block engine signed due ok) (.last pre _)) blockLe
        (by rw [← afterSlot]; exact within) counted blockOk
      rw [RunStart.spend_spend, BlockStep.spend_spend] at next
      simp only [Run.spent, Run.blockCount, Step.spent, ← Nat.add_assoc]
      exact next

/-- The slot step after a run with blocks succeeds, with the upgrades due.

The run ends before Izar, and the step can make the upgrade to Izar. -/
theorem advanceSlotAcross_exists_ok_of_run
    -- The encoding of the state of each fork is lawful.
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    -- Three lengths of the preset are positive.
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    -- The start of the bounds, the block step, the limits on a block, and the counts.
    {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs lastEpoch startEpoch blocks : Nat}
    -- The first and the last state of the run.
    {first last : ForkedBeaconState preset}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The step covers the limits on a block body.
    (covers : ∀ fork, fork ≤ last.fork → step.Covers preset limits start budget epochs fork)
    -- The least inclusion delay is positive.
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    -- The withdrawal delay is positive.
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The increment is at most the least balance to activate.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The first state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks first.state)
    -- If the first state is after its latest block header, one more block fits the count there.
    (room : first.state.latestBlockHeader.slot < first.state.slot →
      blocks + 1 ≤ first.state.slot.toNat + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat)
    -- A run of slot steps and block steps from `first` to `last`.
    (run : Run config checks first last)
    -- The run ends before Izar.
    (early : last.fork < .izar)
    -- Each block of the run stays within the limits.
    (bounded : run.BlocksBounded limits)
    -- What the blocks of the run spend is within the allowance.
    (spentLe : run.spent ≤ step.allowance)
    -- At each slot step that ends an epoch, the signers hold at most the active balance.
    (signers : run.SignersAtEnds)
    -- From Gloas, the last state is sized, so that the slot can take its root.
    (sized : .glamsterdam ≤ last.fork → Serialization.Ssz.SszType.Sized last.state)
    -- The epoch of the next slot is at most the first epoch of the chain plus the epochs.
    (within : (last.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- If the next slot ends an epoch, the signers hold at most the active balance.
    (signersLast : (last.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot last.state = .ok cached → SignersWithinActive cached)
    -- If the next slot ends an epoch, the draws of the epoch transition end.
    (draws : (last.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot last.state = .ok cached → EpochDrawsEnd config checks cached)
    -- The draws of the upgrades due at the next slot end, except the direct Izar upgrade.
    (upgradeDraws : ∀ advanced, advanceSlot config checks last.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨last.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → upgrading.fork ≠ .hegota →
          upgrading.fork ≠ .izar → UpgradeDrawsEnd upgrading)
    -- At a due upgrade from Heze, each stored index names an entry and the preset meets the bounds.
    (indices : IzarUpgradeIndicesAt config checks last)
    -- At a due upgrade from Heze, enough validators are registered and the draws end.
    (izarInputs : IzarUpgradeInputsAt config checks last)
    -- Before Altair, the epoch is within the limit before Altair.
    (limit : last.fork < .altair →
      (getCurrentEpoch last.state).toNat ≤ preset.epochLimitBeforeAltair) :
    -- The slot step from the last state succeeds, with the upgrades due.
    ∃ next, advanceSlotAcross config checks last = .ok next :=
  ChainHolds.advanceSlotAcross_exists_ok (conditions.spend spentLe) fits
    (ChainHolds.of_run conditions fits covers inclusion withdrawable activationIncrement holds
      room run early bounded spentLe signers
      ((Nat.div_le_div_right (Nat.le_succ _)).trans within))
    sized within (fun ends cached cachedOk _ => signersLast ends cached cachedOk)
    -- The run is before Izar, so the premises on Izar and PQ are empty.
    (fun _ _ _ pq => absurd (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq)
      (Nat.not_le_of_lt early))
    (fun _ izar => absurd izar (Nat.not_le_of_lt early))
    draws upgradeDraws indices izarInputs limit

/-- The slot step after a run with blocks before Izar succeeds under a condition on the exits. -/
theorem advanceSlotAcross_exists_ok_of_run_of_noExitAtBoundary
    -- The encoding of the state of each fork is lawful.
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    -- Three lengths of the preset are positive.
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    -- The start of the bounds, the block step, the limits on a block, and the counts.
    {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs lastEpoch startEpoch blocks : Nat}
    -- The first and the last state of the run.
    {first last : ForkedBeaconState preset}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The step covers the limits on a block body.
    (covers : ∀ fork, fork ≤ last.fork → step.Covers preset limits start budget epochs fork)
    -- The least inclusion delay is positive.
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    -- The withdrawal delay is positive.
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The increment is at most the least balance to activate.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The first state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks first.state)
    -- If the first state is after its latest block header, one more block fits the count there.
    (room : first.state.latestBlockHeader.slot < first.state.slot →
      blocks + 1 ≤ first.state.slot.toNat + 1 - startEpoch * preset.SLOTS_PER_EPOCH.toNat)
    -- A run of slot steps and block steps from `first` to `last`.
    (run : Run config checks first last)
    -- The run ends before Izar.
    (early : last.fork < .izar)
    -- Each block of the run stays within the limits.
    (bounded : run.BlocksBounded limits)
    -- What the blocks of the run spend is within the allowance.
    (spentLe : run.spent ≤ step.allowance)
    -- At each epoch end, no unslashed validator active in the previous epoch exits at the current.
    (noExit : ∀ {before after : ForkedBeaconState preset}
      (ok : advanceSlotAcross config checks before = .ok after), run.Contains (.slot ok) →
      (before.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        NoExitAtBoundary before.state)
    -- From Gloas, the last state is sized, so that the slot can take its root.
    (sized : .glamsterdam ≤ last.fork → Serialization.Ssz.SszType.Sized last.state)
    -- The epoch of the next slot is at most the first epoch of the chain plus the epochs.
    (within : (last.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- If the next slot ends an epoch, the same condition on the exits holds in the last state.
    (noExitLast : (last.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      NoExitAtBoundary last.state)
    -- If the next slot ends an epoch, the draws of the epoch transition end.
    (draws : (last.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot last.state = .ok cached → EpochDrawsEnd config checks cached)
    -- The draws of the upgrades due at the next slot end, except the direct Izar upgrade.
    (upgradeDraws : ∀ advanced, advanceSlot config checks last.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨last.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → upgrading.fork ≠ .hegota →
          upgrading.fork ≠ .izar → UpgradeDrawsEnd upgrading)
    -- At a due upgrade from Heze, each stored index names an entry and the preset meets the bounds.
    (indices : IzarUpgradeIndicesAt config checks last)
    -- At a due upgrade from Heze, enough validators are registered and the draws end.
    (izarInputs : IzarUpgradeInputsAt config checks last)
    -- Before Altair, the epoch is within the limit before Altair.
    (limit : last.fork < .altair →
      (getCurrentEpoch last.state).toNat ≤ preset.epochLimitBeforeAltair) :
    -- The slot step from the last state succeeds, with the upgrades due.
    ∃ next, advanceSlotAcross config checks last = .ok next :=
  -- The facts of a chain hold well formed pending attestations, and the run keeps them.
  advanceSlotAcross_exists_ok_of_run conditions fits covers inclusion withdrawable
    activationIncrement holds room run early bounded spentLe
    (run.signersAtEnds_of_noExitAtBoundary (fun _ => inclusion) holds.wellFormed noExit
      (Nat.lt_trans early (by decide)))
    sized within
    (fun ends _ cachedOk => (noExitLast ends).signersWithinActive_of_processSlot
      (Nat.lt_trans early (by decide))
      (pendingWellFormed_of_chainSteps inclusion run.chainSteps holds.wellFormed) cachedOk)
    draws upgradeDraws indices izarInputs limit

/-! ## The slots after the chain -/

/-- A run of slots from a state of a chain succeeds and keeps the facts of the chain. -/
private theorem advanceSlotsAcross_chain
    -- The encoding of the state of each fork is lawful.
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    -- Three lengths of the preset are positive.
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    -- The start of the bounds, the block step and the counts of the chain.
    {start : RunStart} {step : BlockStep} {budget epochs lastEpoch startEpoch blocks : Nat}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The delays of the upgrade to Izar fit.
    (delays : config.UpgradeDelayFits) :
    -- Take a count of slots and a forked state.
    ∀ (count : Nat) {forked : ForkedBeaconState preset},
      -- The state keeps the facts of the chain.
      ChainHolds config start step budget startEpoch blocks forked.state →
      -- The epoch of the last slot is at most the first epoch of the chain plus the epochs.
      (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs →
      -- At the end of each epoch on the way, the signers hold at most the active balance.
      --
      -- Or the active stake covers any signers.
      SignersOrStakeAtEnds config checks budget
        (preset.epochIssuanceBeforeAltair budget + step.epochOrbit) forked count →
      -- The draws on the way end.
      DrawsEnd config checks forked count →
      -- The states from Gloas on the way are sized.
      StatesSized config checks forked count →
      -- A run that starts before Altair ends within the epoch limit before Altair.
      EpochLimitBeforeAltair forked count → IzarUpgradeIndices config checks forked count →
      IzarUpgradeInputs config checks forked count →
      PqEpochsOpen config checks start step budget epochs forked count →
      -- Only the states that the run reaches before its end read the facts of Izar's cap.
      (∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
        IzarAlignment preset reached.fork) →
      -- The slots succeed with a forked state `after`.
      ∃ after, advanceSlotsAcross config checks count forked = .ok after ∧
        -- That state keeps the facts of the chain, with the same count of blocks.
        ChainHolds config start step budget startEpoch blocks after.state :=
  fun count _ holds within signers draws sized limit indices izarInputs pqEpochs izarAligned =>
  advanceSlotsAcross_of_step
    (Holds := fun f => ChainHolds config start step budget startEpoch blocks f.state)
    (Ahead := fun f =>
      ((f.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot f.state = .ok cached → f.fork < .pq →
          SignersWithinActive cached ∨ StakeCovers budget
            (preset.epochIssuanceBeforeAltair budget + step.epochOrbit) cached) ∧
      ((f.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot f.state = .ok cached → EpochDrawsEnd config checks cached) ∧
      (∀ advanced, advanceSlot config checks f.state = .ok advanced →
        ∀ upgrading, UpgradesPass config checks ⟨f.fork, advanced⟩ upgrading →
          upgradeDue config upgrading = true → upgrading.fork ≠ .hegota →
            upgrading.fork ≠ .izar →
            UpgradeDrawsEnd upgrading) ∧
      (.glamsterdam ≤ f.fork → Serialization.Ssz.SszType.Sized f.state) ∧
      IzarUpgradeIndicesAt config checks f ∧ IzarUpgradeInputsAt config checks f ∧
      ((f.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot f.state = .ok cached → ∀ pq : .pq ≤ f.fork,
          PqEpochOpenAt config checks start step budget epochs cached pq) ∧
      IzarAlignment preset f.fork)
    (fun {forked} holds stepWithin ahead stepLimit => by
      obtain ⟨stepSigners, stepDraws, stepUpgradeDraws, stepSized, stepIndices, stepInputs, stepPq,
        stepAligned⟩ := ahead
      obtain ⟨next, nextOk⟩ := ChainHolds.advanceSlotAcross_exists_ok_quiet conditions fits holds
        stepSized stepWithin stepSigners
        (fun boundary cached cachedOk pq => .inl (stepPq boundary cached cachedOk pq))
        (fun _ => stepAligned) stepDraws stepUpgradeDraws stepIndices stepInputs stepLimit
      exact ⟨next, nextOk, ChainHolds.of_advanceSlotAcross_quiet conditions fits holds stepWithin
        stepSigners (fun boundary cached cachedOk pq =>
          .inr (stepPq boundary cached cachedOk pq).supplyOpen)
        (fun _ => stepAligned) (fun _ => delays) (stepIndices.order nextOk) nextOk⟩)
    count holds within (fun steps below reached reachedOk =>
      ⟨signers steps below reached reachedOk, (draws steps below reached reachedOk).1,
        (draws steps below reached reachedOk).2, sized steps below reached reachedOk,
        indices steps below reached reachedOk, izarInputs steps below reached reachedOk,
        pqEpochs steps below reached reachedOk,
        izarAligned steps below reached reachedOk⟩) limit

/-- Every slot advance within the epochs of a chain succeeds, from a state of the chain.

At each epoch end before Izar, the signers are within the active balance, or the stake is enough.

`ChainHolds.processSlotsAcross_exists_ok` asks for the signers at any stake. -/
theorem ChainHolds.processSlotsAcross_exists_ok_stake
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {step : BlockStep} {budget epochs lastEpoch startEpoch blocks : Nat}
    {forked : ForkedBeaconState preset} {slot : Slot}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The withdrawability delays of the configuration fit the upgrade to PQ.
    (delays : config.UpgradeDelayFits)
    -- The state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    -- The target slot is after the slot of the state.
    (later : forked.state.slot < slot)
    -- The target slot is within the epochs of the chain.
    (within : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- At each epoch end before PQ, the signers are within the active balance, or stake covers them.
    (signers : SignersOrStakeAtEnds config checks budget
      (preset.epochIssuanceBeforeAltair budget + step.epochOrbit) forked
      (slot.toNat - forked.state.slot.toNat))
    -- The draws of the run end.
    (draws : DrawsEnd config checks forked (slot.toNat - forked.state.slot.toNat))
    -- Each state from Gloas that the run reaches before its end is sized.
    (sized : StatesSized config checks forked (slot.toNat - forked.state.slot.toNat))
    -- A run that starts before Altair ends within the epoch limit before Altair.
    (limit : EpochLimitBeforeAltair forked (slot.toNat - forked.state.slot.toNat))
    -- At a due upgrade from Heze, each stored index names an entry.
    --
    -- It also asks three things of the preset, which mainnet and minimal prove:
    --
    -- - Electra's cap is at most Izar's;
    -- - Izar's cap is below `2^63`;
    -- - an epoch has at most as many slots as an orbit has members.
    (indices : IzarUpgradeIndices config checks forked (slot.toNat - forked.state.slot.toNat))
    -- At each due upgrade from Heze, enough validators are registered and the draws end.
    (izarInputs : IzarUpgradeInputs config checks forked (slot.toNat - forked.state.slot.toNat))
    -- From PQ, each epoch end meets its open inputs and the open PQ run supply bound.
    (pqEpochs : PqEpochsOpen config checks start step budget epochs forked
      (slot.toNat - forked.state.slot.toNat))
    -- From Izar, Izar's largest effective balance must be a whole number of increments.
    --
    -- Only the states that the run reaches before its end read it, so a run before Izar does not.
    (izarAligned : ∀ steps < slot.toNat - forked.state.slot.toNat, ∀ state,
      advanceSlotsAcross config checks steps forked = .ok state → IzarAlignment preset state.fork) :
    -- The slots advance to the target slot.
    ∃ after, processSlotsAcross config checks forked slot = .ok after ∧
      -- The state after them keeps the facts of the chain.
      ChainHolds config start step budget startEpoch blocks after.state := by
  have ahead := UInt64.lt_iff_toNat_lt.mp later
  obtain ⟨after, afterOk, afterHolds⟩ := advanceSlotsAcross_chain conditions fits delays
    (slot.toNat - forked.state.slot.toNat) holds (by rwa [Nat.add_sub_cancel' ahead.le])
    signers draws sized limit indices izarInputs pqEpochs izarAligned
  exact ⟨after, processSlotsAcross_ok_iff.mpr ⟨later, afterOk⟩, afterHolds⟩

/-- Every slot advance within the epochs of a chain succeeds, from a state of the chain. -/
theorem ChainHolds.processSlotsAcross_exists_ok
    -- The encoding of the state of each fork is lawful.
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    -- Three lengths of the preset are positive.
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    -- The start of the bounds, the block step, the counts of the chain, a state and a slot.
    {start : RunStart} {step : BlockStep} {budget epochs lastEpoch startEpoch blocks : Nat}
    {forked : ForkedBeaconState preset} {slot : Slot}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The delays of the upgrade to Izar fit.
    (delays : config.UpgradeDelayFits)
    -- The state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    -- The slot is after the slot of the state.
    (later : forked.state.slot < slot)
    -- The epoch of the slot is at most the first epoch of the chain plus the epochs.
    (within : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- At the end of each epoch on the way, the signers hold at most the active balance.
    (signers : SignersAtEnds config checks forked (slot.toNat - forked.state.slot.toNat))
    -- The draws on the way end.
    (draws : DrawsEnd config checks forked (slot.toNat - forked.state.slot.toNat))
    -- The states from Gloas on the way are sized.
    (sized : StatesSized config checks forked (slot.toNat - forked.state.slot.toNat))
    -- An advance that starts before Altair ends within the epoch limit before Altair.
    (limit : EpochLimitBeforeAltair forked (slot.toNat - forked.state.slot.toNat))
    -- At a due upgrade from Heze, each stored index names an entry.
    --
    -- It also asks three things of the preset, which mainnet and minimal prove:
    --
    -- - Electra's cap is at most Izar's;
    -- - Izar's cap is below `2^63`;
    -- - an epoch has at most as many slots as an orbit has members.
    (indices : IzarUpgradeIndices config checks forked (slot.toNat - forked.state.slot.toNat))
    -- At each due upgrade from Heze, enough validators are registered and the draws end.
    (izarInputs : IzarUpgradeInputs config checks forked (slot.toNat - forked.state.slot.toNat))
    -- From PQ, each epoch end meets its open inputs and the open PQ run supply bound.
    (pqEpochs : PqEpochsOpen config checks start step budget epochs forked
      (slot.toNat - forked.state.slot.toNat))
    -- From Izar, Izar's largest effective balance must be a whole number of increments.
    --
    -- Only the states that the run reaches before its end read it, so a run before Izar does not.
    (izarAligned : ∀ steps < slot.toNat - forked.state.slot.toNat, ∀ state,
      advanceSlotsAcross config checks steps forked = .ok state → IzarAlignment preset state.fork) :
    -- The advance to the slot succeeds with a forked state `after`.
    ∃ after, processSlotsAcross config checks forked slot = .ok after ∧
      -- That state keeps the facts of the chain, with the same count of blocks.
      ChainHolds config start step budget startEpoch blocks after.state :=
  holds.processSlotsAcross_exists_ok_stake conditions fits delays later within signers.orStake
    draws sized limit indices izarInputs pqEpochs izarAligned

/-- After a chain of bounded blocks, every slot advance within its epochs succeeds. -/
theorem processSlotsAcross_exists_ok_of_chain
    -- The encoding of the state of each fork is lawful.
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    -- Three lengths of the preset are positive.
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    -- The start of the bounds, the block step, the limits on a block, and the counts.
    {start : RunStart} {step : BlockStep} {limits : BlockLimits}
    {budget epochs lastEpoch startEpoch blocks count : Nat} {spent : ChainSpend}
    -- The states at the start and at the end of the chain of blocks, and the slot to reach.
    {forked reached : ForkedBeaconState preset} {slot : Slot}
    -- The chain meets its conditions.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    -- The chain ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The step covers the limits on a block body.
    (covers : ∀ fork, fork ≤ reached.fork → step.Covers preset limits start budget epochs fork)
    -- The least inclusion delay is positive.
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    -- The withdrawal delay is positive.
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The increment is at most the least balance to activate.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The delays of the upgrade to Izar fit.
    (delays : config.UpgradeDelayFits)
    -- The state at the start keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    -- A chain of `count` bounded blocks, which spend `spent`, takes `forked` to `reached`.
    (reaches : ChainReaches config checks limits budget orbit epochOrbit forked count spent reached)
    -- The blocks of the chain spend at most the allowance.
    (spentLe : spent ≤ step.allowance)
    -- The slot is after the slot of the state reached.
    (later : reached.state.slot < slot)
    -- The epoch of the slot is at most the first epoch of the chain plus the epochs.
    (within : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- At the end of each epoch of the advance, the signers hold at most the active balance.
    (signers : SignersAtEnds config checks reached (slot.toNat - reached.state.slot.toNat))
    -- The draws of the advance end.
    (draws : DrawsEnd config checks reached (slot.toNat - reached.state.slot.toNat))
    -- The states of the advance are sized.
    (sized : StatesSized config checks reached (slot.toNat - reached.state.slot.toNat))
    -- An advance that starts before Altair ends within the epoch limit before Altair.
    (limit : EpochLimitBeforeAltair reached (slot.toNat - reached.state.slot.toNat))
    -- At a due upgrade from Heze, each stored index names an entry.
    --
    -- It also asks three things of the preset, which mainnet and minimal prove:
    --
    -- - Electra's cap is at most Izar's;
    -- - Izar's cap is below `2^63`;
    -- - an epoch has at most as many slots as an orbit has members.
    (indices : IzarUpgradeIndices config checks reached (slot.toNat - reached.state.slot.toNat))
    -- At each due upgrade from Heze, enough validators are registered and the draws end.
    (izarInputs : IzarUpgradeInputs config checks reached (slot.toNat - reached.state.slot.toNat))
    -- From PQ, each epoch end meets its open inputs and the open PQ run supply bound.
    --
    -- From PQ that holds at the start and the step after the chain's spend.
    (pqEpochs : PqEpochsOpen config checks (start.spend spent) (step.spend spent) budget epochs
      reached (slot.toNat - reached.state.slot.toNat))
    -- From Izar, Izar's largest effective balance must be a whole number of increments.
    --
    -- Only the states that the run reaches before its end read it, so a run before Izar does not.
    (izarAligned : ∀ steps < slot.toNat - reached.state.slot.toNat, ∀ state,
      advanceSlotsAcross config checks steps reached = .ok state → IzarAlignment preset state.fork)
    -- Only blocks that cross Izar need Electra's largest effective balance to be at most Izar's.
    (order : forked.fork < .izar → .izar ≤ reached.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The orbit bound of the chain's blocks is within that of the step.
    --
    -- So is the epoch orbit term of its epoch ends.
    (orbitLe : orbit ≤ step.orbit) (epochOrbitLe : epochOrbit ≤ step.epochOrbit) :
    -- The advance from the state reached succeeds with a forked state `after`.
    ∃ after, processSlotsAcross config checks reached slot = .ok after ∧
      -- It keeps the facts, with its blocks counted and the spent part moved into the start.
      ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch
        (blocks + count) after.state := by
  have reachedWithin :
      reached.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs :=
    (Nat.div_le_div_right (UInt64.lt_iff_toNat_lt.mp later).le).trans within
  exact ChainHolds.processSlotsAcross_exists_ok (conditions.spend spentLe) fits delays
    (ChainHolds.of_chainReaches conditions fits covers inclusion withdrawable activationIncrement
      (fun _ => delays)
      -- The advance starts at the state that the chain reaches.
      (izarAligned 0 (Nat.sub_pos_of_lt (UInt64.lt_iff_toNat_lt.mp later)) reached rfl)
      order holds reaches spentLe reachedWithin orbitLe epochOrbitLe) later within
      signers draws sized limit indices izarInputs pqEpochs izarAligned

/-! ## Mainnet -/

/-- Limits on a block body on mainnet.

Before Gloas, the body types bound the count of deposits, the load and the withdrawal requests.

The protocol does not cap the Gwei of the deposits, and it allows far more slashed validators.

The Phase 0 beacon chain specification sets 16 deposits, §Presets, Max operations per block.

The Electra beacon chain specification sets 16 withdrawal requests, §Presets, Execution. -/
def BlockLimits.mainnet : BlockLimits :=
  -- Its deposits and deposit requests bring in at most 10,000 ETH.
  { deposits := 10 ^ 13,
    -- It applies at most 16 deposits.
    joins := 16,
    -- It raises the validators plus the pending deposits by at most `2^14`.
    load := 2 ^ 14,
    -- Its slashings name at most `2^10` validators.
    slashings := 2 ^ 10,
    -- It carries at most 16 withdrawal requests.
    withdrawals := 16 }

/-- Before Gloas, every mainnet block body is within three of the mainnet limits.

It applies at most 16 deposits of the deposit contract, the most that a body holds.

It raises the load by at most `2^14`, and carries at most 16 withdrawal requests.

The Phase 0 beacon chain specification sets 16 deposits, §Presets, Max operations per block.

The Electra beacon chain specification sets 16 withdrawal requests, §Presets, Execution. -/
theorem blockLimits_mainnet_of_body {fork : Fork} (before : fork < .glamsterdam)
    (body : BeaconBlockBody Preset.mainnet fork) :
    blockDepositCount body ≤ BlockLimits.mainnet.joins ∧
      blockLoadBound body ≤ BlockLimits.mainnet.load ∧
      (blockWithdrawalRequests body).length ≤ BlockLimits.mainnet.withdrawals := by
  have gloas : ¬ .glamsterdam ≤ fork := Nat.not_le.mpr before
  have deposits : blockDepositCount body ≤ 16 := blockDepositCount_le body
  have requests : blockRequestCount body ≤ 2 ^ 13 + 2 := by
    unfold blockRequestCount
    split
    · rename_i electra
      have d := (body.executionRequests electra).deposits.size_le before
      have c := (body.executionRequests electra).consolidations.size_le before
      have dl : Preset.mainnet.MAX_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat = 2 ^ 13 := by decide
      have cl : Preset.mainnet.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat = 2 := by decide
      omega
    · simp
  refine ⟨deposits, ?_, ?_⟩
  · unfold blockLoadBound
    simp only [BlockLimits.mainnet]
    split <;> omega
  · unfold blockWithdrawalRequests
    simp only [BlockLimits.mainnet, gloas, dite_false]
    split
    · rename_i electra
      have w :=
        (body.executionRequests ⟨electra, Nat.lt_of_not_le gloas⟩).withdrawals.size_le before
      have wl : Preset.mainnet.MAX_WITHDRAWAL_REQUESTS_PER_PAYLOAD.toNat = 16 := by decide
      simpa using w.trans wl.le
    · simp

/-- Before Gloas, a mainnet block body is within the mainnet limits under two conditions.

Its deposits and deposit requests bring in at most `10^13` Gwei.

Its slashings name at most `2^10` validators. -/
theorem BlockBounded.mainnet {fork : Fork} (before : fork < .glamsterdam)
    {body : BeaconBlockBody Preset.mainnet fork}
    (deposits : blockDepositAmount body ≤ 10 ^ 13) (slashings : blockSlashingCount body ≤ 2 ^ 10) :
    BlockBounded BlockLimits.mainnet body :=
  have limits := blockLimits_mainnet_of_body before body
  ⟨deposits, limits.1, limits.2.1,
    by simpa [BlockLimits.slashingsAt, BlockLimits.mainnet] using slashings, limits.2.2⟩

/-- The step of a block on mainnet, which covers the mainnet limits at a budget of `2^57` Gwei.

The chain deposits at most a million ETH and raises the load by `2^23`.

Over the chain it may slash any number of validators, at most `2^10` a block.

The whistle and slashed bounds cover them.

One more block within the mainnet limits fits in the reserve. -/
def BlockStep.mainnet : BlockStep :=
  -- Beyond what it spends, a block raises the supply by at most 1 ETH, for the sync rewards.
  --
  -- Their bound at the budget is about 0.03 ETH.
  --
  -- The effective balances rise by at most 16 times 32 ETH.
  --
  -- The Phase 0 beacon chain specification sets 16 deposits, §Presets, Max operations per block.
  --
  -- It sets the largest effective balance, 32 ETH, §Presets, Gwei values.
  --
  -- The exit ceiling rises by at most `2^32` epochs.
  { supply := 10 ^ 9, effective := 16 * 32 * 10 ^ 9, ceiling := 2 ^ 32,
    -- In each epoch, the rewards for the attestations of active validators are at most 6 ETH.
    --
    -- A validator that leaves the active set costs about 0.5 ETH, once, at the 2048 ETH cap.
    --
    -- The registry load at the top of the chain is 21,004,288, so 42 million ETH covers them all.
    --
    -- The attestations of one block pay at most 70,315 ETH at the budget.
    rewards := 6 * 10 ^ 9, departures := 42 * 10 ^ 15, cap := 70315 * 10 ^ 9,
    -- No epoch of this chain pays the orbit, as no epoch end of it is at PQ.
    epochOrbit := 0,
    -- Its blocks pay no orbit: the chain's orbit bound is 0 (`ChainReaches … 0`).
    --
    -- So a PQ block of this chain has no orbit charge.
    --
    -- `BlockStep.pqMainnet` covers PQ chains.
    orbit := 0,
    -- The top of the potential over 6500 epochs is about 368 million ETH.
    --
    -- The whistleblower rewards of the chain are at most 778,000 ETH.
    --
    -- That covers the top plus the slashings of one block, over 511.
    --
    -- 512 times the rewards is at most the rise, which is at most the top plus the rewards.
    --
    -- The 512: Phase 0 beacon chain specification, §Presets, Rewards and penalties.
    --
    -- The slashed balances rise by at most 400 million ETH.
    whistle := 778 * 10 ^ 12, slashed := 4 * 10 ^ 17,
    allowance := { deposits := 10 ^ 15, load := 2 ^ 23 },
    reserve := { deposits := 10 ^ 13, load := 2 ^ 14 } }

/-- A chain with PQ blocks and zero orbit uses one larger cap and one departure allowance. -/
def BlockStep.mainnetAt (last : Fork) : BlockStep :=
  if .pq ≤ last then
    { mainnet with rewards := 6074254013, departures := 43530982925533184, cap := 76029 * 10 ^ 9 }
  else mainnet

/-- Before PQ, the 6500-epoch conclusion uses the original step. -/
@[simp] theorem BlockStep.mainnetAt_of_lt_pq {last : Fork} (before : last < .pq) :
    mainnetAt last = mainnet := ite_eq_right (Nat.not_le_of_lt before)

/-- On mainnet the step covers the limits, at a budget of `2^57` Gwei and over 6500 epochs. -/
theorem blockStep_covers_mainnet (startEpoch : Nat) {last fork : Fork} (le : fork ≤ last) :
    (BlockStep.mainnetAt last).Covers Preset.mainnet BlockLimits.mainnet
      (RunStart.mainnet startEpoch) (2 ^ 57) 6500 fork := by
  have largest : Preset.mainnet.largestEffectiveBalance = 2048 * 10 ^ 9 := by decide
  -- From Izar a slashing takes at most Izar's cap, and the upgrade raises the potential once.
  have slashable (fork : Fork) : Preset.mainnet.largestCapAt fork =
      if .izar ≤ fork then 8192 * 10 ^ 9 else 2048 * 10 ^ 9 := by
    cases fork <;> decide
  have band : izarPotentialRise Preset.mainnet (2 ^ 22 + 2 * 2 ^ 23) = 5242880000000000 := by
    decide
  have increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 10 ^ 9 := by decide
  have root : Nat.sqrt (10 ^ 9) = 31622 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have perIncrement : Preset.mainnet.largestPerIncrement = 2023907 := by
    unfold Preset.largestPerIncrement
    rw [increment, root]
    decide
  have sync : syncRewardBound Preset.mainnet (2 ^ 57) = 27115520 := by
    have root : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
    unfold syncRewardBound
    rw [root]
    decide
  have weight : flagWeightBound Preset.mainnet fork (2 ^ 57) =
      (if .pq ≤ fork then 32667682633545792 else 31500979682347728) := by
    unfold flagWeightBound
    rw [increment, perIncrement]
    cases fork <;> decide
  have cap : Preset.mainnet.MAX_EFFECTIVE_BALANCE.toNat = 32 * 10 ^ 9 := by decide
  have issuance : Preset.mainnet.epochIssuanceBeforeAltair (2 ^ 57) = 24296004096 := by
    have root : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
    unfold Preset.epochIssuanceBeforeAltair
    rw [root]
    decide
  have root57 : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have attestation : attestationWeightBound Preset.mainnet fork (2 ^ 57) =
      (if .pq ≤ fork then 2721265797544 else 2624077733346) := by
    unfold attestationWeightBound
    rw [root57, perIncrement]
    cases fork <;> decide
  have departure : Preset.mainnet.departureReward fork =
      (if .pq ≤ fork then 2072480768 else if .izar ≤ fork then 1998463598 else 499615900) := by
    unfold Preset.departureReward Preset.departureWeight
    rw [largest, slashable, increment, perIncrement]
    cases fork <;> decide
  have blocks : Preset.mainnet.chainBlocks 6500 = 208032 := by decide
  unfold BlockStep.mainnetAt
  split <;> rename_i late
  all_goals
    refine ⟨by decide, by decide, fun f => by cases f <;> decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [RunStart.potentialTop, BlockLimits.slashingsAt, BlockLimits.mainnet,
      BlockStep.mainnet, RunStart.chainTop, RunStart.spend, RunStart.afterChain,
      RunStart.afterBlocks, RunStart.mainnet, ChainSpend.add_load, blocks, issuance, slashable,
      band, cap, sync, attestation, departure, weight, increment]; first
      | omega
      | (split_ifs <;> first
          | decide
          | exact False.elim (late (Nat.le_trans ‹Fork.pq ≤ fork› le)))

/-- On mainnet the conditions of a chain hold for 6500 epochs, from any epoch up to `2^40`.

They read the mainnet start and step, and a budget of `2^57` Gwei. -/
theorem chainConditions_mainnet {startEpoch : Nat} (early : startEpoch ≤ 2 ^ 40) (last : Fork) :
    ChainConditions Preset.mainnet Config.mainnet (RunStart.mainnet startEpoch)
      (BlockStep.mainnetAt last) (2 ^ 57) 6500 (startEpoch + 6500) := by
  have run := runConditions_mainnet early
  have root : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have seed : Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat = 1 := by decide
  have longest : Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat = 4 := by decide
  have slots : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
  have roots : Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat = 8192 := by decide
  have mixes : Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat = 65536 := by decide
  have slashings : Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat = 8192 := by decide
  have increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 10 ^ 9 := by decide
  have delay : Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = 256 := by decide
  -- The top of the chain counts the most blocks, the rewards, the allowance and the reserve.
  --
  -- It also counts the departure bound, the cap of one block and the whistle bound in the supply.
  --
  -- It counts the slashed bound in the slashed balances.
  have top : RunStart.chainTop (RunStart.mainnet startEpoch) Preset.mainnet
      (BlockStep.mainnetAt last) 6500 =
      { RunStart.mainnet startEpoch with
        supply := 36 * 10 ^ 15 + 208032 * 10 ^ 9 + (6500 + 1 + 1) *
          (if .pq ≤ last then 6074254013 else 6 * 10 ^ 9) +
          (if .pq ≤ last then 43530982925533184 else 42 * 10 ^ 15) +
          (if .pq ≤ last then 76029 else 70315) * 10 ^ 9 +
          778 * 10 ^ 12 + (10 ^ 15 + 10 ^ 13)
        effective := 36 * 10 ^ 15 + 208032 * (16 * 32 * 10 ^ 9)
        load := 2 ^ 22 + 2 * (2 ^ 23 + 2 ^ 14)
        ceiling := startEpoch + 2 ^ 20 + 208032 * 2 ^ 32
        slashed := 36 * 10 ^ 15 + 4 * 10 ^ 17 } := by
    have blocks : Preset.mainnet.chainBlocks 6500 = 208032 := by decide
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks,
      RunStart.mainnet, BlockStep.mainnetAt, BlockStep.mainnet, ChainSpend.add_deposits,
      ChainSpend.add_load, blocks]
    split <;> rfl
  refine ⟨?_, ?_, consolidationFits_mainnet startEpoch⟩
  · rw [top]
    clear top
    refine { run with
      effectiveStart := ?_
      supplyRatio := ?_
      supplyRoom := ?_
      horizon := ?_
      firstStart := ?_
      exitRoom := ?_
      depositRoom := ?_
      slashed := ?_
      history := ?_
      load := ?_
      loadRoom := ?_
      slotRoom := ?_
      epochRoom := ?_
      pqDelayRoom := ?_
      headroomRoom := ?_ }
    · simp only [increment]
      decide
    · simp only [Preset.epochIssuanceBeforeAltair, root]
      split <;> decide
    · simp only [Preset.epochIssuanceBeforeAltair, Preset.epochIssuance, root]
      split <;> decide
    · intro f early
      have horizon := run.horizon f early
      simp only [RunStart.mainnet] at horizon ⊢
      omega
    · simp only [longest]
      omega
    · simp only [RunStart.ceilingAt, RunStart.exitStep, increment, delay]
      omega
    · have depositRoom := run.depositRoom
      simp only [RunStart.mainnet] at depositRoom ⊢
      omega
    · intro fork
      dsimp only
      cases fork <;> decide
    · have history := run.history
      simp only [RunStart.mainnet] at history ⊢
      omega
    · dsimp only
      decide
    · dsimp only
      exact ⟨by decide, by decide, by decide⟩
    · rw [seed, slots, roots]
      omega
    · rw [seed, mixes, slashings]
      omega
    · have delay : Config.mainnet.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = 16384 := by
        decide
      rw [delay]
      omega
    · have reserve : 2 ^ 63 / (Preset.mainnet.MIN_ACTIVATION_BALANCE.toNat + 1) ≤ 2 ^ 29 := by
        decide
      simp only [RunStart.ceilingAt, RunStart.exitStep, increment]
      omega
  · simp only [RunStart.mainnet, longest]
    omega

/-- The legacy mainnet theorem gives slot advancement through `startEpoch + 6500`.

It misses normal Izar histories once a block crosses a certain kind of epoch end.

Such an end has a populated previous orbit candidate set at mainnet scale and a large validator.

`ChainReaches` gives each such end zero extra orbit allowance.

`EpochsBeforePq` restricts only the final advance.

For chains already at Izar, `processSlotsAcross_exists_ok_of_chain_pqMainnet` gives 1,894 epochs.

It needs its scenario assumptions.

`Config.mainnet` has no Izar date.

So neither theorem covers a run from genesis through the upgrade. -/
theorem processSlotsAcross_exists_ok_of_chain_mainnet
    -- The first epoch, the blocks counted at the start state, the chain's blocks, their spending.
    {startEpoch blocks count : Nat}
    {spent : ChainSpend}
    -- The states at the start and at the end of the chain of blocks, and the slot to reach.
    {forked reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    -- The first epoch of the chain is at most `2^40`.
    (early : startEpoch ≤ 2 ^ 40)
    -- The state keeps the facts of a chain with the mainnet start, step and budget of `2^57` Gwei.
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch)
      (BlockStep.mainnetAt reached.fork) (2 ^ 57) startEpoch blocks forked.state)
    -- A chain of `count` blocks within the mainnet limits takes `forked` to `reached`.
    (reaches : ChainReaches Config.mainnet checks BlockLimits.mainnet (2 ^ 57) 0 0 forked count
      spent reached)
    -- The blocks of the chain spend at most the mainnet allowance.
    (spentLe : spent ≤ BlockStep.mainnet.allowance)
    -- The slot is after the slot of the state reached.
    (later : reached.state.slot < slot)
    -- The advance ends at most 6500 epochs past the first epoch of the chain.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 6500)
    -- At the end of each epoch of the advance, the signers hold at most the active balance.
    (signers : SignersAtEnds Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    -- The draws of the advance end.
    (draws : DrawsEnd Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    -- The states of the advance are sized.
    (sized : StatesSized Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    -- An advance that starts before Altair ends within the epoch limit before Altair.
    (limit : EpochLimitBeforeAltair reached (slot.toNat - reached.state.slot.toNat))
    -- Each epoch that the advance ends is before PQ.
    (beforePq : EpochsBeforePq Config.mainnet checks reached
      (slot.toNat - reached.state.slot.toNat)) :
    -- The advance from the state reached succeeds with a forked state `after`.
    ∃ after, processSlotsAcross Config.mainnet checks reached slot = .ok after ∧
      -- It keeps the facts, with its blocks counted and the spent part moved into the start.
      ChainHolds Config.mainnet
        ((RunStart.mainnet startEpoch).spend spent)
        ((BlockStep.mainnetAt reached.fork).spend spent) (2 ^ 57) startEpoch (blocks + count)
        after.state :=
  processSlotsAcross_exists_ok_of_chain (chainConditions_mainnet early reached.fork) (Nat.le_refl _)
    (fun _ le => blockStep_covers_mainnet startEpoch le) (by decide) (by decide) (by decide)
    Config.upgradeDelayFits_mainnet holds reaches
    (by unfold BlockStep.mainnetAt; split <;> exact spentLe) later
    within signers draws sized limit (IzarUpgradeIndices.mainnet checks reached _)
    (IzarUpgradeInputs.mainnet checks reached _)
    (fun steps below after afterOk boundary _ _ pq =>
      absurd pq (Nat.not_le_of_lt (beforePq steps below after afterOk boundary)))
    (fun _ _ _ _ => by intro _; decide) (fun _ _ => by decide)
    (Nat.zero_le _) (Nat.zero_le _)

/-! ## Mainnet chains at PQ -/

/-- Cached epoch ends keep the signer condition before PQ.

From PQ the scenario supplies two stake floors and the previous flag allowance.

No block state needs the absolute floor or the allowance. -/
def ScenarioEnds (checks : SignatureChecks) (f : ForkedBeaconState Preset.mainnet)
    (n : Nat) : Prop :=
  ∀ steps < n, ∀ reached, advanceSlotsAcross Config.mainnet checks steps f = .ok reached →
    (reached.state.slot.toNat + 1) % Preset.mainnet.SLOTS_PER_EPOCH.toNat = 0 →
    ∀ cached, processSlot reached.state = .ok cached →
      (reached.fork < .pq → SignersWithinActive cached) ∧
      (.pq ≤ reached.fork → TotalActiveFloor Config.mainnet cached ∧
        (∀ total, getBaseRewardTotal Config.mainnet cached = .ok total →
          13 * 10 ^ 9 ≤ total.toNat) ∧
        PreviousActiveWithin Config.mainnet cached (19456 * 10 ^ 9))

/-- At the cached boundary the chain supplies the budget and the scenario supplies the floor. -/
theorem ScenarioEnds.flagNumerator {f n} (ends : ScenarioEnds checks f n) {steps : Nat}
    (crossed : steps < n) {reached}
    (advance : advanceSlotsAcross Config.mainnet checks steps f = .ok reached)
    (boundary : (reached.state.slot.toNat + 1) % Preset.mainnet.SLOTS_PER_EPOCH.toNat = 0)
    {cached} (read : processSlot reached.state = .ok cached) (pq : .pq ≤ reached.fork)
    {start step epochs lastEpoch startEpoch blocks}
    (conditions : ChainConditions Preset.mainnet Config.mainnet start step (2 ^ 57)
      epochs lastEpoch)
    (holds : ChainHolds Config.mainnet start step (2 ^ 57) startEpoch blocks cached)
    (within : (getCurrentEpoch cached).toNat ≤ startEpoch + epochs) :
    PqFlagNumeratorFits Config.mainnet cached (capMaxAt Preset.mainnet reached.fork).toNat :=
  holds.bounded.flagNumerator_mainnet (holds.run conditions within) (by omega)
    (((ends steps crossed reached advance boundary cached read).2 pq).2.1)

/-- Before PQ a smaller whistle bound still covers the limits when it meets its own inequality.

The orbit bound may then be any number, since only a PQ block reads it. -/
private theorem BlockStep.Covers.with_whistle {step : BlockStep} {limits : BlockLimits}
    {start : RunStart} {budget epochs orbit whistle : Nat} {fork : Fork}
    -- The step covers the limits at the fork.
    (covers : step.Covers preset limits start budget epochs fork)
    -- The fork is before PQ.
    (beforePq : ¬.pq ≤ fork)
    -- The new whistle bound is at most that of the step.
    (le : whistle ≤ step.whistle)
    -- The top of the run plus the largest slashed balances is at most `511` times the new bound.
    (enough : start.potentialTop preset step budget epochs fork +
      limits.slashingsAt fork * preset.largestCapAt fork ≤ 511 * whistle) :
    -- The step with the new whistle bound and any orbit bound still covers the limits.
    ({ step with orbit := orbit, whistle := whistle } : BlockStep).Covers preset limits start
      budget epochs fork := by
  have rewards := covers.rewards
  have cap := covers.cap
  rw [ite_eq_right beforePq] at rewards cap
  exact { covers with
    whistle := enough
    slashed := (Nat.add_le_add_right (Nat.add_le_add_left le _) _).trans covers.slashed
    rewards := by rwa [ite_eq_right beforePq]
    cap := by rwa [ite_eq_right beforePq] }

/-- The conditions of a chain hold with a smaller whistle bound, whatever the orbit bound. -/
private theorem ChainConditions.with_whistle {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch orbit whistle : Nat}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (le : whistle ≤ step.whistle) :
    ChainConditions preset config start { step with orbit := orbit, whistle := whistle } budget
      epochs lastEpoch := by
  have run := conditions.run
  have lower : (start.chainTop preset { step with orbit := orbit, whistle := whistle }
      epochs).supply ≤ (start.chainTop preset step epochs).supply := by
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks]
    omega
  exact { conditions with
    run := { run with
      supplyRatio := (Nat.mul_le_mul_right _ (Nat.add_le_add_right lower _)).trans run.supplyRatio
      supplyRoom := Nat.lt_of_le_of_lt
        (Nat.add_le_add_right (Nat.add_le_add_right lower _) _) run.supplyRoom } }

/-- The step of a block on a mainnet chain with PQ blocks, at a budget of `2^57` Gwei.

Under `TotalActiveFloor`, the block orbit weight is at most 1393230062551040 Gwei.

The epoch orbit allowance at flag weight 56 is 10891518894144 Gwei.

The whistle and slashed bounds cover the top of the potential over 1894 epochs.

From Izar that top counts the hysteresis band of each validator, once, for the upgrade.

It is then 400655168383876544 Gwei. -/
def BlockStep.pqMainnet : BlockStep :=
  { supply := 10 ^ 9, effective := 16 * 32 * 10 ^ 9, ceiling := 2 ^ 32,
    rewards := 3116 * 10 ^ 9, epochOrbit := 10891518894144, departures := 43530983 * 10 ^ 9,
    cap := 76029 * 10 ^ 9,
    orbit := 1393230062551040,
    whistle := 801 * 10 ^ 12, slashed := 41 * 10 ^ 16,
    allowance := ⟨10 ^ 15, 2 ^ 23⟩,
    reserve := ⟨10 ^ 13, 2 ^ 14⟩ }

/-- The PQ step of a chain whose last block is at the given fork.

Before Izar it keeps the smaller whistle and orbit bounds, since nothing there reads Izar's cap. -/
def BlockStep.pqMainnetAt (last : Fork) : BlockStep :=
  { pqMainnet with
    orbit := if .izar ≤ last then pqMainnet.orbit else 348307515637760
    whistle := if .izar ≤ last then pqMainnet.whistle else 791 * 10 ^ 12 }

/-- A chain that reaches Izar uses the step of a PQ chain. -/
@[simp] theorem BlockStep.pqMainnetAt_of_izar {last : Fork} (reached : .izar ≤ last) :
    pqMainnetAt last = pqMainnet := by
  simp only [pqMainnetAt, reached, ↓reduceIte]

/-- On mainnet the PQ step covers the limits, at a budget of `2^57` Gwei and over 1894 epochs. -/
theorem blockStep_covers_pqMainnet (startEpoch : Nat) (fork : Fork) :
    BlockStep.pqMainnet.Covers Preset.mainnet BlockLimits.mainnet (RunStart.mainnet startEpoch)
      (2 ^ 57) 1894 fork := by
  have largest : Preset.mainnet.largestEffectiveBalance = 2048 * 10 ^ 9 := by decide
  -- From Izar a slashing takes at most Izar's cap, and the upgrade raises the potential once.
  have slashable (fork : Fork) : Preset.mainnet.largestCapAt fork =
      if .izar ≤ fork then 8192 * 10 ^ 9 else 2048 * 10 ^ 9 := by
    cases fork <;> decide
  have band : izarPotentialRise Preset.mainnet (2 ^ 22 + 2 * 2 ^ 23) = 5242880000000000 := by
    decide
  have increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 10 ^ 9 := by decide
  have root : Nat.sqrt (10 ^ 9) = 31622 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have perIncrement : Preset.mainnet.largestPerIncrement = 2023907 := by
    unfold Preset.largestPerIncrement
    rw [increment, root]
    decide
  have root57 : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have sync : syncRewardBound Preset.mainnet (2 ^ 57) = 27115520 := by
    unfold syncRewardBound
    rw [root57]
    decide
  have weight (fork : Fork) : flagWeightBound Preset.mainnet fork (2 ^ 57) =
      (if .pq ≤ fork then 32667682633545792 else 31500979682347728) := by
    unfold flagWeightBound
    rw [increment, perIncrement]
    cases fork <;> decide
  have cap : Preset.mainnet.MAX_EFFECTIVE_BALANCE.toNat = 32 * 10 ^ 9 := by decide
  have issuance : Preset.mainnet.epochIssuanceBeforeAltair (2 ^ 57) = 24296004096 := by
    unfold Preset.epochIssuanceBeforeAltair
    rw [root57]
    decide
  have attestation (fork : Fork) : attestationWeightBound Preset.mainnet fork (2 ^ 57) =
      (if .pq ≤ fork then 2721265797544 else 2624077733346) := by
    unfold attestationWeightBound
    rw [root57, perIncrement]
    cases fork <;> decide
  have departure (fork : Fork) : Preset.mainnet.departureReward fork =
      (if .pq ≤ fork then 2072480768 else if .izar ≤ fork then 1998463598 else 499615900) := by
    unfold Preset.departureReward Preset.departureWeight
    rw [largest, slashable, increment, perIncrement]
    cases fork <;> decide
  have blocks : Preset.mainnet.chainBlocks 1894 = 60640 := by decide
  refine ⟨by decide, by decide, fun fork => by cases fork <;> decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · simp only [RunStart.potentialTop, BlockLimits.slashingsAt, BlockLimits.mainnet,
      BlockStep.pqMainnet, RunStart.mainnet, blocks, issuance, slashable, band]
    split_ifs <;> decide
  · simp only [RunStart.potentialTop, BlockLimits.slashingsAt, BlockLimits.mainnet,
      BlockStep.pqMainnet, RunStart.mainnet, blocks, issuance, slashable, band]
    split_ifs <;> decide
  · simp only [BlockLimits.mainnet, BlockStep.pqMainnet, cap]
    omega
  · simp only [BlockStep.pqMainnet, sync]
    omega
  · simp only [BlockStep.pqMainnet, attestation]
    split_ifs <;> decide
  · simp only [BlockStep.pqMainnet, RunStart.chainTop, RunStart.spend, RunStart.afterChain,
      RunStart.afterBlocks, RunStart.mainnet, ChainSpend.add_load, departure]
    split_ifs <;> decide
  · simp only [BlockStep.pqMainnet, weight]
    split_ifs <;> decide
  · simp only [BlockLimits.mainnet, BlockStep.pqMainnet, RunStart.chainTop, RunStart.spend,
      RunStart.afterChain, RunStart.afterBlocks, RunStart.mainnet, ChainSpend.add_load,
      increment, slashable]
    split_ifs <;> omega

/-- On mainnet the PQ step of the last fork covers the limits at each fork up to it. -/
theorem blockStep_covers_pqMainnetAt (startEpoch : Nat) {last fork : Fork} (le : fork ≤ last) :
    (BlockStep.pqMainnetAt last).Covers Preset.mainnet BlockLimits.mainnet
      (RunStart.mainnet startEpoch) (2 ^ 57) 1894 fork := by
  have covers := blockStep_covers_pqMainnet startEpoch fork
  by_cases reached : .izar ≤ last
  · rwa [BlockStep.pqMainnetAt_of_izar reached]
  -- Before Izar a slashing takes at most Electra's cap, and no upgrade raises the potential.
  have early : ¬.izar ≤ fork := fun late => reached (Nat.le_trans late le)
  have slashable : Preset.mainnet.largestCapAt fork = 2048 * 10 ^ 9 := by
    revert early
    cases fork <;> decide
  have root : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have issuance : Preset.mainnet.epochIssuanceBeforeAltair (2 ^ 57) = 24296004096 := by
    unfold Preset.epochIssuanceBeforeAltair
    rw [root]
    decide
  have blocks : Preset.mainnet.chainBlocks 1894 = 60640 := by decide
  have smaller : (if .izar ≤ last then BlockStep.pqMainnet.whistle else 791 * 10 ^ 12) ≤
      BlockStep.pqMainnet.whistle := by
    split <;> decide
  refine covers.with_whistle (fun pq => early (Nat.le_trans (by decide) pq)) smaller ?_
  simp only [RunStart.potentialTop, BlockLimits.slashingsAt, BlockLimits.mainnet,
    BlockStep.pqMainnet, RunStart.mainnet, blocks, issuance, slashable, early, reached, ↓reduceIte]
  decide

/-- On mainnet the conditions of a PQ chain hold for 1894 epochs, from any epoch up to `2^40`. -/
theorem chainConditions_pqMainnet {startEpoch : Nat} (early : startEpoch ≤ 2 ^ 40) :
    ChainConditions Preset.mainnet Config.mainnet (RunStart.mainnet startEpoch)
      BlockStep.pqMainnet (2 ^ 57) 1894 (startEpoch + 1894) := by
  have run := runConditions_mainnet early
  have root : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have seed : Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat = 1 := by decide
  have longest : Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat = 4 := by decide
  have slots : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
  have roots : Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat = 8192 := by decide
  have mixes : Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat = 65536 := by decide
  have slashings : Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat = 8192 := by decide
  have increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 10 ^ 9 := by decide
  have delay : Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = 256 := by decide
  have top : RunStart.chainTop (RunStart.mainnet startEpoch) Preset.mainnet BlockStep.pqMainnet
      1894 =
      { RunStart.mainnet startEpoch with
        supply := 36 * 10 ^ 15 + 60640 * 10 ^ 9 +
          (1894 + 1 + 1) * (3116 * 10 ^ 9 + 10891518894144) +
          43530983 * 10 ^ 9 + 76029 * 10 ^ 9 +
          801 * 10 ^ 12 + (10 ^ 15 + 10 ^ 13)
        effective := 36 * 10 ^ 15 + 60640 * (16 * 32 * 10 ^ 9)
        load := 2 ^ 22 + 2 * (2 ^ 23 + 2 ^ 14)
        ceiling := startEpoch + 2 ^ 20 + 60640 * 2 ^ 32
        slashed := 36 * 10 ^ 15 + 41 * 10 ^ 16 } := by
    have blocks : Preset.mainnet.chainBlocks 1894 = 60640 := by decide
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks,
      RunStart.mainnet, BlockStep.pqMainnet, ChainSpend.add_deposits, ChainSpend.add_load, blocks]
  refine ⟨?_, ?_, consolidationFits_mainnet startEpoch⟩
  · rw [top]
    clear top
    refine { run with
      effectiveStart := ?_
      supplyRatio := ?_
      supplyRoom := ?_
      horizon := ?_
      firstStart := ?_
      exitRoom := ?_
      depositRoom := ?_
      slashed := ?_
      history := ?_
      load := ?_
      loadRoom := ?_
      slotRoom := ?_
      epochRoom := ?_
      pqDelayRoom := ?_
      headroomRoom := ?_ }
    · simp only [increment]
      decide
    · simp only [Preset.epochIssuanceBeforeAltair, root]
      decide
    · simp only [Preset.epochIssuanceBeforeAltair, Preset.epochIssuance, root]
      decide
    · intro f early
      have horizon := run.horizon f early
      simp only [RunStart.mainnet] at horizon ⊢
      omega
    · simp only [longest]
      omega
    · simp only [RunStart.ceilingAt, RunStart.exitStep, increment, delay]
      omega
    · have depositRoom := run.depositRoom
      simp only [RunStart.mainnet] at depositRoom ⊢
      omega
    · intro fork
      dsimp only
      cases fork <;> decide
    · have history := run.history
      simp only [RunStart.mainnet] at history ⊢
      omega
    · dsimp only
      decide
    · dsimp only
      exact ⟨by decide, by decide, by decide⟩
    · rw [seed, slots, roots]
      omega
    · rw [seed, mixes, slashings]
      omega
    · have delay : Config.mainnet.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = 16384 := by
        decide
      rw [delay]
      omega
    · have reserve : 2 ^ 63 / (Preset.mainnet.MIN_ACTIVATION_BALANCE.toNat + 1) ≤ 2 ^ 29 := by
        decide
      simp only [RunStart.ceilingAt, RunStart.exitStep, increment]
      omega
  · simp only [RunStart.mainnet, longest]
    omega

/-- On mainnet the conditions of a PQ chain hold with the step of any last fork. -/
theorem chainConditions_pqMainnetAt {startEpoch : Nat} (early : startEpoch ≤ 2 ^ 40)
    (last : Fork) :
    ChainConditions Preset.mainnet Config.mainnet (RunStart.mainnet startEpoch)
      (BlockStep.pqMainnetAt last) (2 ^ 57) 1894 (startEpoch + 1894) :=
  (chainConditions_pqMainnet early).with_whistle (by split <;> decide)

/-- PQ `get_base_reward_per_increment` reads all active stake, including stake outside the set.

At weight 56 the count estimate is at most 7168 times the bound of `count_mul_perIncrement_le`. -/
private theorem epochOrbitFits_of_floor {budget : Nat} {fork : Fork}
    {state : BeaconState Preset.mainnet fork}
    (pq : .pq ≤ fork) (floor : TotalActiveFloor config state)
    {prev : AttestingSet Preset.mainnet} {total per : Gwei}
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok prev)
    (rewardTotal : getBaseRewardTotal config state = .ok total)
    (perOk : getBaseRewardPerIncrement Preset.mainnet total = .ok per)
    (budgeted : total.toNat ≤ budget)
    (ejection : config.EJECTION_BALANCE = Config.mainnet.EJECTION_BALANCE) :
    orbitIssuance prev.orbitCandidateCount.toNat (8192 * per.toNat) ≤
      (budget.sqrt + 3) * 64000000000 / 16000000000 * 7168 := by
  have countFloor := floor pq _ (.inl rfl) _ _ read rewardTotal
  rw [ejection] at countFloor
  have product := count_mul_perIncrement_le (key := 64000000000) (by decide : 0 < 16000000000) countFloor
  have perValue := toNat_getBaseRewardPerIncrement perOk
  change per.toNat = 64000000000 / total.toNat.sqrt at perValue
  rw [← perValue] at product
  have paired := product.trans (Nat.div_le_div_right (Nat.mul_le_mul_right 64000000000
    (Nat.add_le_add_right (Nat.sqrt_le_sqrt budgeted) 3)))
  -- The cap in increments is divisible by 64, so the count side loses no precision here.
  have scaled : 8192 * per.toNat * 56 / 64 = per.toNat * 7168 := by omega
  rw [orbitIssuance, scaled, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ paired

/-- At a budget of `2^57` Gwei, the count estimate at weight 56 is at most 10,884,609,863,680 Gwei.
-/
theorem epochOrbitFits_of_floor_pqMainnet {fork : Fork} {state : BeaconState Preset.mainnet fork}
    (pq : .pq ≤ fork) (floor : TotalActiveFloor Config.mainnet state)
    {prev : AttestingSet Preset.mainnet} {total per : Gwei}
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok prev)
    (rewardTotal : getBaseRewardTotal Config.mainnet state = .ok total)
    (perOk : getBaseRewardPerIncrement Preset.mainnet total = .ok per)
    (budgeted : total.toNat ≤ 2 ^ 57) :
    orbitIssuance prev.orbitCandidateCount.toNat (8192 * per.toNat) ≤ 10884609863680 := by
  have root : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have bounded := epochOrbitFits_of_floor pq floor read rewardTotal perOk budgeted rfl
  rw [root] at bounded
  exact bounded.trans (by decide)

/-- The orbit charge of a block is within `orbitFloorBound` under `TotalActiveFloor`.

The floor is assumed at the states before and after the block, a scenario assumption.

Each effective balance there is at most `c`, and each base-reward total at most the budget. -/
theorem PqBlockCharge.of_floor {fork : Fork} {forked : ForkedBeaconState preset}
    {signed : SignedBeaconBlock preset fork} {after : BeaconState preset fork} {c budget : Nat}
    (ejection : 0 < config.EJECTION_BALANCE.toNat)
    (before : .pq ≤ fork → ∀ advanced, advanceSlotsAcross config checks
        (signed.message.slot.toNat - forked.state.slot.toNat) forked = .ok ⟨fork, advanced⟩ →
      (∀ i, effectiveAt ⟨fork, advanced⟩ i ≤ c) ∧ TotalActiveFloor config advanced ∧
        ∀ total, getBaseRewardTotal config advanced = .ok total → total.toNat ≤ budget)
    (afterFloor : .pq ≤ fork →
      (∀ i, effectiveAt ⟨fork, after⟩ i ≤ c) ∧ TotalActiveFloor config after ∧
        ∀ total, getBaseRewardTotal config after = .ok total → total.toNat ≤ budget) :
    PqBlockCharge config checks (orbitFloorBound preset config c budget) forked signed after :=
  fun pq =>
    ⟨fun advanced ok =>
      have facts := before pq advanced ok
      orbitFlagBound_le_floor ejection facts.1 facts.2.1 facts.2.2,
    orbitFlagBound_le_floor ejection (afterFloor pq).1 (afterFloor pq).2.1 (afterFloor pq).2.2⟩

/-- The mainnet chain starts with zero scores, and block spending leaves that bound unchanged. -/
theorem rewardsFitRoot_pqChainMainnet (fork : Fork) (startEpoch : Nat) (spent : ChainSpend) :
    RewardsFitRoot Preset.mainnet Config.mainnet (capMaxAt Preset.mainnet fork).toNat (2 ^ 57)
      (((RunStart.mainnet startEpoch).spend spent).scores) 0 :=
  { rewardsFitRoot_mainnet fork (slack := 0) (by decide) with
    scorePenalty := by simp [RunStart.spend, RunStart.mainnet] }

/-- The 1894-epoch mainnet chain fits the zero-score horizon of at least 562949 epochs.

Its ordinary reward ceiling at the largest cap is 2160177887746110464 Gwei. -/
theorem horizon_half_pqChainMainnet (fork : Fork) (startEpoch : Nat) (spent : ChainSpend) :
    1894 ≤ Preset.mainnet.horizon Config.mainnet
      (((RunStart.mainnet startEpoch).spend spent).scores)
      (capMaxAt Preset.mainnet fork).toNat ∧
    Preset.mainnet.rewardsCeiling (2 ^ 57) (capMaxAt Preset.mainnet fork).toNat < 2 ^ 63 := by
  refine ⟨Nat.le_trans (by decide : 1894 ≤ Preset.mainnet.horizon Config.mainnet 0
      Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat) (Preset.mainnet.horizon_anti Config.mainnet _
    (by unfold capMaxAt; split_ifs <;> decide) (capMaxAt_le_izar CapOrder.mainnet (by decide))), ?_⟩
  have root : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  refine Nat.lt_of_le_of_lt (Preset.mainnet.rewardsCeiling_mono _
    (capMaxAt_le_izar CapOrder.mainnet (by decide))) ?_
  simp only [Preset.rewardsCeiling, Preset.baseRewardCeiling, root]
  decide

/-- At a budget of `2^57` Gwei, up to 144115188 units of orbit scale fit the ordinary ceiling.

The weighted base reward at the largest cap is at most 431075999744 Gwei. -/
theorem scaledRewardsFit_pqChainMainnet (fork : Fork) {scale : Nat}
    (room : scale ≤ Preset.mainnet.budgetIncrements (2 ^ 57)) :
    Preset.mainnet.baseRewardCeiling (capMaxAt Preset.mainnet fork).toNat * 26 < 2 ^ 38 * 64 ∧
    Preset.mainnet.rewardsCeilingPq (2 ^ 57) scale (capMaxAt Preset.mainnet fork).toNat < 2 ^ 64 := by
  have root : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  refine ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Preset.mainnet.baseRewardCeiling_mono
    (capMaxAt_le_izar CapOrder.mainnet (by decide))))
    (by simp only [Preset.baseRewardCeiling, root]; decide), ?_⟩
  rw [Preset.rewardsCeilingPq_of_le _ room]
  apply Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.div_le_div_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 56 (Preset.mainnet.baseRewardCeiling_mono
      (capMaxAt_le_izar CapOrder.mainnet (by decide)))))) _)
  simp only [Preset.baseRewardCeiling, root]
  decide

/-- Chain-top supply and the full epoch allowance fit at the 1894-epoch horizon. -/
theorem orbitRoom_pqChainMainnet (startEpoch : Nat) (last : Fork) {spent : ChainSpend}
    (spentLe : spent ≤ BlockStep.pqMainnet.allowance) :
    (((RunStart.mainnet startEpoch).spend spent).chainTop Preset.mainnet
      ((BlockStep.pqMainnetAt last).spend spent) 1894).supply +
      1894 * Preset.mainnet.epochIssuanceBeforeAltair (2 ^ 57) +
      Preset.mainnet.epochIssuanceBeforeAltair (2 ^ 57) +
      ((BlockStep.pqMainnetAt last).spend spent).epochOrbit < 2 ^ 63 := by
  rw [RunStart.chainTop_spend _ _ (BlockStep.pqMainnetAt last) _ spentLe]
  -- The step from Izar has the larger whistle bound, so its top covers both.
  have top : ((RunStart.mainnet startEpoch).chainTop Preset.mainnet (BlockStep.pqMainnetAt last)
      1894).supply ≤ 108036907823297024 := by
    have blocks : Preset.mainnet.chainBlocks 1894 = 60640 := by decide
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks,
      RunStart.mainnet, BlockStep.pqMainnetAt, BlockStep.pqMainnet, ChainSpend.add_deposits, blocks]
    split <;> decide
  have root : (2 ^ 57 : Nat).sqrt = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have issuance : Preset.mainnet.epochIssuanceBeforeAltair (2 ^ 57) = 24296004096 := by
    rw [Preset.epochIssuanceBeforeAltair, root]
    decide
  have extra : ((BlockStep.pqMainnetAt last).spend spent).epochOrbit = 10891518894144 := rfl
  rw [issuance, extra]
  omega

/-- The active stake, 3 million ETH, that covers the rewards of an epoch before PQ, whoever signed.

The rewards grow with the square of the signers' stake over the active stake.

Signers that leave the active set still earn.

So as the active stake falls to zero, those rewards grow past what the budget sets aside.

At this floor even signers with the whole budget of a chain earn less than an epoch may add.

The figure fits the budget of 171 million ETH and its 11,862 ETH in each epoch for the orbit.

It is not a constant of the protocol. -/
def signerStakeFloor : Nat := 3 * 10 ^ 15

/-- What the end of each PQ epoch and each PQ block of a scenario reads from its numbers.

It reads the start, the step, the budget and the horizon of a mainnet chain, and no state.

`least` is the least stake that `get_base_reward_total` may read at the end of a PQ epoch.

`scale` bounds the orbit candidates for each seat, and `last` is the fork of the last block. -/
structure ScenarioNumbers (start : RunStart) (step : BlockStep) (limits : BlockLimits)
    (budget epochs startEpoch least scale : Nat) (last : Fork) : Prop where
  /-- The conditions of a chain hold over its epochs. -/
  conditions : ChainConditions Preset.mainnet Config.mainnet start step budget epochs
    (startEpoch + epochs)
  /-- The step covers the limits at each fork up to the last one. -/
  covers : ∀ fork ≤ last, step.Covers Preset.mainnet limits start budget epochs fork
  /-- The least stake is at least one increment. -/
  increment : 10 ^ 9 ≤ least
  /-- The budget with the issuance of one epoch, the orbit's included, fits 63 bits. -/
  room : budget + Preset.mainnet.epochIssuanceBeforeAltair budget + step.epochOrbit < 2 ^ 63
  /-- The registry load of the chain is below the bound of the orbit scaling. -/
  load : start.load + 2 * step.allowance.load < 2 ^ 26
  /-- The scale covers a registry of that load. -/
  seats : start.load + 2 * step.allowance.load ≤ scale * Config.mainnet.ORBIT_SIZE.toNat
  /-- The rewards fit at Izar's cap, at the root of the base reward total. -/
  fit : RewardsFitRoot Preset.mainnet Config.mainnet
    Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat budget start.scores 0
  /-- The epochs are within the horizon of the scores at Izar's cap. -/
  horizon : epochs ≤ Preset.mainnet.horizon Config.mainnet start.scores
    Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat
  /-- The rewards ceiling at Izar's cap fits 63 bits. -/
  half : Preset.mainnet.rewardsCeiling budget
    Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat < 2 ^ 63
  /-- The scaled rewards fit at Izar's cap. -/
  scaled : Preset.mainnet.rewardsCeilingPq budget scale
    Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat < 2 ^ 64
  /-- The numerator of each flag fits at 8192 increments, a weight of 26 and the least stake. -/
  numerator : 8192 * (64000000000 / least.sqrt) * 26 * (budget / 10 ^ 9) < 2 ^ 64
  /-- The issuance and the epoch orbit term cover the orbit and the excess of the signers.

  The orbit has at most one candidate for each 16 ETH of active stake.

  The previous signers hold at most 19456 ETH more than the base reward total. -/
  epochOrbit : (budget.sqrt + 3) * 64000000000 / 16000000000 * 7168 +
      (64 * (budget.sqrt + 2) + 19456 * (64000000000 / least.sqrt)) * 56 / 64 ≤
    Preset.mainnet.epochIssuanceBeforeAltair budget + step.epochOrbit
  /-- From PQ, the orbit charge of the step is the bound that the candidate floor gives. -/
  orbit : .pq ≤ last → orbitFloorBound Preset.mainnet Config.mainnet
    Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat budget = step.orbit
  /-- At the stake floor, the rewards of signers with the whole budget fit the same sum.

  The base reward per increment is then at most 1168 Gwei. -/
  stake : 54 * 1168 * (budget / 10 ^ 9) ^ 2 ≤
    (Preset.mainnet.epochIssuanceBeforeAltair budget + step.epochOrbit) *
      (signerStakeFloor / 10 ^ 9 * 64)

/-- The numbers of the 1894-epoch chain meet `ScenarioNumbers` at a least stake of 13 ETH.

At the top registry load of 21,004,288, the 1024-seat orbit needs scale at most 20,512. -/
private theorem scenarioNumbers_pqMainnetAt {startEpoch : Nat} (early : startEpoch ≤ 2 ^ 40)
    (last : Fork) :
    ScenarioNumbers (RunStart.mainnet startEpoch) (BlockStep.pqMainnetAt last)
      BlockLimits.mainnet (2 ^ 57) 1894 startEpoch (13 * 10 ^ 9) 20512 last := by
  have root : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have least : Nat.sqrt (13 * 10 ^ 9) = 114017 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have issuance : Preset.mainnet.epochIssuanceBeforeAltair (2 ^ 57) = 24296004096 := by
    unfold Preset.epochIssuanceBeforeAltair
    rw [root]
    decide
  have extra : (BlockStep.pqMainnetAt last).epochOrbit = 10891518894144 := rfl
  have cap : capMaxAt Preset.mainnet .pq = Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR :=
    capMaxAt_of_pq (Nat.le_refl _)
  have fit := rewardsFitRoot_pqChainMainnet .pq startEpoch 0
  have horizon := horizon_half_pqChainMainnet .pq startEpoch 0
  have scaled := (scaledRewardsFit_pqChainMainnet .pq (by decide : 20512 ≤ _)).2
  rw [cap] at fit horizon scaled
  refine ⟨chainConditions_pqMainnetAt early last,
    fun _ le => blockStep_covers_pqMainnetAt startEpoch le, by decide, ?_, ?_, ?_, fit,
    horizon.1, horizon.2, scaled, ?_, ?_, fun pq => ?_, ?_⟩
  · rw [issuance, extra]
    decide
  · change 4194304 + 2 * 8388608 < 2 ^ 26
    decide
  · change 4194304 + 2 * 8388608 ≤ 20512 * 1024
    decide
  · rw [least]
    decide
  · rw [issuance, extra, root, least]
    decide
  -- Only a chain with a PQ block has an orbit charge, and its step is that from Izar.
  · rw [BlockStep.pqMainnetAt_of_izar (Nat.le_trans (by decide) pq)]
    unfold orbitFloorBound
    rw [root]
    decide
  · rw [issuance, extra]
    decide

section Numbers

variable {start : RunStart} {step : BlockStep} {limits : BlockLimits}
  {budget epochs startEpoch least scale blocks : Nat} {last fork : Fork} {spent : ChainSpend}

/-- `config` is `Config.mainnet` with its fork epochs moved, as `RescheduledFrom` says.

The numbers read no fork epoch, so they hold for `config` as for `Config.mainnet`. -/
private def MainnetMember (config : Config) : Prop :=
  ∃ altair bellatrix capella deneb electra fulu gloas heze pq,
    config = Config.mainnet.withForkEpochs altair bellatrix capella deneb electra fulu gloas heze pq

private theorem MainnetMember.mainnet : MainnetMember Config.mainnet :=
  ⟨_, _, _, _, _, _, _, _, _, rfl⟩

private theorem MainnetMember.delays (member : MainnetMember config) : config.UpgradeDelayFits := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := member
  exact ⟨Config.upgradeDelayFits_mainnet.1, Config.upgradeDelayFits_mainnet.2⟩

private theorem MainnetMember.withdrawable (member : MainnetMember config) :
    0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := member
  have mainnet : 0 < Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by decide
  exact mainnet

private theorem MainnetMember.ejectionEq (member : MainnetMember config) :
    config.EJECTION_BALANCE = Config.mainnet.EJECTION_BALANCE := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := member
  rfl

private theorem MainnetMember.ejection (member : MainnetMember config) :
    0 < config.EJECTION_BALANCE.toNat := by
  rw [member.ejectionEq]
  decide

private theorem MainnetMember.moved (member : MainnetMember config) :
    3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
      config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat +
      2 ^ 63 * Preset.mainnet.HYSTERESIS_QUOTIENT.toNat /
        (Preset.mainnet.HYSTERESIS_QUOTIENT.toNat -
          Preset.mainnet.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) +
      Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := member
  have mainnet : 3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
      Config.mainnet.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat +
      2 ^ 63 * Preset.mainnet.HYSTERESIS_QUOTIENT.toNat /
        (Preset.mainnet.HYSTERESIS_QUOTIENT.toNat -
          Preset.mainnet.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) +
      Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64 := by decide
  exact mainnet

private theorem MainnetMember.orbitSize (member : MainnetMember config) :
    config.ORBIT_SIZE = Config.mainnet.ORBIT_SIZE := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := member
  rfl

private theorem ScenarioNumbers.conditionsAt (member : MainnetMember config)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale last) :
    ChainConditions Preset.mainnet config start step budget epochs (startEpoch + epochs) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := member
  have run := numbers.conditions.run
  exact { numbers.conditions with
    run := { run with
      configPositive := { run.configPositive with }
      fit := fun f before => { run.fit f before with } } }

private theorem ScenarioNumbers.fitAt (member : MainnetMember config)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale last) :
    RewardsFitRoot Preset.mainnet config Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat budget
      start.scores 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := member
  exact { numbers.fit with }

private theorem ScenarioNumbers.horizonAt (member : MainnetMember config)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale last) :
    epochs ≤ Preset.mainnet.horizon config start.scores
      Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := member
  exact numbers.horizon

private theorem ScenarioNumbers.orbitAt (member : MainnetMember config)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale last)
    (pq : .pq ≤ last) :
    orbitFloorBound Preset.mainnet config Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat budget =
      step.orbit := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := member
  exact numbers.orbit pq

/-- PQ `get_base_reward_per_increment` reads all active stake.

The scored state keeps the reward reads, so one pair of witnesses covers every successful trace. -/
private theorem ScenarioNumbers.scoredHead
    (member : MainnetMember config)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale last)
    {state : BeaconState Preset.mainnet fork} (spentLe : spent ≤ step.allowance)
    (holds : ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch
      blocks state)
    (within : (getCurrentEpoch state).toNat ≤ startEpoch + epochs) (pq : .pq ≤ fork) :
    ∃ prev total per, getAttestingSet state pq (getPreviousEpoch state) = .ok prev ∧
      getBaseRewardTotal config state = .ok total ∧
      getBaseRewardPerIncrement Preset.mainnet total = .ok per ∧
      ∀ scored, EpochTrace (EpochStage.action config checks) [.justification, .inactivity]
        state scored → OrbitHeadFit config scored pq prev.orbitCandidateCount.toNat
          (8192 * per.toNat) ∧ OrbitScaleFit scored pq scale ∧ BaseRewardRoom scored := by
  have loadLe := spentLe.2
  have few := numbers.load
  have size := holds.bounded.size_le
  change state.validators.data.size ≤ start.load + 2 * spent.load at size
  have loaded : state.validators.data.size ≤ start.load + 2 * step.allowance.load := by omega
  have registry : state.RegistryWithinLimit := by
    change state.validators.data.size ≤ 1099511627776
    omega
  have effective := holds.bounded.effective_le
    (holds.run ((numbers.conditionsAt member).spend spentLe) within) (by omega)
  have summed : effectiveBalanceSum state < 2 ^ 64 := by
    have := numbers.room
    omega
  obtain ⟨total, totalOk, low, -⟩ := getTotalActiveStake_exists_ok registry summed
  obtain ⟨per, perOk, perLe⟩ := getBaseRewardPerIncrement_le (preset := Preset.mainnet)
    (by decide) (by decide) low
  obtain ⟨prev, prevOk⟩ := holds.ring.held_previous pq
  have baseOk : getBaseRewardTotal config state = .ok total := by
    simpa only [getBaseRewardTotal, pq, ↓reduceIte] using totalOk
  have head := pqHead_of_state (checks := checks) pq summed holds.sets holds.orbitSizes
    (fun _ member => (UInt64.le_iff_toNat_le.mp (holds.shaped.capped _ member)).trans
      ((UInt64.le_iff_toNat_le.mp (capBoundAt_le_capMaxAt .mainnet fork _)).trans
        (capMaxAt_le_izar CapOrder.mainnet (by decide))))
    loaded few (member.orbitSize ▸ numbers.seats) orbitDeltaFit_mainnet prevOk baseOk perLe perOk
  have cap : Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
      Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 8192 := by decide
  rw [cap] at head
  exact ⟨prev, total, per, prevOk, baseOk, perOk, head⟩

/-- `process_attesting_set_update` has room for three caps and one exit churn ceiling.

Only the rewarded prefix needs the open supply inputs; no successful complete epoch is assumed. -/
private theorem ScenarioNumbers.movedRoom
    (member : MainnetMember config)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale last)
    {state moved : BeaconState Preset.mainnet fork} {ratio count bound : Nat}
    (spentLe : spent ≤ step.allowance)
    (holds : ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch
      blocks state)
    (within : (getCurrentEpoch state).toNat ≤ startEpoch + epochs) (pq : .pq ≤ fork)
    (inputs : PqEpochSupplyInputs config checks budget step.epochOrbit state pq ratio count
      bound)
    (computed : EpochTrace.run (EpochStage.action config checks)
      (readyStages ++ [.syncCommittees, .proposerLookahead]) state = .ok moved) :
    3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat + exitChurnCeiling config moved <
      2 ^ 64 := by
  apply movedRoom_of_supply holds.invariant maxEffectiveBalancesAligned_mainnet
    (by intro _; decide) (by decide) member.moved _ computed
  intro rewarded trace
  have run := holds.run ((numbers.conditionsAt member).spend spentLe) within
  have elapsed : (getCurrentEpoch state).toNat - startEpoch ≤ epochs := by omega
  have effective := holds.bounded.effective_le run elapsed
  have size := holds.bounded.size_le.trans run.load.1
  have room := numbers.room
  have issued := measure_le_of_head_pq deltasRaise_supply readsSupply_supply pq size (by decide)
    (by decide) (by omega)
    (max_le ((Nat.le_max_left _ _).trans run.effectiveStart) effective)
    holds.shaped.participationMatches holds.sets.inRange holds.ring inputs.fits inputs.head trace
  have supply := holds.bounded.supply
  have funded := run.supply_le_budget
  have paid := Nat.mul_le_mul_right (Preset.mainnet.epochIssuanceBeforeAltair budget) elapsed
  change _ ≤ _ + _ + step.epochOrbit at issued
  omega

/-- A floor on the curve bounds the rate charged to the 19456 ETH excess. -/
private theorem pqSlackIssuance_le {curve : Nat} (positive : 0 < least) (floor : least ≤ curve)
    (budgeted : curve ≤ budget) :
    Preset.mainnet.pqSlackIssuance curve (19456 * 10 ^ 9) ≤
      (64 * (budget.sqrt + 2) + 19456 * (64000000000 / least.sqrt)) * 56 / 64 := by
  have high := Nat.sqrt_le_sqrt budgeted
  have rate := Nat.div_le_div_left (a := 64000000000) (Nat.sqrt_le_sqrt floor)
    (Nat.sqrt_pos.mpr positive)
  change (64 * (curve.sqrt + 2) + 19456 * (64000000000 / curve.sqrt)) * 56 / 64 ≤ _
  omega

/-- At the cached PQ epoch end the least stake bounds every checked numerator, up to weight 26.

The budget bounds the flag balance even when its signers have since exited. -/
private theorem ScenarioNumbers.flagNumerator
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale last)
    {state : BeaconState Preset.mainnet fork} (summed : effectiveBalanceSum state ≤ budget)
    (floor : ∀ t, getBaseRewardTotal config state = .ok t → least ≤ t.toNat) :
    PqFlagNumeratorFits config state (capMaxAt Preset.mainnet fork).toNat := by
  intro total per based rated _ flag indices p _ weighed
  have low := floor total based
  have increment := numbers.increment
  have room := numbers.room
  have covered := (Nat.le_max_left _ _).trans numbers.conditions.run.effectiveStart
  have inc : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT ≤ total := by
    change 1000000000 ≤ total.toNat
    omega
  obtain ⟨_, rate, exactRate⟩ := getBaseRewardPerIncrement_eq_div (by decide) (by decide) inc
  cases Except.ok.inj (rate.symm.trans rated)
  obtain ⟨_, read, amount⟩ := getTotalBalance_exists_ok (getTotalBalance_ok_iff.mp weighed).1
    (by omega : effectiveBalanceSum state < 2 ^ 64)
  cases Except.ok.inj (read.symm.trans weighed)
  have weight : ∀ i, (participationFlagWeight fork i).toNat ≤ 26 := by
    cases fork <;> decide
  rw [exactRate, UInt64.toNat_div]
  exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    -- The largest cap of any fork is Izar's, 8192 ETH.
    (Nat.div_le_div_right (capMaxAt_le_izar CapOrder.mainnet (by decide)))
    (Nat.div_le_div_left (Nat.sqrt_le_sqrt low) (Nat.sqrt_pos.mpr (by omega)))) (weight flag))
    (Nat.div_le_div_right (amount.trans (max_le covered summed)))).trans_lt numbers.numerator

/-- At each epoch end of a run of slots, the facts that a scenario assumes at the cached state.

Before PQ they are the condition on the signers.

From PQ they are the candidate floor, the least stake and the limit on the previous signers.

The slots advance, and the facts are read, under `config`. -/
def ScenarioEndsFromAt (config : Config) (least : Nat) (checks : SignatureChecks)
    (f : ForkedBeaconState Preset.mainnet) (n : Nat) : Prop :=
  ∀ steps < n, ∀ reached, advanceSlotsAcross config checks steps f = .ok reached →
    (reached.state.slot.toNat + 1) % Preset.mainnet.SLOTS_PER_EPOCH.toNat = 0 →
    ∀ cached, processSlot reached.state = .ok cached →
      (reached.fork < .pq → SignersWithinActive cached) ∧
      (.pq ≤ reached.fork → TotalActiveFloor config cached ∧
        (∀ total, getBaseRewardTotal config cached = .ok total → least ≤ total.toNat) ∧
        PreviousActiveWithin config cached (19456 * 10 ^ 9))

/-- `ScenarioEndsFromAt` under `Config.mainnet`. -/
def ScenarioEndsFrom (least : Nat) (checks : SignatureChecks)
    (f : ForkedBeaconState Preset.mainnet) (n : Nat) : Prop :=
  ScenarioEndsFromAt Config.mainnet least checks f n

private theorem ScenarioEndsFromAt.signers {f n}
    (ends : ScenarioEndsFromAt config least checks f n) :
    SignersAtEnds config checks f n :=
  fun i lt r ok b c rd => (ends i lt r ok b c rd).1

/-- With less than `signerStakeFloor` active, the signers hold at most the active balance.

From Altair, a state with at least that much active stake meets it, whoever signed.

So it says nothing on mainnet from Altair to Izar while the active stake stays above the floor.

Before Altair it asks for the signers at any stake. -/
def SignersWithinActiveBelowFloor {preset : Preset} {fork : Fork}
    (state : BeaconState preset fork) : Prop :=
  (.altair ≤ fork → ∀ total, getTotalActiveBalance state = .ok total →
    total.toNat < signerStakeFloor) → SignersWithinActive state

/-- `ScenarioEndsFromAt` with `SignersWithinActiveBelowFloor` in place of the condition on signers.

From PQ the conditions are the same. -/
def ScenarioEndsAboveFloor (config : Config) (least : Nat) (checks : SignatureChecks)
    (f : ForkedBeaconState Preset.mainnet) (n : Nat) : Prop :=
  ∀ steps < n, ∀ reached, advanceSlotsAcross config checks steps f = .ok reached →
    (reached.state.slot.toNat + 1) % Preset.mainnet.SLOTS_PER_EPOCH.toNat = 0 →
    ∀ cached, processSlot reached.state = .ok cached →
      (reached.fork < .pq → SignersWithinActiveBelowFloor cached) ∧
      (.pq ≤ reached.fork → TotalActiveFloor config cached ∧
        (∀ total, getBaseRewardTotal config cached = .ok total → least ≤ total.toNat) ∧
        PreviousActiveWithin config cached (19456 * 10 ^ 9))

/-- The condition on the signers at any stake gives the one below the floor. -/
theorem ScenarioEndsFromAt.aboveFloor {f n} (ends : ScenarioEndsFromAt config least checks f n) :
    ScenarioEndsAboveFloor config least checks f n :=
  fun i lt r ok b c rd => ⟨fun early _ => (ends i lt r ok b c rd).1 early,
    (ends i lt r ok b c rd).2⟩

/-- Under the numbers of a scenario, enough active stake covers the rewards of any signers. -/
private theorem ScenarioNumbers.signersOrStake
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale last)
    {fork : Fork} {state : BeaconState Preset.mainnet fork}
    (below : SignersWithinActiveBelowFloor state) :
    SignersWithinActive state ∨ StakeCovers budget
      (Preset.mainnet.epochIssuanceBeforeAltair budget + step.epochOrbit) state := by
  by_cases little : .altair ≤ fork → ∀ total, getTotalActiveBalance state = .ok total →
      total.toNat < signerStakeFloor
  · exact .inl (below little)
  push Not at little
  obtain ⟨altair, total, active, floor⟩ := little
  refine .inr ⟨altair, fun total' active' => ?_⟩
  cases Except.ok.inj (active.symm.trans active')
  have increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 10 ^ 9 := by decide
  have factor : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat *
      Preset.mainnet.BASE_REWARD_FACTOR.toNat = 64000000000 := by decide
  -- The root of 3 million ETH is 54,772,255, so an increment earns at most 1168 Gwei.
  have root : 54772255 ≤ Nat.sqrt total.toNat :=
    Nat.le_sqrt.mpr (Nat.le_trans (by decide : 54772255 * 54772255 ≤ signerStakeFloor) floor)
  have per : 64000000000 / Nat.sqrt total.toNat ≤ 1168 :=
    (Nat.div_le_div_left root (by decide)).trans (by decide)
  rw [factor, increment]
  calc 54 * (64000000000 / Nat.sqrt total.toNat) * (budget / 10 ^ 9) ^ 2
      ≤ 54 * 1168 * (budget / 10 ^ 9) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ per)
    _ ≤ _ := numbers.stake
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.div_le_div_right floor))

private theorem ScenarioEndsAboveFloor.signers {f n}
    (ends : ScenarioEndsAboveFloor config least checks f n)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale last) :
    SignersOrStakeAtEnds config checks budget
      (Preset.mainnet.epochIssuanceBeforeAltair budget + step.epochOrbit) f n :=
  fun i lt r ok b c rd early => numbers.signersOrStake ((ends i lt r ok b c rd).1 early)

/-- Prove the generic epoch inputs at a cached boundary using only earlier epoch ends. -/
private theorem ScenarioEndsAboveFloor.epochsOpen {f n}
    -- At each epoch end of the run, the conditions of the scenario hold.
    (ends : ScenarioEndsAboveFloor config least checks f n)
    -- The configuration is mainnet with its fork epochs moved.
    (member : MainnetMember config)
    -- The numbers of the scenario hold.
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale last)
    -- The blocks so far spend at most the allowance of the step.
    (spentLe : spent ≤ step.allowance)
    -- The state keeps the facts of the chain, with the bounds raised by what the blocks spent.
    (holds : ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch
      blocks f.state)
    -- The end of the run is within the epochs of the chain.
    (within : (f.state.slot.toNat + n) / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      startEpoch + epochs) :
    -- From PQ, the open inputs hold at each epoch end of the run.
    PqEpochsOpen config checks (start.spend spent) (step.spend spent) budget epochs f
      n := by
  have signers : SignersOrStakeAtEnds config checks budget
      (Preset.mainnet.epochIssuanceBeforeAltair budget + (step.spend spent).epochOrbit) f n := by
    have raised := ends.signers numbers
    exact raised
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro lt r ok boundary c rd pq
    have prefixWithin := (Nat.div_le_div_right
      (Nat.add_le_add_left lt.le f.state.slot.toNat)).trans within
    have cond := numbers.conditionsAt member |>.spend spentLe
    have prior := ChainHolds.of_advanceSlotsAcross_stake cond (Nat.le_refl _) i holds prefixWithin
      (fun j hj => signers j (hj.trans lt))
      (fun j hj s so b cached co late => (ih j hj (hj.trans lt) s so b cached co late).supplyOpen)
      (fun _ => member.delays) (by intro _; decide)
      (fun _ _ => by decide) ok
    have cached := prior.of_processSlot (by decide) rd
    have time : (getCurrentEpoch c).toNat ≤ startEpoch + epochs := by
      rw [getCurrentEpoch_toNat, processSlot_slot rd, advanceSlotsAcross_slot i ok]
      exact prefixWithin
    have run := cached.run cond time
    have summed := cached.bounded.effective_le run (by omega)
    obtain ⟨floor, absolute, previous⟩ := (ends i lt r ok boundary c rd).2 pq
    obtain ⟨prev, total, per, prevOk, totalOk, perOk, head⟩ :=
      numbers.scoredHead (checks := checks) member spentLe cached time pq
    have increment := numbers.increment
    have room := numbers.room
    have budgeted := (getBaseRewardTotal_le_budget (cached.bounded.size_le.trans run.load.1)
      summed (by omega) totalOk).trans
        (max_le ((Nat.le_max_left _ _).trans run.effectiveStart) (Nat.le_refl _))
    have inputs : PqEpochSupplyInputs config checks budget step.epochOrbit c pq scale
        prev.orbitCandidateCount.toNat (8192 * per.toNat) := by
      refine ⟨fun scored trace => ⟨(head scored trace).1,
        fun set read => ((head scored trace).2.1 set read).2.2⟩, 19456 * 10 ^ 9,
        previous _, fun curve read => ?_⟩
      cases Except.ok.inj (read.symm.trans totalOk)
      exact (Nat.add_le_add
        (pqSlackIssuance_le (by omega) (absolute _ totalOk) budgeted)
        ((Nat.min_le_left _ _).trans
          (epochOrbitFits_of_floor pq floor prevOk totalOk perOk budgeted member.ejectionEq))).trans
        ((Nat.add_comm _ _).trans_le numbers.epochOrbit)
    have fit := numbers.fitAt member
    have horizon := numbers.horizonAt member
    have half := numbers.half
    have scaled : Preset.mainnet.baseRewardCeiling
          Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat * 26 < 2 ^ 38 * 64 ∧
        Preset.mainnet.rewardsCeilingPq budget scale
          Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat < 2 ^ 64 :=
      ⟨orbitDeltaFit_mainnet, numbers.scaled⟩
    rw [← capMaxAt_of_pq pq] at fit horizon half scaled
    refine ⟨_, _, _, ⟨fit, horizon, half, ?_, head, inputs.fits,
      numbers.flagNumerator summed (absolute · ·), scaled,
      fun _ => numbers.movedRoom member spentLe cached time pq inputs⟩⟩
    -- The supply at the top of the chain is within the budget.
    rw [RunStart.chainTop_spend _ _ _ _ spentLe]
    have funded := numbers.conditions.run.supply_le_budget
    change _ + _ + _ + step.epochOrbit < _
    omega

/-- The epoch inputs from the condition on the signers at any stake. -/
private theorem ScenarioEndsFromAt.epochsOpen {f n}
    -- At each epoch end of the run, the conditions of the scenario hold.
    (ends : ScenarioEndsFromAt config least checks f n)
    -- The configuration is mainnet with its fork epochs moved.
    (member : MainnetMember config)
    -- The numbers of the scenario hold.
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale last)
    -- The blocks so far spend at most the allowance of the step.
    (spentLe : spent ≤ step.allowance)
    -- The state keeps the facts of the chain, with the bounds raised by what the blocks spent.
    (holds : ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch
      blocks f.state)
    -- The end of the run is within the epochs of the chain.
    (within : (f.state.slot.toNat + n) / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      startEpoch + epochs) :
    -- From PQ, the open inputs hold at each epoch end of the run.
    PqEpochsOpen config checks (start.spend spent) (step.spend spent) budget epochs f n :=
  ends.aboveFloor.epochsOpen member numbers spentLe holds within

/-- A history of bounded blocks records the floors where the orbit reads the curve.

`limits` bounds each block, and `least` is the least stake at the end of a PQ epoch. -/
inductive ScenarioChainWithin (limits : BlockLimits) (least : Nat) (checks : SignatureChecks)
    (f : ForkedBeaconState Preset.mainnet) :
    Nat → ChainSpend → ForkedBeaconState Preset.mainnet → Prop where
  | start : ScenarioChainWithin limits least checks f 0 0 f
  | block {count spent r fork} {engine : ExecutionEngine Preset.mainnet fork}
      {signed : SignedBeaconBlock Preset.mainnet fork} {validateResult after}
      (prior : ScenarioChainWithin limits least checks f count spent r)
      (bounded : BlockBounded limits signed.message.body)
      (ends : ScenarioEndsFrom least checks r (signed.message.slot.toNat - r.state.slot.toNat))
      -- The candidate floor before a PQ block, apart from the floors at the epoch ends.
      (floor : .pq ≤ fork → ∀ advanced, advanceSlotsAcross Config.mainnet checks
        (signed.message.slot.toNat - r.state.slot.toNat) r = .ok ⟨fork, advanced⟩ →
        TotalActiveFloor Config.mainnet advanced)
      -- From Izar the slashings name no validator with a derived key, for which nobody can sign.
      (underived : BlockSlashesUnderived Config.mainnet checks r signed)
      (ok : stateTransitionAcross Config.mainnet checks engine r signed validateResult =
        .ok after) :
      ScenarioChainWithin limits least checks f (count + 1)
        (spent + blockSpend signed.message.body) ⟨fork, after⟩

/-- A history of bounded blocks records the floors where the orbit reads the curve.

`limits` bounds each block, and `least` is the least stake at the end of a PQ epoch.

The slots and blocks are processed under `config`. -/
inductive ScenarioChainWithinAt (config : Config) (limits : BlockLimits) (least : Nat)
    (checks : SignatureChecks)
    (f : ForkedBeaconState Preset.mainnet) :
    Nat → ChainSpend → ForkedBeaconState Preset.mainnet → Prop where
  | start : ScenarioChainWithinAt config limits least checks f 0 0 f
  | block {count spent r fork} {engine : ExecutionEngine Preset.mainnet fork}
      {signed : SignedBeaconBlock Preset.mainnet fork} {validateResult after}
      (prior : ScenarioChainWithinAt config limits least checks f count spent r)
      (bounded : BlockBounded limits signed.message.body)
      (ends : ScenarioEndsFromAt config least checks r
        (signed.message.slot.toNat - r.state.slot.toNat))
      -- The candidate floor before a PQ block, apart from the floors at the epoch ends.
      (floor : .pq ≤ fork → ∀ advanced, advanceSlotsAcross config checks
        (signed.message.slot.toNat - r.state.slot.toNat) r = .ok ⟨fork, advanced⟩ →
        TotalActiveFloor config advanced)
      -- From Izar the slashings name no validator with a derived key, for which nobody can sign.
      (underived : BlockSlashesUnderived config checks r signed)
      (ok : stateTransitionAcross config checks engine r signed validateResult =
        .ok after) :
      ScenarioChainWithinAt config limits least checks f (count + 1)
        (spent + blockSpend signed.message.body) ⟨fork, after⟩

/-- `ScenarioChainWithinAt` that asks for the signers only below `signerStakeFloor`.

At each epoch end on the way to a block it takes `ScenarioEndsAboveFloor`. -/
inductive ScenarioChainAboveFloor (config : Config) (limits : BlockLimits) (least : Nat)
    (checks : SignatureChecks) (f : ForkedBeaconState Preset.mainnet) :
    Nat → ChainSpend → ForkedBeaconState Preset.mainnet → Prop where
  | start : ScenarioChainAboveFloor config limits least checks f 0 0 f
  | block {count spent r fork} {engine : ExecutionEngine Preset.mainnet fork}
      {signed : SignedBeaconBlock Preset.mainnet fork} {validateResult after}
      (prior : ScenarioChainAboveFloor config limits least checks f count spent r)
      (bounded : BlockBounded limits signed.message.body)
      (ends : ScenarioEndsAboveFloor config least checks r
        (signed.message.slot.toNat - r.state.slot.toNat))
      -- The candidate floor before a PQ block, apart from the floors at the epoch ends.
      (floor : .pq ≤ fork → ∀ advanced, advanceSlotsAcross config checks
        (signed.message.slot.toNat - r.state.slot.toNat) r = .ok ⟨fork, advanced⟩ →
        TotalActiveFloor config advanced)
      -- From Izar the slashings name no validator with a derived key, for which nobody can sign.
      (underived : BlockSlashesUnderived config checks r signed)
      (ok : stateTransitionAcross config checks engine r signed validateResult =
        .ok after) :
      ScenarioChainAboveFloor config limits least checks f (count + 1)
        (spent + blockSpend signed.message.body) ⟨fork, after⟩

/-- A history with the condition on the signers at any stake has it below the floor. -/
theorem ScenarioChainWithinAt.aboveFloor {count f r}
    (chain : ScenarioChainWithinAt config limits least checks f count spent r) :
    ScenarioChainAboveFloor config limits least checks f count spent r := by
  induction chain with
  | start => exact .start
  | block _ bounded ends floor underived ok ih =>
    exact .block ih bounded ends.aboveFloor floor underived ok

/-- Mainnet histories record bounded blocks and the floors where the orbit reads the curve. -/
inductive ScenarioChain (checks : SignatureChecks) (f : ForkedBeaconState Preset.mainnet) :
    Nat → ChainSpend → ForkedBeaconState Preset.mainnet → Prop where
  | start : ScenarioChain checks f 0 0 f
  | block {count spent r fork} {engine : ExecutionEngine Preset.mainnet fork}
      {signed : SignedBeaconBlock Preset.mainnet fork} {validateResult after}
      (prior : ScenarioChain checks f count spent r)
      (bounded : BlockBounded BlockLimits.mainnet signed.message.body)
      (ends : ScenarioEnds checks r (signed.message.slot.toNat - r.state.slot.toNat))
      (floor : .pq ≤ fork → ∀ advanced, advanceSlotsAcross Config.mainnet checks
        (signed.message.slot.toNat - r.state.slot.toNat) r = .ok ⟨fork, advanced⟩ →
        TotalActiveFloor Config.mainnet advanced)
      -- From Izar the slashings name no validator with a derived key, for which nobody can sign.
      (underived : BlockSlashesUnderived Config.mainnet checks r signed)
      (ok : stateTransitionAcross Config.mainnet checks engine r signed validateResult =
        .ok after) :
      ScenarioChain checks f (count + 1) (spent + blockSpend signed.message.body) ⟨fork, after⟩

private theorem scenarioCap {fork} {s : BeaconState Preset.mainnet fork} (shaped : Shaped s)
    (i : Nat) : effectiveAt ⟨fork, s⟩ i ≤ Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
  by_cases inside : i < s.validators.data.size
  · simp only [effectiveAt, Array.getElem?_eq_getElem inside, Option.map_some, Option.getD_some]
    exact (UInt64.le_iff_toNat_le.mp (shaped.capped _ (Array.getElem_mem inside))).trans
      ((UInt64.le_iff_toNat_le.mp (capBoundAt_le_capMaxAt .mainnet fork _)).trans
        (capMaxAt_le_izar CapOrder.mainnet (by decide)))
  · simp [effectiveAt, Array.getElem?_eq_none (by omega : s.validators.data.size ≤ i)]

/-- A mainnet history is a history within the mainnet limits at a least stake of 13 ETH. -/
private theorem ScenarioChain.within {count f r} (chain : ScenarioChain checks f count spent r) :
    ScenarioChainWithin BlockLimits.mainnet (13 * 10 ^ 9) checks f count spent r := by
  induction chain with
  | start => exact .start
  | block _ bounded ends floor underived ok ih => exact .block ih bounded ends floor underived ok

/-- A history within the limits is the same history under `Config.mainnet`. -/
private theorem ScenarioChainWithin.toAt {count f r}
    (chain : ScenarioChainWithin limits least checks f count spent r) :
    ScenarioChainWithinAt Config.mainnet limits least checks f count spent r := by
  induction chain with
  | start => exact .start
  | block _ bounded ends floor underived ok ih => exact .block ih bounded ends floor underived ok

/-- A mainnet history with the condition on the signers at any stake has it below the floor. -/
theorem ScenarioChainWithin.aboveFloor {count f r}
    (chain : ScenarioChainWithin limits least checks f count spent r) :
    ScenarioChainAboveFloor Config.mainnet limits least checks f count spent r :=
  chain.toAt.aboveFloor

/-- Each block's charge follows from the chain before it, without assuming its own charge. -/
private theorem ScenarioChainAboveFloor.holds {count : Nat}
    {f r : ForkedBeaconState Preset.mainnet}
    (chain : ScenarioChainAboveFloor config limits least checks f count spent r)
    (member : MainnetMember config)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale last)
    -- The step is that of a fork at least the one the chain reaches.
    (reachedLe : r.fork ≤ last)
    (holds : ChainHolds config start step budget startEpoch blocks f.state)
    (spentLe : spent ≤ step.allowance)
    (within : r.state.slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs) :
    ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch
      (blocks + count) r.state := by
  induction chain with
  | start => simpa only [RunStart.spend_zero, BlockStep.spend_zero, Nat.add_zero] using holds
  | @block count prior r fork engine signed validateResult after _ bounded ends floor underived
      ok ih =>
    obtain ⟨advanced, later, advancedOk, advancedSlot, blockOk⟩ := stateTransitionAcross_advanced ok
    have blockWithin : signed.message.slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
        startEpoch + epochs := by rwa [← (stateTransitionAcross_slot ok).2]
    obtain ⟨dep, load⟩ := spentLe
    simp only [ChainSpend.add_deposits, ChainSpend.add_load] at dep load
    have priorLe : prior ≤ step.allowance := ⟨by omega, by omega⟩
    have earlier := fork_le_of_chainSteps (stateTransitionAcross_chainSteps ok)
    have before := ih (Nat.le_trans earlier reachedLe) priorLe
      ((Nat.div_le_div_right later.le).trans blockWithin)
    have time : (r.state.slot.toNat + (signed.message.slot.toNat - r.state.slot.toNat)) /
        Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs := by
      rwa [Nat.add_sub_cancel' later.le]
    have signers : SignersOrStakeAtEnds config checks budget
        (Preset.mainnet.epochIssuanceBeforeAltair budget + (step.spend prior).epochOrbit) r
        (signed.message.slot.toNat - r.state.slot.toNat) := by
      have raised := ends.signers numbers
      exact raised
    have epochEnds := ends.epochsOpen member numbers priorLe before time
    have supply : PqEpochSupplyOpen config checks budget step.epochOrbit r
        (signed.message.slot.toNat - r.state.slot.toNat) :=
      fun i lt s so b c rd pq => (epochEnds i lt s so b c rd pq).supplyOpen
    have cond := numbers.conditionsAt member |>.spend priorLe
    have advancedHolds := ChainHolds.of_advanceSlotsAcross_stake cond (Nat.le_refl _) _ before time
      signers supply (fun _ => member.delays)
      (by intro _; decide) (fun _ _ => by decide) advancedOk
    have advancedTime : (getCurrentEpoch advanced).toNat ≤ startEpoch + epochs := by
      rwa [getCurrentEpoch_toNat, advancedSlot]
    have run := advancedHolds.run cond advancedTime
    have elapsed : (getCurrentEpoch advanced).toNat - startEpoch ≤ epochs := by omega
    have room := numbers.room
    have budgeted : ∀ t, getBaseRewardTotal config advanced = .ok t → t.toNat ≤ budget :=
      fun _ read => (getBaseRewardTotal_le_budget (advancedHolds.bounded.size_le.trans run.load.1)
        (advancedHolds.bounded.effective_le run elapsed) (by omega) read).trans
          (max_le ((Nat.le_max_left _ _).trans run.effectiveStart) (Nat.le_refl _))
    have charge : PqBlockCharge config checks (orbitFloorBound Preset.mainnet config
          Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat budget) r signed after := by
      apply PqBlockCharge.of_floor member.ejection
      · intro pq s read
        cases Except.ok.inj (advancedOk.symm.trans read)
        exact ⟨scenarioCap advancedHolds.shaped, floor pq _ advancedOk, budgeted⟩
      · intro pq
        refine ⟨scenarioCap
            (stateTransitionAcross_shaped .mainnet (fun _ _ => by decide) ok before.shaped), ?_,
          fun t read => budgeted t ((processBlock_baseRewardTotal blockOk) ▸ read)⟩
        -- A block keeps the epoch, both attesting sets and the reward curve.
        intro late epoch which set total read based
        rw [(setsKept_processBlock blockOk).getAttestingSet_eq late] at read
        rw [processBlock_baseRewardTotal blockOk] at based
        apply floor pq advanced advancedOk late epoch ?_ set total read based
        simpa only [getPreviousEpoch, getCurrentEpoch, processBlock_slot blockOk] using which
    have blockLe : blockSpend signed.message.body ≤ (step.spend prior).allowance := by
      simp only [BlockStep.spend, ChainSpend.le_def, ChainSpend.sub_deposits, ChainSpend.sub_load]
      omega
    have next := ChainHolds.of_stateTransitionAcross_stake cond (Nat.le_refl _)
      ((numbers.covers _ reachedLe).spend priorLe) (by decide) member.withdrawable
      (by decide) (fun _ => member.delays) (by intro _; decide)
      (fun _ _ => by decide) before
      -- Only a PQ block has an orbit charge.
      (fun pq => by
        rw [numbers.orbitAt member (Nat.le_trans pq reachedLe)] at charge
        exact charge pq)
      underived bounded blockLe blockWithin signers supply ok
    rwa [RunStart.spend_spend, BlockStep.spend_spend, Nat.add_assoc] at next

/-- The charge of each block, from the condition on the signers at any stake. -/
private theorem ScenarioChainWithinAt.holds {count : Nat} {f r : ForkedBeaconState Preset.mainnet}
    -- A history of `count` bounded blocks leads from `f` to `r`.
    (chain : ScenarioChainWithinAt config limits least checks f count spent r)
    -- The configuration is mainnet with its fork epochs moved.
    (member : MainnetMember config)
    -- The numbers of the scenario hold.
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale last)
    -- The fork reached is at most the fork of the last block.
    (reachedLe : r.fork ≤ last)
    -- The first state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks f.state)
    -- The blocks spend at most the allowance of the step.
    (spentLe : spent ≤ step.allowance)
    -- The state reached is within the epochs of the chain.
    (within : r.state.slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs) :
    -- The state reached keeps the facts of the chain, with the bounds raised by what was spent.
    ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch
      (blocks + count) r.state :=
  chain.aboveFloor.holds member numbers reachedLe holds spentLe within

/-- The scenario under a member of the mainnet family, with the Izar inputs as premises. -/
private theorem processSlotsAcross_exists_ok_of_scenarioMember {count : Nat}
    {forked reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    -- The configuration is mainnet with its fork epochs moved.
    (member : MainnetMember config)
    -- The numbers of the scenario hold, up to the fork reached.
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale reached.fork)
    -- The first state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    -- A history of `count` bounded blocks leads from `forked` to `reached`.
    (chain : ScenarioChainAboveFloor config limits least checks forked count spent reached)
    -- The blocks spend at most the allowance of the step.
    (spentLe : spent ≤ step.allowance)
    -- The target slot is after the slot of the state reached.
    (later : reached.state.slot < slot)
    -- The target slot is within the epochs of the chain.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- At each epoch end of the run, the conditions of the scenario hold.
    (ends : ScenarioEndsAboveFloor config least checks reached
      (slot.toNat - reached.state.slot.toNat))
    -- The draws of the run end.
    (draws : DrawsEnd config checks reached (slot.toNat - reached.state.slot.toNat))
    -- Each state from Gloas that the run reaches before its end is sized.
    (sized : StatesSized config checks reached (slot.toNat - reached.state.slot.toNat))
    -- A run that starts before Altair ends within the epoch limit before Altair.
    (limit : EpochLimitBeforeAltair reached (slot.toNat - reached.state.slot.toNat))
    -- At a due upgrade from Heze, each stored index names an entry.
    (indices : IzarUpgradeIndices config checks reached (slot.toNat - reached.state.slot.toNat))
    -- At each due upgrade from Heze, enough validators are registered and the draws end.
    (izarInputs : IzarUpgradeInputs config checks reached (slot.toNat - reached.state.slot.toNat)) :
    -- The slots advance to the target slot.
    ∃ after, processSlotsAcross config checks reached slot = .ok after ∧
      -- The state after them keeps the facts of the chain, with the bounds raised by the blocks.
      ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch
        (blocks + count) after.state := by
  have lt := UInt64.lt_iff_toNat_lt.mp later
  have reachedHolds := chain.holds member numbers (Nat.le_refl _) holds spentLe
    ((Nat.div_le_div_right lt.le).trans within)
  have pqEpochs := ends.epochsOpen member numbers spentLe reachedHolds
    (by rwa [Nat.add_sub_cancel' lt.le])
  have signers : SignersOrStakeAtEnds config checks budget
      (Preset.mainnet.epochIssuanceBeforeAltair budget + (step.spend spent).epochOrbit) reached
      (slot.toNat - reached.state.slot.toNat) := by
    have raised := ends.signers numbers
    exact raised
  exact reachedHolds.processSlotsAcross_exists_ok_stake
    (numbers.conditionsAt member |>.spend spentLe) (Nat.le_refl _) member.delays later within
    signers draws sized limit indices izarInputs pqEpochs (fun _ _ _ _ => by intro _; decide)

/-- After a history of bounded blocks, every slot advance within the epochs of the chain succeeds.

It holds for any numbers that meet `ScenarioNumbers` at the fork of the last block.

`PqBlockCharge.of_floor` bounds the orbit charge of each block under `TotalActiveFloor`.

At a PQ epoch end the cached floors and the limit on the signers supply `PqEpochsOpen`. -/
theorem processSlotsAcross_exists_ok_of_scenario {count : Nat}
    {forked reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale reached.fork)
    (holds : ChainHolds Config.mainnet start step budget startEpoch blocks forked.state)
    (chain : ScenarioChainWithin limits least checks forked count spent reached)
    (spentLe : spent ≤ step.allowance)
    (later : reached.state.slot < slot)
    -- The advance ends within the epochs of the chain.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    (ends : ScenarioEndsFrom least checks reached (slot.toNat - reached.state.slot.toNat))
    (draws : DrawsEnd Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    (sized : StatesSized Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    (limit : EpochLimitBeforeAltair reached (slot.toNat - reached.state.slot.toNat)) :
    ∃ after, processSlotsAcross Config.mainnet checks reached slot = .ok after ∧
      ChainHolds Config.mainnet (start.spend spent) (step.spend spent) budget startEpoch
        (blocks + count) after.state :=
  processSlotsAcross_exists_ok_of_scenarioMember MainnetMember.mainnet numbers holds
    chain.toAt.aboveFloor spentLe later within ends.aboveFloor draws sized limit
    (IzarUpgradeIndices.mainnet checks reached _)
    (IzarUpgradeInputs.mainnet checks reached _)

/-- The scenario on a mainnet schedule: the advance to the supplied target slot succeeds.

`config` is `Config.mainnet` with its fork epochs moved, so the advance may cross into Izar.

A crossing at `U` needs the target slot to reach the first slot of `U`.

The first epoch end that reads a populated attesting set is that of `U + 1`.

It needs the target slot to reach the first slot of `U + 2`.

The premises do not make either slot reachable.

The due Izar upgrade takes its indices and inputs as premises over the final advance. -/
theorem processSlotsAcross_exists_ok_of_scenarioAt {config : Config} {count : Nat}
    {forked reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    -- The configuration is mainnet with any fork epochs.
    (scheduled : config.RescheduledFrom Config.mainnet)
    -- The numbers of the scenario hold, up to the fork reached.
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale reached.fork)
    -- The first state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    -- A history of `count` bounded blocks leads from `forked` to `reached`.
    (chain : ScenarioChainWithinAt config limits least checks forked count spent reached)
    -- The blocks spend at most the allowance of the step.
    (spentLe : spent ≤ step.allowance)
    -- The target slot is after the slot of the state reached.
    (later : reached.state.slot < slot)
    -- The advance ends within the epochs of the chain.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- At each epoch end of the run, the conditions of the scenario hold.
    (ends : ScenarioEndsFromAt config least checks reached (slot.toNat - reached.state.slot.toNat))
    -- The draws of the run end.
    (draws : DrawsEnd config checks reached (slot.toNat - reached.state.slot.toNat))
    -- Each state from Gloas that the run reaches before its end is sized.
    (sized : StatesSized config checks reached (slot.toNat - reached.state.slot.toNat))
    -- A run that starts before Altair ends within the epoch limit before Altair.
    (limit : EpochLimitBeforeAltair reached (slot.toNat - reached.state.slot.toNat))
    -- At a due upgrade from Heze, each stored index names an entry.
    (indices : IzarUpgradeIndices config checks reached (slot.toNat - reached.state.slot.toNat))
    -- At each due upgrade from Heze, enough validators are registered and the draws end.
    (izarInputs : IzarUpgradeInputs config checks reached (slot.toNat - reached.state.slot.toNat)) :
    -- The slots advance to the target slot.
    ∃ after, processSlotsAcross config checks reached slot = .ok after ∧
      -- The state after them keeps the facts of the chain, with the bounds raised by the blocks.
      ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch
        (blocks + count) after.state :=
  processSlotsAcross_exists_ok_of_scenarioMember scheduled numbers holds chain.aboveFloor
    spentLe later within ends.aboveFloor draws sized limit indices izarInputs

/-- `processSlotsAcross_exists_ok_of_scenarioAt` that asks for the signers only below a stake.

Above `signerStakeFloor` the budget covers the rewards of any signers. -/
theorem processSlotsAcross_exists_ok_of_scenarioAboveFloor {config : Config} {count : Nat}
    {forked reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    -- The configuration is mainnet with any fork epochs.
    (scheduled : config.RescheduledFrom Config.mainnet)
    -- The numbers of the scenario hold, up to the fork reached.
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale reached.fork)
    -- The first state keeps the facts of the chain, after `blocks` blocks.
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    -- A history of `count` bounded blocks leads from `forked` to `reached`.
    (chain : ScenarioChainAboveFloor config limits least checks forked count spent reached)
    -- The blocks spend at most the allowance of the step.
    (spentLe : spent ≤ step.allowance)
    -- The target slot is after the slot of the state reached.
    (later : reached.state.slot < slot)
    -- The advance ends within the epochs of the chain.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- At each epoch end of the run, the conditions of the scenario hold.
    (ends : ScenarioEndsAboveFloor config least checks reached
      (slot.toNat - reached.state.slot.toNat))
    -- The draws of the run end.
    (draws : DrawsEnd config checks reached (slot.toNat - reached.state.slot.toNat))
    -- Each state from Gloas that the run reaches before its end is sized.
    (sized : StatesSized config checks reached (slot.toNat - reached.state.slot.toNat))
    -- A run that starts before Altair ends within the epoch limit before Altair.
    (limit : EpochLimitBeforeAltair reached (slot.toNat - reached.state.slot.toNat))
    -- At a due upgrade from Heze, each stored index names an entry.
    (indices : IzarUpgradeIndices config checks reached (slot.toNat - reached.state.slot.toNat))
    -- At each due upgrade from Heze, enough validators are registered and the draws end.
    (izarInputs : IzarUpgradeInputs config checks reached (slot.toNat - reached.state.slot.toNat)) :
    -- The slots advance to the target slot.
    ∃ after, processSlotsAcross config checks reached slot = .ok after ∧
      -- The state after them keeps the facts of the chain, with the bounds raised by the blocks.
      ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch
        (blocks + count) after.state :=
  processSlotsAcross_exists_ok_of_scenarioMember scheduled numbers holds chain spentLe later
    within ends draws sized limit indices izarInputs

end Numbers

/-- PQ `get_base_reward_per_increment` reads all active stake.

The scored state keeps the reward reads, so one pair of witnesses covers every successful trace.

At the top registry load of 21,004,288, the 1024-seat orbit needs scale at most 20,512. -/
theorem ChainHolds.scoredHead_pqMainnet {last fork : Fork} {state : BeaconState Preset.mainnet fork}
    {startEpoch blocks : Nat} {spent : ChainSpend} (early : startEpoch ≤ 2 ^ 40)
    (spentLe : spent ≤ BlockStep.pqMainnet.allowance)
    (holds : ChainHolds Config.mainnet ((RunStart.mainnet startEpoch).spend spent)
      ((BlockStep.pqMainnetAt last).spend spent) (2 ^ 57) startEpoch blocks state)
    (within : (getCurrentEpoch state).toNat ≤ startEpoch + 1894) (pq : .pq ≤ fork) :
    ∃ prev total per, getAttestingSet state pq (getPreviousEpoch state) = .ok prev ∧
      getBaseRewardTotal Config.mainnet state = .ok total ∧
      getBaseRewardPerIncrement Preset.mainnet total = .ok per ∧
      ∀ scored, EpochTrace (EpochStage.action Config.mainnet checks) [.justification, .inactivity]
        state scored → OrbitHeadFit Config.mainnet scored pq prev.orbitCandidateCount.toNat
          (8192 * per.toNat) ∧ OrbitScaleFit scored pq 20512 ∧ BaseRewardRoom scored :=
  (scenarioNumbers_pqMainnetAt early last).scoredHead MainnetMember.mainnet spentLe holds within pq

/-- Mainnet `process_attesting_set_update` has room for three caps and one exit churn ceiling.

Only the rewarded prefix needs the open supply inputs; no successful complete epoch is assumed. -/
theorem ChainHolds.movedRoom_pqMainnet {last fork : Fork}
    {state moved : BeaconState Preset.mainnet fork}
    {startEpoch blocks scale count bound : Nat} {spent : ChainSpend} (early : startEpoch ≤ 2 ^ 40)
    (spentLe : spent ≤ BlockStep.pqMainnet.allowance)
    (holds : ChainHolds Config.mainnet ((RunStart.mainnet startEpoch).spend spent)
      ((BlockStep.pqMainnetAt last).spend spent) (2 ^ 57) startEpoch blocks state)
    (within : (getCurrentEpoch state).toNat ≤ startEpoch + 1894) (pq : .pq ≤ fork)
    (inputs : PqEpochSupplyInputs Config.mainnet checks (2 ^ 57)
      ((BlockStep.pqMainnetAt last).spend spent).epochOrbit state pq scale count bound)
    (computed : EpochTrace.run (EpochStage.action Config.mainnet checks)
      (readyStages ++ [.syncCommittees, .proposerLookahead]) state = .ok moved) :
    3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat + exitChurnCeiling Config.mainnet moved <
      2 ^ 64 :=
  (scenarioNumbers_pqMainnetAt early last).movedRoom MainnetMember.mainnet spentLe holds within pq
    inputs computed

/-- For a chain already at Izar, the scenario gives slot advancement through `startEpoch + 1894`.

This includes the block history and the final advance together.

The legacy 6,500-epoch theorem misses normal Izar histories.

That is because its zero allowance fails at populated Izar epoch ends.

`Config.mainnet` has no Izar date.

So neither theorem covers a run from genesis through the upgrade.

Three limits keep many mainnet windows out.

The mainnet figures were read on 2026-12-24, at epoch 498162.

- A block deposits at most 10,000 ETH, and all blocks of the chain at most 1,000,000 ETH.
  Since May 2025, 321 mainnet blocks deposited more than 10,000 ETH, up to 163,200 ETH.
  They fall in 52 of 72 windows of 1,894 epochs, and 7 windows pass the total.
- The starting allowance for balances and pending deposits is 36 million ETH.
  Mainnet held 44,881,456 ETH.
  Setting `startEpoch` 633 epochs before the start state suffices for this bound.
  That leaves at least 1,261 epochs under this limit alone.
- An inactivity score is at most 4 for each epoch from `startEpoch` to the start state.
  A validator that exits during a leak can keep its score, so a past leak can cost epochs.
  Two weeks without finality are 3,150 epochs, more than the theorem covers.

A chain outside these limits can still advance. The theorem then says nothing about it.

The chain's blocks charge the orbit within `orbitFloorBound` at the 8192 ETH cap.

`PqBlockCharge.of_floor` gives that under the scenario assumption `TotalActiveFloor`.

The step is that of the last block's fork, so before Izar it keeps the smaller whistle bound.

At a PQ epoch end the cached floor and the previous flag allowance supply `PqEpochsOpen`. -/
theorem processSlotsAcross_exists_ok_of_chain_pqMainnet {startEpoch blocks count : Nat}
    {spent : ChainSpend}
    {forked reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    (early : startEpoch ≤ 2 ^ 40)
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch)
      (BlockStep.pqMainnetAt reached.fork) (2 ^ 57) startEpoch blocks forked.state)
    (chain : ScenarioChain checks forked count spent reached)
    (spentLe : spent ≤ BlockStep.pqMainnet.allowance)
    (later : reached.state.slot < slot)
    -- The advance ends at most 1894 epochs past the first epoch of the chain.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 1894)
    (ends : ScenarioEnds checks reached (slot.toNat - reached.state.slot.toNat))
    (draws : DrawsEnd Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    (sized : StatesSized Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    -- An advance that starts before Altair ends within the epoch limit before Altair.
    (limit : EpochLimitBeforeAltair reached (slot.toNat - reached.state.slot.toNat)) :
    -- The advance from the state reached succeeds with a forked state `after`.
    ∃ after, processSlotsAcross Config.mainnet checks reached slot = .ok after ∧
      -- It keeps the facts, with its blocks counted and the spent part moved into the start.
      ChainHolds Config.mainnet
        ((RunStart.mainnet startEpoch).spend spent)
        ((BlockStep.pqMainnetAt reached.fork).spend spent) (2 ^ 57) startEpoch (blocks + count)
        after.state :=
  processSlotsAcross_exists_ok_of_scenario (scenarioNumbers_pqMainnetAt early reached.fork) holds
    chain.within spentLe later within ends draws sized limit

/-- After a chain of blocks within the mainnet limits, the advance from the Altair witness succeeds.
-/
theorem processSlotsAcross_exists_ok_of_chain_altairWitnessState
    -- The blocks of the chain, what they spend, the state they reach and the slot to reach.
    {count : Nat}
    {spent : ChainSpend} {reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    -- A chain of `count` blocks within the mainnet limits takes the witness to `reached`.
    (reaches : ChainReaches Config.mainnet checks BlockLimits.mainnet (2 ^ 57) 0 0
      ⟨.altair, altairWitnessState⟩ count spent reached)
    -- The blocks of the chain spend at most the mainnet allowance.
    (spentLe : spent ≤ BlockStep.mainnet.allowance)
    -- The slot is after the slot of the state reached.
    (later : reached.state.slot < slot)
    -- The advance ends at most 6500 epochs past the epoch 74240 of the witness.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ 74240 + 6500)
    -- At the end of each epoch of the advance, the signers hold at most the active balance.
    (signers : SignersAtEnds Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    -- The draws of the advance end.
    (draws : DrawsEnd Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    -- The states of the advance are sized.
    (sized : StatesSized Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    -- An advance that starts before Altair ends within the epoch limit before Altair.
    (limit : EpochLimitBeforeAltair reached (slot.toNat - reached.state.slot.toNat))
    (beforePq : EpochsBeforePq Config.mainnet checks reached
      (slot.toNat - reached.state.slot.toNat)) :
    -- The advance from the state reached succeeds with a forked state `after`.
    ∃ after, processSlotsAcross Config.mainnet checks reached slot = .ok after ∧
      -- It keeps the facts of a chain from epoch 74240, with `count` blocks and their spend moved.
      ChainHolds Config.mainnet ((RunStart.mainnet 74240).spend spent)
        ((BlockStep.mainnetAt reached.fork).spend spent) (2 ^ 57) 74240 count after.state := by
  have result := processSlotsAcross_exists_ok_of_chain_mainnet (by decide)
    (runHolds_altairWitnessState.toChainHolds_step (step := BlockStep.mainnetAt reached.fork)
      altairWitness_effective) reaches spentLe
    later within signers draws sized limit beforePq
  rwa [Nat.zero_add] at result

end EthLib.Consensus
