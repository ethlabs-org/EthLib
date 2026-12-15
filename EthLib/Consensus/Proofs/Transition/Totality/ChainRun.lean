module

public import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.Slot
public import EthLib.Consensus.Proofs.Transition.Totality.AltairWitness
public import EthLib.Consensus.Proofs.Transition.Totality.ChainBlock
public import EthLib.Consensus.Proofs.Transition.Totality.RunHypotheses

/-!
# Proofs: every slot advance after a chain of bounded blocks succeeds

A chain starts from a state that keeps the facts of a chain.

Each of its blocks stays within the limits, and the transition accepts it.

Each block keeps the facts, with one more block in the count.

So the state at the end of the chain keeps them.

From that state, every slot advance within the epochs of the chain succeeds.

At the end of each epoch on the way, the signers must hold at most the active balance.

The draws must end, and a run before Altair must end within the epoch limit.

On mainnet, the step covers the limits for 6500 epochs at a budget of `2^57` Gwei.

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

From PQ each block's orbit charge is within `orbit` (`PqBlockCharge`). -/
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
      (computed :
        stateTransitionAcross config checks engine reached signed validateResult = .ok after) :
      ChainReaches config checks limits budget orbit epochOrbit forked (count + 1)
        (spent + blockSpend signed.message.body)
        ⟨fork, after⟩

/-- A chain of blocks keeps the facts of a chain, with its blocks counted.

What its blocks spend is within the allowance, and moves from the allowance into the start.

The step covers the limits, and the last slot of the chain is within its epochs.

The least inclusion delay and the withdrawal delay are positive.

The increment is at most the least balance to activate. -/
theorem ChainHolds.of_chainReaches {start : RunStart} {step : BlockStep} {limits : BlockLimits}
    {budget epochs lastEpoch startEpoch blocks count : Nat} {spent : ChainSpend}
    {forked reached : ForkedBeaconState preset}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch)
    (covers : ∀ fork, fork ≤ reached.fork → step.Covers preset limits start budget epochs fork)
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- Only a chain that reaches PQ needs the delays of the upgrade to PQ to fit.
    (delays : .pq ≤ reached.fork → config.UpgradeDelayFits)
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (reaches : ChainReaches config checks limits budget orbit epochOrbit forked count spent reached)
    (spentLe : spent ≤ step.allowance)
    (within : reached.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- The orbit bound of the chain's blocks is within that of the step.
    --
    -- So is the epoch orbit term of its epoch ends.
    (orbitLe : orbit ≤ step.orbit) (epochOrbitLe : epochOrbit ≤ step.epochOrbit) :
    ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch
      (blocks + count) reached.state := by
  induction reaches with
  | start =>
    rw [RunStart.spend_zero, BlockStep.spend_zero]
    exact holds
  | @block count prior reached fork engine signed validateResult after _ bounded signers
      pqOpen orbitCharge computed priorHolds =>
    obtain ⟨later, afterSlot⟩ := stateTransitionAcross_slot computed
    have blockWithin :
        signed.message.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs := by
      rw [← afterSlot]
      exact within
    obtain ⟨depositsLe, loadLe⟩ := spentLe
    simp only [ChainSpend.add_deposits, ChainSpend.add_load] at depositsLe loadLe
    have priorLe : prior ≤ step.allowance := ⟨by omega, by omega⟩
    -- The block spends at most what the blocks before it left of the allowance.
    have blockLe : blockSpend signed.message.body ≤ (step.spend prior).allowance := by
      simp only [BlockStep.spend, ChainSpend.le_def, ChainSpend.sub_deposits, ChainSpend.sub_load]
      omega
    have next := ChainHolds.of_stateTransitionAcross (conditions.spend priorLe) fits
      ((covers fork (Nat.le_refl _)).spend priorLe) inclusion withdrawable activationIncrement
      delays
      (priorHolds (fun f le => covers f (Nat.le_trans le
        (fork_le_of_chainSteps (stateTransitionAcross_chainSteps computed))))
        (fun pq => delays (Nat.le_trans pq
          (fork_le_of_chainSteps (stateTransitionAcross_chainSteps computed)))) priorLe
        ((Nat.div_le_div_right later.le).trans blockWithin))
      (fun pq => ⟨fun advanced ok => ((orbitCharge pq).1 advanced ok).trans orbitLe,
        ((orbitCharge pq).2).trans orbitLe⟩)
      bounded blockLe blockWithin signers (pqOpen.mono epochOrbitLe) computed
    rw [RunStart.spend_spend, BlockStep.spend_spend] at next
    rw [← Nat.add_assoc]
    exact next

/-! ## The slots after the chain -/

/-- A run of slots from a state of a chain succeeds and keeps the facts of the chain.

The epoch of its last slot is at most the first epoch of the chain plus the number of epochs.

It takes the hypotheses on the signers, the draws, the sizes and the epoch limit. -/
private theorem advanceSlotsAcross_chain
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {step : BlockStep} {budget epochs lastEpoch startEpoch blocks : Nat}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch) (delays : config.UpgradeDelayFits) :
    ∀ (count : Nat) {forked : ForkedBeaconState preset},
      ChainHolds config start step budget startEpoch blocks forked.state →
      (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs →
      SignersAtEnds config checks forked count →
      DrawsEnd config checks forked count → StatesSized config checks forked count →
      EpochLimitBeforeAltair forked count → PqUpgradesOk config checks forked count →
      PqEpochsOpen config checks start step budget epochs forked count →
      ∃ after, advanceSlotsAcross config checks count forked = .ok after ∧
        ChainHolds config start step budget startEpoch blocks after.state :=
  fun count _ holds within signers draws sized limit pqOk pqEpochs =>
  advanceSlotsAcross_of_step
    (Holds := fun f => ChainHolds config start step budget startEpoch blocks f.state)
    (Ahead := fun f =>
      ((f.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot f.state = .ok cached → f.fork < .pq → SignersWithinActive cached) ∧
      ((f.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot f.state = .ok cached → EpochDrawsEnd config checks cached) ∧
      (∀ advanced, advanceSlot config checks f.state = .ok advanced →
        ∀ upgrading, UpgradesPass config checks ⟨f.fork, advanced⟩ upgrading →
          upgradeDue config upgrading = true → upgrading.fork ≠ .hegota →
            UpgradeDrawsEnd upgrading) ∧
      (.glamsterdam ≤ f.fork → Serialization.Ssz.SszType.Sized f.state) ∧
      PqUpgradeOkAt config checks f ∧
      ((f.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot f.state = .ok cached → ∀ pq : .pq ≤ f.fork,
          PqEpochOpenAt config checks start step budget epochs cached pq))
    (fun {forked} holds stepWithin ahead stepLimit => by
      obtain ⟨stepSigners, stepDraws, stepUpgradeDraws, stepSized, stepPqOk, stepPq⟩ := ahead
      obtain ⟨next, nextOk⟩ := ChainHolds.advanceSlotAcross_exists_ok conditions fits holds
        stepSized stepWithin stepSigners stepPq stepDraws
        stepUpgradeDraws stepPqOk stepLimit
      exact ⟨next, nextOk, ChainHolds.of_advanceSlotAcross conditions fits holds stepWithin
        stepSigners (fun boundary cached cachedOk pq =>
          (stepPq boundary cached cachedOk pq).supplyOpen)
        (fun _ => delays) nextOk⟩)
    count holds within (fun steps below reached reachedOk =>
      ⟨signers steps below reached reachedOk, (draws steps below reached reachedOk).1,
        (draws steps below reached reachedOk).2, sized steps below reached reachedOk,
        pqOk steps below reached reachedOk,
        pqEpochs steps below reached reachedOk⟩) limit

/-- Every slot advance within the epochs of a chain succeeds, from a state of the chain.

It keeps the facts of the chain, with the same count of blocks.

At the end of each epoch on the way, the signers hold at most the active balance.

The draws end, the states on the way are sized, and before Altair the advance ends in time. -/
theorem ChainHolds.processSlotsAcross_exists_ok
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {step : BlockStep} {budget epochs lastEpoch startEpoch blocks : Nat}
    {forked : ForkedBeaconState preset} {slot : Slot}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch) (delays : config.UpgradeDelayFits)
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (later : forked.state.slot < slot)
    (within : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    (signers : SignersAtEnds config checks forked (slot.toNat - forked.state.slot.toNat))
    (draws : DrawsEnd config checks forked (slot.toNat - forked.state.slot.toNat))
    (sized : StatesSized config checks forked (slot.toNat - forked.state.slot.toNat))
    (limit : EpochLimitBeforeAltair forked (slot.toNat - forked.state.slot.toNat))
    -- Each due upgrade to PQ succeeds in the context of the run:
    --
    -- `PqUpgradesTotal.toOk` or `PqUpgradesOk.of_draws` gives it.
    (pqOk : PqUpgradesOk config checks forked (slot.toNat - forked.state.slot.toNat))
    -- From PQ, each epoch end meets its open inputs and the open PQ run supply bound.
    (pqEpochs : PqEpochsOpen config checks start step budget epochs forked
      (slot.toNat - forked.state.slot.toNat)) :
    ∃ after, processSlotsAcross config checks forked slot = .ok after ∧
      ChainHolds config start step budget startEpoch blocks after.state := by
  have ahead := UInt64.lt_iff_toNat_lt.mp later
  obtain ⟨after, afterOk, afterHolds⟩ := advanceSlotsAcross_chain conditions fits delays
    (slot.toNat - forked.state.slot.toNat) holds (by rwa [Nat.add_sub_cancel' ahead.le])
    signers draws sized limit pqOk pqEpochs
  refine ⟨after, ?_, afterHolds⟩
  have ensured : ensure (forked.state.slot < slot)
      (TransitionError.slotNotAfter slot forked.state.slot) = .ok () := ensure_ok_iff.mpr later
  simp only [processSlotsAcross, ensured, bind, Except.bind]
  exact afterOk

/-- After a chain of bounded blocks, every slot advance within its epochs succeeds.

The chain starts from a state that keeps the facts of a chain.

What its blocks spend is within the allowance.

The state that the advance returns keeps the facts of the chain, with its blocks counted.

What the blocks spent moves there from the allowance into the start. -/
theorem processSlotsAcross_exists_ok_of_chain
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {step : BlockStep} {limits : BlockLimits}
    {budget epochs lastEpoch startEpoch blocks count : Nat} {spent : ChainSpend}
    {forked reached : ForkedBeaconState preset} {slot : Slot}
    -- The conditions of the chain hold, and the step covers the limits.
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch)
    (covers : ∀ fork, fork ≤ reached.fork → step.Covers preset limits start budget epochs fork)
    -- The least inclusion delay and the withdrawal delay are positive.
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    (withdrawable : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The increment is at most the least balance to activate.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    (delays : config.UpgradeDelayFits)
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (reaches : ChainReaches config checks limits budget orbit epochOrbit forked count spent reached)
    -- The blocks of the chain spend at most the allowance.
    (spentLe : spent ≤ step.allowance)
    (later : reached.state.slot < slot)
    (within : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- At the end of each epoch of the advance, the signers hold at most the active balance.
    (signers : SignersAtEnds config checks reached (slot.toNat - reached.state.slot.toNat))
    -- The draws end, and before Altair the advance ends within the epoch limit.
    (draws : DrawsEnd config checks reached (slot.toNat - reached.state.slot.toNat))
    -- The states of the advance are sized.
    (sized : StatesSized config checks reached (slot.toNat - reached.state.slot.toNat))
    (limit : EpochLimitBeforeAltair reached (slot.toNat - reached.state.slot.toNat))
    -- Each due upgrade to PQ succeeds in the context of the run:
    --
    -- `PqUpgradesTotal.toOk` or `PqUpgradesOk.of_draws` gives it.
    (pqOk : PqUpgradesOk config checks reached (slot.toNat - reached.state.slot.toNat))
    -- From PQ, each epoch end meets its open inputs and the open PQ run supply bound.
    --
    -- From PQ that holds at the start and the step after the chain's spend.
    (pqEpochs : PqEpochsOpen config checks (start.spend spent) (step.spend spent) budget epochs
      reached (slot.toNat - reached.state.slot.toNat))
    -- The orbit bound of the chain's blocks is within that of the step.
    --
    -- So is the epoch orbit term of its epoch ends.
    (orbitLe : orbit ≤ step.orbit) (epochOrbitLe : epochOrbit ≤ step.epochOrbit) :
    ∃ after, processSlotsAcross config checks reached slot = .ok after ∧
      ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch
        (blocks + count) after.state := by
  have reachedWithin :
      reached.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs :=
    (Nat.div_le_div_right (UInt64.lt_iff_toNat_lt.mp later).le).trans within
  exact ChainHolds.processSlotsAcross_exists_ok (conditions.spend spentLe) fits delays
    (ChainHolds.of_chainReaches conditions fits covers inclusion withdrawable activationIncrement
      (fun _ => delays) holds reaches spentLe reachedWithin orbitLe epochOrbitLe) later within
      signers draws sized limit pqOk pqEpochs

/-! ## Mainnet -/

/-- Limits on a block body on mainnet.

Before Gloas, the body types bound the count of deposits, the load and the withdrawal requests.

The protocol does not cap the Gwei of the deposits, and it allows far more slashed validators. -/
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

It raises the load by at most `2^14`, and carries at most 16 withdrawal requests. -/
theorem blockLimits_mainnet_of_body {fork : Fork} (before : fork < .glamsterdam)
    (body : BeaconBlockBody Preset.mainnet fork) :
    blockDepositCount body ≤ BlockLimits.mainnet.joins ∧
      blockLoadBound body ≤ BlockLimits.mainnet.load ∧
      (blockWithdrawalRequests body).length ≤ BlockLimits.mainnet.withdrawals := by
  have gloas : ¬ .glamsterdam ≤ fork := Nat.not_le.mpr before
  have deposits : blockDepositCount body ≤ 16 := by
    have bound := (body.deposits (Nat.lt_trans before (by decide))).bound
    have limit : Preset.mainnet.MAX_DEPOSITS.toNat = 16 := by decide
    simpa [blockDepositCount, before, gloas, limit] using bound
  have requests : blockRequestCount body ≤ 2 ^ 13 + 2 := by
    unfold blockRequestCount
    split
    · rename_i electra
      have d := (body.executionRequests electra).deposits.bound before
      have c := (body.executionRequests electra).consolidations.bound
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
      have w := (body.executionRequests ⟨electra, Nat.lt_of_not_le gloas⟩).withdrawals.bound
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
  ⟨deposits, limits.1, limits.2.1, slashings, limits.2.2⟩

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
    -- The slashed balances rise by at most 400 million ETH.
    whistle := 778 * 10 ^ 12, slashed := 4 * 10 ^ 17,
    allowance := ⟨10 ^ 15, 2 ^ 23⟩,
    reserve := ⟨10 ^ 13, 2 ^ 14⟩ }

/-- A chain with PQ blocks uses one larger cap and one departure allowance.

From PQ each epoch may issue the orbit up to `orbit` Gwei beyond the budget's issuance.

With `orbit = 0`, the default, no epoch of the chain pays the orbit. -/
def BlockStep.mainnetAt (last : Fork) (orbit : Nat := 0) : BlockStep :=
  if .pq ≤ last then
    { mainnet with
      rewards := 6074254013
      departures := 43530982925533184
      cap := 76029 * 10 ^ 9
      epochOrbit := orbit }
  else { mainnet with epochOrbit := orbit }

/-- Before PQ, the 6500-epoch conclusion uses the original step. -/
@[simp] theorem BlockStep.mainnetAt_of_lt_pq {last : Fork} (before : last < .pq) :
    mainnetAt last = mainnet := by
  unfold mainnetAt
  split
  · rename_i late
    exact absurd late (Nat.not_le_of_lt before)
  · rfl

/-- The mainnet step allows the orbit it is given in each epoch. -/
@[simp] theorem BlockStep.mainnetAt_epochOrbit (last : Fork) (orbit : Nat) :
    (mainnetAt last orbit).epochOrbit = orbit := by
  unfold mainnetAt
  split <;> rfl

/-- On mainnet the step covers the limits, at a budget of `2^57` Gwei and over 6500 epochs. -/
theorem blockStep_covers_mainnet (startEpoch : Nat) {last fork : Fork} (le : fork ≤ last)
    (orbit : Nat := 0) (orbitLe : orbit ≤ 10 ^ 12 := by decide) :
    (BlockStep.mainnetAt last orbit).Covers Preset.mainnet BlockLimits.mainnet
      (RunStart.mainnet startEpoch) (2 ^ 57) 6500 fork := by
  have largest : Preset.mainnet.largestEffectiveBalance = 2048 * 10 ^ 9 := by decide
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
      (if .pq ≤ fork then 518120192 else 499615900) := by
    unfold Preset.departureReward Preset.departureWeight
    rw [largest, increment, perIncrement]
    cases fork <;> decide
  have blocks : Preset.mainnet.chainBlocks 6500 = 208032 := by decide
  unfold BlockStep.mainnetAt
  split <;> rename_i late
  all_goals
    refine ⟨by dsimp only [BlockStep.mainnet]; decide, by dsimp only [BlockStep.mainnet]; decide,
      fun f => by cases f <;> decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [RunStart.potentialTop, BlockLimits.mainnet, BlockStep.mainnet,
      RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks,
      RunStart.mainnet,
      ChainSpend.add_load, blocks, issuance, largest, cap, sync, attestation, departure, weight,
      increment]; first | omega | (split <;> first | decide | exact False.elim (late (Nat.le_trans
        ‹Fork.pq ≤ fork› le)))

/-- On mainnet the conditions of a chain hold for 6500 epochs, from any epoch up to `2^40`.

They read the mainnet start and step, and a budget of `2^57` Gwei. -/
theorem chainConditions_mainnet {startEpoch : Nat} (early : startEpoch ≤ 2 ^ 40) (last : Fork)
    (orbit : Nat := 0) (orbitLe : orbit ≤ 10 ^ 12 := by decide) :
    ChainConditions Preset.mainnet Config.mainnet (RunStart.mainnet startEpoch)
      (BlockStep.mainnetAt last orbit) (2 ^ 57) 6500 (startEpoch + 6500) := by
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
  have factor : Preset.mainnet.BASE_REWARD_FACTOR.toNat = 64 := by decide
  have quotient : Preset.mainnet.HYSTERESIS_QUOTIENT.toNat = 4 := by decide
  have downward : Preset.mainnet.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat = 1 := by decide
  have top : RunStart.chainTop (RunStart.mainnet startEpoch) Preset.mainnet
      (BlockStep.mainnetAt last orbit) 6500 =
      { RunStart.mainnet startEpoch with
        supply := 36 * 10 ^ 15 + 208032 * 10 ^ 9 + (6500 + 1 + 1) *
          ((if .pq ≤ last then 6074254013 else 6 * 10 ^ 9) + orbit) +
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
  refine ⟨?_, ?_, consolidationFits_mainnet startEpoch, ?_⟩
  · rw [top]
    clear top
    refine { run with
      effectiveStart := ?_
      supplyRatio := ?_
      supplyRoom := ?_
      horizon := ?_
      pqCeiling := ?_
      orbitLoad := ?_
      pqSupplyRoom := ?_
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
    · simp only [Preset.epochIssuanceBeforeAltair, root, factor, quotient, downward]
      split <;> omega
    · simp only [Preset.epochIssuanceBeforeAltair, Preset.epochIssuance, root, factor]
      split <;> omega
    · intro f
      have horizon := run.horizon f
      simp only [RunStart.mainnet] at horizon ⊢
      omega
    · -- The load at the top of the chain, 21,004,288, gives the orbit scale 10,256.
      have scale : ∀ s : RunStart, s.load = 2 ^ 22 + 2 * (2 ^ 23 + 2 ^ 14) →
          s.orbitScale Config.mainnet = 10256 := by
        intro s load
        simp only [RunStart.orbitScale, load]
        decide
      have incRoot : (Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
        (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
      rw [scale _ rfl, Preset.rewardsCeilingPq_of_le _ (by decide)]
      simp only [Preset.baseRewardCeiling, incRoot]
      decide
    · dsimp only
      decide
    · simp only [Preset.epochIssuanceBeforeAltair, root, factor]
      split <;> omega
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
  · rw [top]
    simp only [Preset.epochIssuanceBeforeAltair, root, factor, BlockStep.mainnetAt,
      BlockStep.mainnet]
    split <;> (dsimp only; omega)

/-- On mainnet, after a chain of blocks within the mainnet limits, the advance succeeds.

The chain starts from a state that keeps the facts of a chain, with the mainnet start and step.

The budget of effective balances is `2^57` Gwei.

From PQ each epoch may issue the orbit up to `orbit` Gwei beyond the budget's issuance.

The allowance is at most 1000 ETH.

It takes the hypotheses of the general theorem: signers, draws, sizes and the epoch limit.

From PQ it also takes the supply premise at each epoch end, at the orbit scale 10,256.

It also takes the availability of the draws there. -/
theorem processSlotsAcross_exists_ok_of_chain_mainnet {startEpoch blocks count orbit : Nat}
    {spent : ChainSpend}
    {forked reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    -- The first epoch of the chain is at most `2^40`.
    (early : startEpoch ≤ 2 ^ 40)
    -- The orbit's allowance in each epoch is at most 1000 ETH.
    (orbitLe : orbit ≤ 10 ^ 12)
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch)
      (BlockStep.mainnetAt reached.fork orbit) (2 ^ 57) startEpoch blocks forked.state)
    (reaches : ChainReaches Config.mainnet checks BlockLimits.mainnet (2 ^ 57) 0 0 forked count
      spent reached)
    -- The blocks of the chain spend at most the mainnet allowance.
    (spentLe : spent ≤ BlockStep.mainnet.allowance)
    (later : reached.state.slot < slot)
    -- The advance ends at most 6500 epochs past the first epoch of the chain.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 6500)
    (signers : SignersAtEnds Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    -- The draws end on lists with entries, and from PQ they have entries.
    (draws : DrawsEndOfCandidates Config.mainnet checks reached
      (slot.toNat - reached.state.slot.toNat))
    (available : DrawsAvailableAtEnds Config.mainnet checks reached
      (slot.toNat - reached.state.slot.toNat))
    (sized : StatesSized Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    (limit : EpochLimitBeforeAltair reached (slot.toNat - reached.state.slot.toNat))
    -- From PQ, each epoch end meets the supply premise at the chain's orbit scale.
    (supply : PqEpochsSupply Config.mainnet checks (2 ^ 57) orbit 10256 reached
      (slot.toNat - reached.state.slot.toNat)) :
    ∃ after, processSlotsAcross Config.mainnet checks reached slot = .ok after ∧
      ChainHolds Config.mainnet
        ((RunStart.mainnet startEpoch).spend spent)
        ((BlockStep.mainnetAt reached.fork orbit).spend spent) (2 ^ 57) startEpoch (blocks + count)
        after.state := by
  have conditions := chainConditions_mainnet early reached.fork orbit orbitLe
  have spentAt : spent ≤ (BlockStep.mainnetAt reached.fork orbit).allowance := by
    unfold BlockStep.mainnetAt; split <;> exact spentLe
  have lt := UInt64.lt_iff_toNat_lt.mp later
  have reachedWithin :
      reached.state.slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 6500 :=
    (Nat.div_le_div_right lt.le).trans within
  -- The chain reaches its last state with its facts, from which each epoch end has its inputs.
  have reachedHolds := ChainHolds.of_chainReaches conditions (Nat.le_refl _)
    (fun _ le => blockStep_covers_mainnet startEpoch le orbit orbitLe) (by decide) (by decide)
    (by decide) (fun _ => Config.upgradeDelayFits_mainnet) holds reaches spentAt reachedWithin
    (Nat.zero_le _) (Nat.zero_le _)
  -- The top of the chain has the load 21,004,288, so the orbit scale is 10,256.
  have scale : (((RunStart.mainnet startEpoch).spend spent).chainTop Preset.mainnet
      ((BlockStep.mainnetAt reached.fork orbit).spend spent) 6500).orbitScale Config.mainnet =
      10256 := by
    rw [RunStart.chainTop_spend _ _ _ _ spentAt]
    simp only [RunStart.orbitScale, RunStart.chainTop, RunStart.spend, RunStart.afterChain,
      RunStart.afterBlocks, RunStart.mainnet, BlockStep.mainnetAt, BlockStep.mainnet,
      ChainSpend.add_load]
    split <;> (dsimp only; decide)
  exact processSlotsAcross_exists_ok_of_chain conditions (Nat.le_refl _)
    (fun _ le => blockStep_covers_mainnet startEpoch le orbit orbitLe) (by decide) (by decide)
    (by decide) Config.upgradeDelayFits_mainnet holds reaches spentAt later
    within signers (DrawsEnd.of_available draws available) sized limit
    (PqUpgradesOk.mainnet checks reached _)
    (PqEpochsOpen.of_run (conditions.spend spentAt) (Nat.le_refl _) Config.upgradeDelayFits_mainnet
      reachedHolds (by rwa [Nat.add_sub_cancel' lt.le]) signers (by
        rw [scale, show ((BlockStep.mainnetAt reached.fork orbit).spend spent).epochOrbit = orbit
          from BlockStep.mainnetAt_epochOrbit _ _]
        exact supply))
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

/-- The step of a block on a mainnet chain with PQ blocks, at a budget of `2^57` Gwei.

Under `TotalActiveFloor`, the block orbit weight is at most 348307515637760 Gwei.

The epoch orbit allowance at flag weight 56 is 10891518894144 Gwei.

The whistle and slashed bounds cover the top of the potential over 1894 epochs. -/
def BlockStep.pqMainnet : BlockStep :=
  { supply := 10 ^ 9, effective := 16 * 32 * 10 ^ 9, ceiling := 2 ^ 32,
    rewards := 3116 * 10 ^ 9, epochOrbit := 10891518894144, departures := 43530983 * 10 ^ 9,
    cap := 76029 * 10 ^ 9,
    orbit := 348307515637760,
    whistle := 791 * 10 ^ 12, slashed := 41 * 10 ^ 16,
    allowance := ⟨10 ^ 15, 2 ^ 23⟩,
    reserve := ⟨10 ^ 13, 2 ^ 14⟩ }

/-- On mainnet the PQ step covers the limits, at a budget of `2^57` Gwei and over 1894 epochs. -/
theorem blockStep_covers_pqMainnet (startEpoch : Nat) (fork : Fork) :
    BlockStep.pqMainnet.Covers Preset.mainnet BlockLimits.mainnet (RunStart.mainnet startEpoch)
      (2 ^ 57) 1894 fork := by
  have largest : Preset.mainnet.largestEffectiveBalance = 2048 * 10 ^ 9 := by decide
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
      (if .pq ≤ fork then 518120192 else 499615900) := by
    unfold Preset.departureReward Preset.departureWeight
    rw [largest, increment, perIncrement]
    cases fork <;> decide
  have blocks : Preset.mainnet.chainBlocks 1894 = 60640 := by decide
  refine ⟨by decide, by decide, fun fork => by cases fork <;> decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · simp only [RunStart.potentialTop, BlockLimits.mainnet, BlockStep.pqMainnet, RunStart.mainnet,
      blocks, issuance, largest]
    omega
  · simp only [RunStart.potentialTop, BlockLimits.mainnet, BlockStep.pqMainnet, RunStart.mainnet,
      blocks, issuance, largest]
    omega
  · simp only [BlockLimits.mainnet, BlockStep.pqMainnet, cap]
    omega
  · simp only [BlockStep.pqMainnet, sync]
    omega
  · simp only [BlockStep.pqMainnet, attestation]
    split <;> decide
  · simp only [BlockStep.pqMainnet, RunStart.chainTop, RunStart.spend, RunStart.afterChain,
      RunStart.afterBlocks, RunStart.mainnet, ChainSpend.add_load, departure]
    split <;> decide
  · simp only [BlockStep.pqMainnet, weight]
    split <;> decide
  · simp only [BlockLimits.mainnet, BlockStep.pqMainnet, RunStart.chainTop, RunStart.spend,
      RunStart.afterChain, RunStart.afterBlocks, RunStart.mainnet, ChainSpend.add_load,
      increment, largest]
    omega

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
          791 * 10 ^ 12 + (10 ^ 15 + 10 ^ 13)
        effective := 36 * 10 ^ 15 + 60640 * (16 * 32 * 10 ^ 9)
        load := 2 ^ 22 + 2 * (2 ^ 23 + 2 ^ 14)
        ceiling := startEpoch + 2 ^ 20 + 60640 * 2 ^ 32
        slashed := 36 * 10 ^ 15 + 41 * 10 ^ 16 } := by
    have blocks : Preset.mainnet.chainBlocks 1894 = 60640 := by decide
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks,
      RunStart.mainnet, BlockStep.pqMainnet, ChainSpend.add_deposits, ChainSpend.add_load, blocks]
  refine ⟨?_, ?_, consolidationFits_mainnet startEpoch, ?_⟩
  · rw [top]
    clear top
    refine { run with
      effectiveStart := ?_
      supplyRatio := ?_
      supplyRoom := ?_
      horizon := ?_
      pqCeiling := ?_
      orbitLoad := ?_
      pqSupplyRoom := ?_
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
    · intro f
      have horizon := run.horizon f
      simp only [RunStart.mainnet] at horizon ⊢
      omega
    · -- The load at the top of the chain, 21,004,288, gives the orbit scale 10,256.
      have scale : ∀ s : RunStart, s.load = 2 ^ 22 + 2 * (2 ^ 23 + 2 ^ 14) →
          s.orbitScale Config.mainnet = 10256 := by
        intro s load
        simp only [RunStart.orbitScale, load]
        decide
      have incRoot : (Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
        (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
      rw [scale _ rfl, Preset.rewardsCeilingPq_of_le _ (by decide)]
      simp only [Preset.baseRewardCeiling, incRoot]
      decide
    · dsimp only
      decide
    · simp only [Preset.epochIssuanceBeforeAltair, root]
      decide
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
  · rw [top]
    simp only [Preset.epochIssuanceBeforeAltair, root, BlockStep.pqMainnet]
    decide

/-- PQ `get_base_reward_per_increment` reads all active stake, including stake outside the set.

At weight 56 the count estimate is at most 2,721,152,465,920 Gwei. -/
theorem epochOrbitFits_of_floor_pqMainnet {fork : Fork} {state : BeaconState Preset.mainnet fork}
    (pq : .pq ≤ fork) (floor : TotalActiveFloor Config.mainnet state)
    {prev : AttestingSet Preset.mainnet} {total per : Gwei}
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok prev)
    (rewardTotal : getBaseRewardTotal Config.mainnet state = .ok total)
    (perOk : getBaseRewardPerIncrement Preset.mainnet total = .ok per)
    (budgeted : total.toNat ≤ 2 ^ 57) :
    orbitIssuance prev.orbitCandidateCount.toNat (2048 * per.toNat) ≤ 2721152465920 := by
  have countFloor := floor pq _ (.inl rfl) _ _ read rewardTotal
  have product := count_mul_perIncrement_le (key := 64000000000) (by decide : 0 < 16000000000) countFloor
  have perValue := toNat_getBaseRewardPerIncrement perOk
  change per.toNat = 64000000000 / total.toNat.sqrt at perValue
  rw [← perValue] at product
  have root : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have rootLe := Nat.sqrt_le_sqrt budgeted
  rw [root] at rootLe
  have paired : prev.orbitCandidateCount.toNat * per.toNat ≤ 1518500260 := by omega
  -- The cap in increments is divisible by 64, so the count side loses no precision here.
  have scaled : 2048 * per.toNat * 56 / 64 = per.toNat * 1792 := by omega
  rw [orbitIssuance, scaled, ← Nat.mul_assoc]
  omega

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
  refine ⟨Nat.le_trans (by decide : 1894 ≤ 2250000) Preset.horizon_mainnet, ?_⟩
  have root : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  refine Nat.lt_of_le_of_lt (Preset.mainnet.rewardsCeiling_mono _
    (capMaxAt_le_electra CapOrder.mainnet)) ?_
  simp only [Preset.rewardsCeiling, Preset.baseRewardCeiling, root]
  decide

/-- At a budget of `2^57` Gwei, up to 144115188 units of orbit scale fit the ordinary ceiling.

The weighted base reward at the largest cap is at most 431075999744 Gwei. -/
theorem scaledRewardsFit_pqChainMainnet (fork : Fork) {scale : Nat}
    (room : scale ≤ Preset.mainnet.budgetIncrements (2 ^ 57)) :
    Preset.mainnet.baseRewardCeiling (capMaxAt Preset.mainnet fork).toNat * 26 < 2 ^ 38 * 64 ∧
    Preset.mainnet.rewardsCeilingPq (2 ^ 57) scale (capMaxAt Preset.mainnet fork).toNat < 2 ^ 64 := by
  refine ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Preset.mainnet.baseRewardCeiling_mono
    (capMaxAt_le_electra CapOrder.mainnet))) orbitDeltaFit_mainnet, ?_⟩
  rw [Preset.rewardsCeilingPq_of_le _ room]
  have root : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  apply Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.div_le_div_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 56 (Preset.mainnet.baseRewardCeiling_mono
      (capMaxAt_le_electra CapOrder.mainnet))))) _)
  simp only [Preset.baseRewardCeiling, root]
  decide

/-- Chain-top supply and the full epoch allowance fit at the 1894-epoch horizon. -/
theorem orbitRoom_pqChainMainnet (startEpoch : Nat) {spent : ChainSpend}
    (spentLe : spent ≤ BlockStep.pqMainnet.allowance) :
    (((RunStart.mainnet startEpoch).spend spent).chainTop Preset.mainnet
      (BlockStep.pqMainnet.spend spent) 1894).supply +
      1894 * Preset.mainnet.epochIssuanceBeforeAltair (2 ^ 57) +
      Preset.mainnet.epochIssuanceBeforeAltair (2 ^ 57) +
      (BlockStep.pqMainnet.spend spent).epochOrbit < 2 ^ 63 := by
  rw [RunStart.chainTop_spend _ _ _ _ spentLe]
  have top : ((RunStart.mainnet startEpoch).chainTop Preset.mainnet BlockStep.pqMainnet
      1894).supply = 108026907823297024 := by
    have blocks : Preset.mainnet.chainBlocks 1894 = 60640 := by decide
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks,
      RunStart.mainnet, BlockStep.pqMainnet, ChainSpend.add_deposits, blocks]
    decide
  have root : (2 ^ 57 : Nat).sqrt = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  rw [top, Preset.epochIssuanceBeforeAltair, root]
  change 108026907823297024 + 1894 * 24296004096 + 24296004096 + 10891518894144 < 2 ^ 63
  decide

/-- PQ `get_base_reward_per_increment` reads all active stake.
The scored state keeps the reward reads, so one pair of witnesses covers every successful trace.
At the top registry load of 21,004,288, the 2048-seat orbit needs scale at most 10,256. -/
theorem ChainHolds.scoredHead_pqMainnet {fork : Fork} {state : BeaconState Preset.mainnet fork}
    {startEpoch blocks : Nat} {spent : ChainSpend} (early : startEpoch ≤ 2 ^ 40)
    (spentLe : spent ≤ BlockStep.pqMainnet.allowance)
    (holds : ChainHolds Config.mainnet ((RunStart.mainnet startEpoch).spend spent)
      (BlockStep.pqMainnet.spend spent) (2 ^ 57) startEpoch blocks state)
    (within : (getCurrentEpoch state).toNat ≤ startEpoch + 1894) (pq : .pq ≤ fork) :
    ∃ prev total per, getAttestingSet state pq (getPreviousEpoch state) = .ok prev ∧
      getBaseRewardTotal Config.mainnet state = .ok total ∧
      getBaseRewardPerIncrement Preset.mainnet total = .ok per ∧
      ∀ scored, EpochTrace (EpochStage.action Config.mainnet checks) [.justification, .inactivity]
        state scored → OrbitHeadFit Config.mainnet scored pq prev.orbitCandidateCount.toNat
          (2048 * per.toNat) ∧ OrbitScaleFit scored pq 10256 ∧ BaseRewardRoom scored := by
  have size := holds.bounded.size_le
  change state.validators.data.size ≤ 4194304 + 2 * spent.load at size
  have load := spentLe.2
  change spent.load ≤ 8388608 at load
  have registry : state.RegistryWithinLimit := by
    change state.validators.data.size ≤ 1099511627776
    omega
  have effective := holds.bounded.effective_le
    (holds.run ((chainConditions_pqMainnet early).spend spentLe) within) (by omega)
  have room : BaseRewardRoom state := by
    unfold BaseRewardRoom
    have := stakeEffectiveSum_le (state := state) (getCurrentEpoch state)
    change max 1000000000 _ < 2 ^ 64
    omega
  obtain ⟨total, totalOk, low, -⟩ := getTotalActiveStake_exists_ok registry (by omega)
  obtain ⟨per, perOk, perLe⟩ := getBaseRewardPerIncrement_le (preset := Preset.mainnet)
    (by decide) (by decide) low
  obtain ⟨prev, prevOk⟩ := holds.ring.held_previous pq
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  refine ⟨prev, total, per, prevOk, by simpa only [getBaseRewardTotal, pq, ↓reduceIte] using totalOk,
    perOk, ?_⟩
  intro scored trace
  cases trace
  rename_i justified justOk rest
  cases rest
  rename_i inactive inactiveOk tail
  cases tail
  have frame1 := processJustificationAndFinalization_eq justOk
  simp only [EpochStage.action, altair, ↓reduceDIte] at inactiveOk
  have frame2 := processInactivityUpdates_frame inactiveOk
  rw [frame2, frame1]
  refine ⟨⟨⟨holds.sets.nodup, holds.sets.inRange, holds.sets.active, holds.sets.tagged⟩,
    ?_, ?_⟩, ?_, room⟩
  · intro set read
    obtain rfl := Except.ok.inj (prevOk.symm.trans read)
    exact Nat.le_refl _
  · intro baseTotal base index inside read computed
    simp only [getBaseRewardTotal, pq, ↓reduceIte] at read
    obtain rfl := Except.ok.inj (totalOk.symm.trans read)
    have capped := UInt64.le_iff_toNat_le.mp <| UInt64.le_trans
      (holds.shaped.capped _ (Array.getElem_mem (xs := state.validators.data) inside))
      (capBoundAt_le_capMaxAt .mainnet fork _)
    simp only [capMaxAt_of_pq pq] at capped
    have fits : 2048 * per.toNat < 2 ^ 64 := by
      have root : Nat.sqrt (10 ^ 9) = 31622 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
      change per.toNat ≤ 10 ^ 9 * 64 / (10 ^ 9 : Nat).sqrt at perLe
      rw [root] at perLe
      omega
    obtain ⟨b, ok, le⟩ := getBaseReward_le_mul (state := state) (cap := 2048 * 10 ^ 9)
      altair perOk fits (Array.getElem?_eq_getElem inside) capped
    obtain rfl := Except.ok.inj (ok.symm.trans computed)
    exact le
  · intro set read
    obtain ⟨countLe, drawn⟩ := holds.orbitSizes pq _ set read
    change set.orbit.data.size = min 2048 set.orbitCandidateCount.toNat at drawn
    omega

open EpochStage EpochTrace in
/-- From rewards to the set update, no stage increases supply.

Mainnet hysteresis gives three times effective stake at most four times balances.

At supply below `2^63`, three caps and one exit churn ceiling stay below `2^64`.

They stay below about `1.23 * 10^19` Gwei.
-/
private theorem movedRoom_of_rewardedSupply {fork : Fork} {state moved : BeaconState Preset.mainnet fork}
    (invariant : Invariant state)
    (funded : ∀ rewarded, EpochTrace (action Config.mainnet checks) [.justification, .inactivity, .rewards]
      state rewarded → balanceSum rewarded + pendingDepositSum rewarded < 2 ^ 63)
    (computed : run (action Config.mainnet checks) (readyStages ++ [.syncCommittees, .proposerLookahead])
      state = .ok moved) : 3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
      exitChurnCeiling Config.mainnet moved < 2 ^ 64 := by
  have trace := run_ok_iff.mp computed
  obtain ⟨before, updated, head, update, tail⟩ := cut.mp (show EpochTrace _
    (stagesBefore .effectiveBalances ++ .effectiveBalances :: [.slashingsReset, .randaoReset,
      .history, .participation, .syncCommittees, .proposerLookahead]) state moved from trace)
  have ratio := effectiveBalanceSum_le_of_stages invariant maxEffectiveBalancesAligned_mainnet head update
  obtain ⟨rewarded, paid, throughPayments⟩ := append_iff.mp (show EpochTrace _
    ([.justification, .inactivity, .rewards] ++ stagesBetween .rewards .effectiveBalances) state before from head)
  have lowered := throughPayments.transport
    (fun s t => balanceSum t + pendingDepositSum t ≤ balanceSum s + pendingDepositSum s)
    (fun _ => Nat.le_refl _) (fun one two => two.trans one)
    (fun _ mem _ _ ok => supply_le_of_mem_stagesBetween mem ok)
  have issued := funded _ paid
  have updatedLe := supply_le_of_action (by simp) update
  have kept := EpochTrace.records (by decide) tail
  have same : effectiveBalanceSum moved = effectiveBalanceSum updated := by
    unfold effectiveBalanceSum; rw [kept.1]
  change effectiveBalanceSum updated * 3 ≤ balanceSum updated * 4 at ratio
  change 3 * 2048000000000 + (128000000000 + effectiveBalanceSum moved + 1000000000) < 2 ^ 64
  omega

/-- Mainnet `process_attesting_set_update` has room for three caps and one exit churn ceiling.

Only the rewarded prefix needs the open supply inputs; no successful complete epoch is assumed. -/
theorem ChainHolds.movedRoom_pqMainnet {fork : Fork} {state moved : BeaconState Preset.mainnet fork}
    {startEpoch blocks scale count bound : Nat} {spent : ChainSpend} (early : startEpoch ≤ 2 ^ 40)
    (spentLe : spent ≤ BlockStep.pqMainnet.allowance)
    (holds : ChainHolds Config.mainnet ((RunStart.mainnet startEpoch).spend spent)
      (BlockStep.pqMainnet.spend spent) (2 ^ 57) startEpoch blocks state)
    (within : (getCurrentEpoch state).toNat ≤ startEpoch + 1894) (pq : .pq ≤ fork)
    (inputs : PqEpochSupplyInputs Config.mainnet checks (2 ^ 57) (BlockStep.pqMainnet.spend spent).epochOrbit
      state pq scale count bound)
    (computed : EpochTrace.run (EpochStage.action Config.mainnet checks)
      (readyStages ++ [.syncCommittees, .proposerLookahead]) state = .ok moved) :
    3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat + exitChurnCeiling Config.mainnet moved <
      2 ^ 64 := by
  apply movedRoom_of_rewardedSupply holds.invariant _ computed
  intro rewarded trace
  have run := holds.run ((chainConditions_pqMainnet early).spend spentLe) within
  have effective := holds.bounded.effective_le run (by omega)
  have size := holds.bounded.size_le.trans run.load.1
  have issued := measure_le_of_head_pq deltasRaise_supply readsSupply_supply pq size (by decide)
    (by decide) (by omega) (budget := 2 ^ 57) (by change max 1000000000 _ ≤ _; omega)
    holds.shaped.participationMatches holds.sets.inRange holds.ring inputs.fits inputs.head trace
  have supply := holds.bounded.supply
  have budget := run.supply_le_budget
  have elapsed : (getCurrentEpoch state).toNat - startEpoch ≤ 1894 := by omega
  have elapsedIssuance := Nat.mul_le_mul_right (Preset.mainnet.epochIssuanceBeforeAltair (2 ^ 57)) elapsed
  change _ ≤ _ + _ + 10891518894144 at issued
  have root : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have ordinary : Preset.mainnet.epochIssuanceBeforeAltair (2 ^ 57) = 64 * (379625062 + 2) := by
    rw [Preset.epochIssuanceBeforeAltair, root]
    decide
  omega

/-- The 13 ETH floor bounds the rate charged to the 19456 ETH excess. -/
private theorem pqSlackIssuance_mainnet {curve : Nat} (floor : 13 * 10 ^ 9 ≤ curve)
    (budget : curve ≤ 2 ^ 57) :
    Preset.mainnet.pqSlackIssuance curve (19456 * 10 ^ 9) ≤ 30814898240 := by
  have low := Nat.sqrt_le_sqrt floor
  have high := Nat.sqrt_le_sqrt budget
  have lo : Nat.sqrt (13 * 10 ^ 9) = 114017 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have hi : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  rw [lo] at low
  rw [hi] at high
  have rate := Nat.div_le_div_left (a := 64000000000) low (by decide : 0 < 114017)
  change (64 * (curve.sqrt + 2) + 19456 * (64000000000 / curve.sqrt)) * 56 / 64 ≤ _
  omega

private theorem ScenarioEnds.signers {f n} (ends : ScenarioEnds checks f n) :
    SignersAtEnds Config.mainnet checks f n :=
  fun i lt r ok b c rd => (ends i lt r ok b c rd).1

/-- Prove the generic epoch inputs at a cached boundary using only earlier epoch ends. -/
private theorem ScenarioEnds.epochs {f n} {startEpoch blocks : Nat} {spent : ChainSpend}
    (ends : ScenarioEnds checks f n) (early : startEpoch ≤ 2 ^ 40)
    (spentLe : spent ≤ BlockStep.pqMainnet.allowance)
    (holds : ChainHolds Config.mainnet ((RunStart.mainnet startEpoch).spend spent)
      (BlockStep.pqMainnet.spend spent) (2 ^ 57) startEpoch blocks f.state)
    (within : (f.state.slot.toNat + n) / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 1894) :
    PqEpochsOpen Config.mainnet checks ((RunStart.mainnet startEpoch).spend spent)
      (BlockStep.pqMainnet.spend spent) (2 ^ 57) 1894 f n := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro lt r ok boundary c rd pq
    have prefixWithin := (Nat.div_le_div_right
      (Nat.add_le_add_left lt.le f.state.slot.toNat)).trans within
    have cond := (chainConditions_pqMainnet early).spend spentLe
    have prior := ChainHolds.of_advanceSlotsAcross cond (Nat.le_refl _) i holds prefixWithin
      (fun j hj => ends.signers j (hj.trans lt))
      (fun j hj s so b cached co late => (ih j hj (hj.trans lt) s so b cached co late).supplyOpen)
      (fun _ => Config.upgradeDelayFits_mainnet) ok
    have cached := prior.of_processSlot (by decide) rd
    have time : (getCurrentEpoch c).toNat ≤ startEpoch + 1894 := by
      rw [getCurrentEpoch_toNat, processSlot_slot rd, advanceSlotsAcross_slot i ok]
      exact prefixWithin
    have run := cached.run cond time
    obtain ⟨floor, absolute, previous⟩ := (ends i lt r ok boundary c rd).2 pq
    obtain ⟨prev, total, per, prevOk, totalOk, perOk, head⟩ :=
      cached.scoredHead_pqMainnet (checks := checks) early spentLe time pq
    have budget := getBaseRewardTotal_le_budget (cached.bounded.size_le.trans run.load.1)
      (cached.bounded.effective_le run (by omega)) (by decide) totalOk
    change total.toNat ≤ 2 ^ 57 at budget
    have countFit := epochOrbitFits_of_floor_pqMainnet pq floor prevOk totalOk perOk budget
    have inputs : PqEpochSupplyInputs Config.mainnet checks (2 ^ 57) 10891518894144 c pq
        10256 prev.orbitCandidateCount.toNat (2048 * per.toNat) := by
      refine ⟨fun scored trace => ⟨(head scored trace).1,
        fun set read => ((head scored trace).2.1 set read).2.2⟩, 19456 * 10 ^ 9,
        previous _, fun curve read => ?_⟩
      cases Except.ok.inj (read.symm.trans totalOk)
      have ordinary := pqSlackIssuance_mainnet (absolute _ totalOk) budget
      have root : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
      unfold Preset.epochIssuanceBeforeAltair
      rw [root]
      change _ ≤ 24296004096 + 10891518894144
      have smaller := Nat.min_le_left (orbitIssuance prev.orbitCandidateCount.toNat
        (2048 * per.toNat)) (orbitIssuanceRootSlack Preset.mainnet 10256 (2 ^ 57)
          (19456 * 10 ^ 9) total.toNat)
      omega
    have horizon := horizon_half_pqChainMainnet r.fork startEpoch spent
    exact ⟨_, _, _, ⟨rewardsFitRoot_pqChainMainnet _ _ _, horizon.1, horizon.2,
      orbitRoom_pqChainMainnet _ spentLe, head, inputs.fits,
      ends.flagNumerator lt ok boundary rd pq cond cached time,
      scaledRewardsFit_pqChainMainnet _ (by decide : 10256 ≤ _),
      fun _ => cached.movedRoom_pqMainnet early spentLe time pq inputs⟩⟩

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
      (ok : stateTransitionAcross Config.mainnet checks engine r signed validateResult =
        .ok after) :
      ScenarioChain checks f (count + 1) (spent + blockSpend signed.message.body) ⟨fork, after⟩

private theorem scenarioCap {fork} {s : BeaconState Preset.mainnet fork} (shaped : Shaped s)
    (i : Nat) : effectiveAt ⟨fork, s⟩ i ≤ Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
  by_cases inside : i < s.validators.data.size
  · simp only [effectiveAt, Array.getElem?_eq_getElem inside, Option.map_some, Option.getD_some]
    exact (UInt64.le_iff_toNat_le.mp (shaped.capped _ (Array.getElem_mem inside))).trans
      ((UInt64.le_iff_toNat_le.mp (capBoundAt_le_capMaxAt .mainnet fork _)).trans
        (capMaxAt_le_electra .mainnet))
  · simp [effectiveAt, Array.getElem?_eq_none (by omega : s.validators.data.size ≤ i)]

/-- Each block's charge follows from the chain before it, without assuming its own charge. -/
private theorem ScenarioChain.holds {startEpoch blocks count spent}
    {f r : ForkedBeaconState Preset.mainnet} (chain : ScenarioChain checks f count spent r)
    (early : startEpoch ≤ 2 ^ 40) (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch)
      BlockStep.pqMainnet (2 ^ 57) startEpoch blocks f.state)
    (spentLe : spent ≤ BlockStep.pqMainnet.allowance)
    (within : r.state.slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 1894) :
    ChainHolds Config.mainnet ((RunStart.mainnet startEpoch).spend spent)
      (BlockStep.pqMainnet.spend spent) (2 ^ 57) startEpoch (blocks + count) r.state := by
  induction chain with
  | start => simpa only [RunStart.spend_zero, BlockStep.spend_zero, Nat.add_zero] using holds
  | @block count prior r fork engine signed validateResult after _ bounded ends floor ok ih =>
    obtain ⟨advanced, later, advancedOk, advancedSlot, blockOk⟩ := stateTransitionAcross_advanced ok
    have blockWithin : signed.message.slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
        startEpoch + 1894 := by rwa [← (stateTransitionAcross_slot ok).2]
    obtain ⟨dep, load⟩ := spentLe
    simp only [ChainSpend.add_deposits, ChainSpend.add_load] at dep load
    have priorLe : prior ≤ BlockStep.pqMainnet.allowance := ⟨by omega, by omega⟩
    have before := ih priorLe ((Nat.div_le_div_right later.le).trans blockWithin)
    have time : (r.state.slot.toNat + (signed.message.slot.toNat - r.state.slot.toNat)) /
        Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 1894 := by
      rwa [Nat.add_sub_cancel' later.le]
    have epochs := ends.epochs early priorLe before time
    have supply : PqEpochSupplyOpen Config.mainnet checks (2 ^ 57) 10891518894144 r
        (signed.message.slot.toNat - r.state.slot.toNat) :=
      fun i lt s so b c rd pq => (epochs i lt s so b c rd pq).supplyOpen
    have cond := (chainConditions_pqMainnet early).spend priorLe
    have advancedHolds := ChainHolds.of_advanceSlotsAcross cond (Nat.le_refl _) _ before time
      ends.signers supply (fun _ => Config.upgradeDelayFits_mainnet) advancedOk
    have advancedTime : (getCurrentEpoch advanced).toNat ≤ startEpoch + 1894 := by
      rwa [getCurrentEpoch_toNat, advancedSlot]
    have run := advancedHolds.run cond advancedTime
    have elapsed : (getCurrentEpoch advanced).toNat - startEpoch ≤ 1894 := by omega
    have budget : ∀ t, getBaseRewardTotal Config.mainnet advanced = .ok t → t.toNat ≤ 2 ^ 57 :=
      fun _ read => getBaseRewardTotal_le_budget (advancedHolds.bounded.size_le.trans run.load.1)
        (advancedHolds.bounded.effective_le run elapsed) (by decide) read
    have charge : PqBlockCharge Config.mainnet checks (orbitFloorBound Preset.mainnet
        Config.mainnet
          Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat (2 ^ 57)) r signed after := by
      apply PqBlockCharge.of_floor (by decide)
      · intro pq s read
        cases Except.ok.inj (advancedOk.symm.trans read)
        exact ⟨scenarioCap advancedHolds.shaped, floor pq _ advancedOk, budget⟩
      · intro pq
        refine ⟨scenarioCap (stateTransitionAcross_shaped .mainnet ok before.shaped), ?_,
          fun t read => budget t ((processBlock_baseRewardTotal blockOk) ▸ read)⟩
        -- A block keeps the epoch, both attesting sets and the reward curve.
        intro late epoch which set total read based
        rw [(setsKept_processBlock blockOk).getAttestingSet_eq late] at read
        rw [processBlock_baseRewardTotal blockOk] at based
        apply floor pq advanced advancedOk late epoch ?_ set total read based
        simpa only [getPreviousEpoch, getCurrentEpoch, processBlock_slot blockOk] using which
    rw [orbitFloorBound_mainnet] at charge
    have blockLe : blockSpend signed.message.body ≤
        (BlockStep.pqMainnet.spend prior).allowance := by
      simp only [BlockStep.spend, ChainSpend.le_def, ChainSpend.sub_deposits, ChainSpend.sub_load]
      omega
    have next := ChainHolds.of_stateTransitionAcross cond (Nat.le_refl _)
      ((blockStep_covers_pqMainnet startEpoch fork).spend priorLe) (by decide) (by decide)
      (by decide) (fun _ => Config.upgradeDelayFits_mainnet) before charge bounded blockLe
      blockWithin ends.signers supply ok
    rwa [RunStart.spend_spend, BlockStep.spend_spend, Nat.add_assoc] at next

/-- On mainnet, after a chain of blocks that may be at PQ, the advance succeeds, over 1894 epochs.

The chain's blocks charge the orbit within `orbitFloorBound` at the 2048 ETH cap.

`PqBlockCharge.of_floor` gives that under the scenario assumption `TotalActiveFloor`.

At a PQ epoch end the cached floor and the previous flag allowance supply `PqEpochsOpen`. -/
theorem processSlotsAcross_exists_ok_of_chain_pqMainnet {startEpoch blocks count : Nat}
    {spent : ChainSpend}
    {forked reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    (early : startEpoch ≤ 2 ^ 40)
    (holds : ChainHolds Config.mainnet (RunStart.mainnet startEpoch) BlockStep.pqMainnet (2 ^ 57)
      startEpoch blocks forked.state)
    (chain : ScenarioChain checks forked count spent reached)
    (spentLe : spent ≤ BlockStep.pqMainnet.allowance)
    (later : reached.state.slot < slot)
    -- The advance ends at most 1894 epochs past the first epoch of the chain.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 1894)
    (ends : ScenarioEnds checks reached (slot.toNat - reached.state.slot.toNat))
    (draws : DrawsEnd Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    (sized : StatesSized Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    (limit : EpochLimitBeforeAltair reached (slot.toNat - reached.state.slot.toNat)) :
    ∃ after, processSlotsAcross Config.mainnet checks reached slot = .ok after ∧
      ChainHolds Config.mainnet
        ((RunStart.mainnet startEpoch).spend spent)
        (BlockStep.pqMainnet.spend spent) (2 ^ 57) startEpoch (blocks + count) after.state := by
  have lt := UInt64.lt_iff_toNat_lt.mp later
  have reachedHolds := chain.holds early holds spentLe ((Nat.div_le_div_right lt.le).trans within)
  have pqEpochs := ends.epochs early spentLe reachedHolds (by rwa [Nat.add_sub_cancel' lt.le])
  exact reachedHolds.processSlotsAcross_exists_ok ((chainConditions_pqMainnet early).spend spentLe)
    (Nat.le_refl _) Config.upgradeDelayFits_mainnet later within ends.signers draws sized limit
    (PqUpgradesOk.mainnet checks reached _) pqEpochs

/-- A state that keeps the facts of a run keeps those of a chain with any step, before any block.

The effective balances must be within the budget. -/
theorem RunHolds.toChainHolds_step {start : RunStart} {step : BlockStep} {budget startEpoch : Nat}
    {fork : Fork} {state : BeaconState preset fork}
    (holds : RunHolds config start 0 budget startEpoch state)
    (budgeted : effectiveBalanceSum state ≤ budget) :
    ChainHolds config start step budget startEpoch 0 state := by
  have chain := holds.toChainHolds
  -- With no orbit allowance, the bounds of the run read its start.
  have bounded := holds.bounded
  rw [BlockStep.orbitOnly_zero, RunStart.afterChain_zero] at bounded
  -- With no block, the chain raises the supply by the rewards and three fixed bounds.
  --
  -- They are the departure bound, the cap of one block and the whistle bound.
  have raised : ∀ elapsed, start.afterChain step 0 elapsed =
      { start with
        supply := start.supply + (elapsed + 1) * (step.rewards + step.epochOrbit) +
          step.departures + step.cap + step.whistle
        slashed := start.slashed + step.slashed } := by
    intro elapsed
    cases start
    simp [RunStart.afterChain, RunStart.afterBlocks]
  refine ⟨chain.started, chain.invariant, chain.shaped, chain.wellFormed, chain.resolved,
    chain.early, chain.voted, chain.counted, ?_, ⟨0, 0, ?_⟩, chain.exiting, chain.queued,
    chain.flagged, chain.registrations, chain.sets, chain.orbitSizes, chain.ring, chain.setsSized⟩
  · rw [raised]
    exact bounded.raise (by omega) (Nat.le_add_right _ _)
  · exact ChainCharge.zero bounded.supply bounded.slashed holds.invariant.balancesMatch budgeted

/-- After a chain of blocks within the mainnet limits, the advance from the Altair witness succeeds.

The blocks of the chain spend at most the mainnet allowance.

The advance ends at most 6500 epochs past the epoch of the witness.

It takes the hypotheses of the general theorem: signers, draws, sizes and the epoch limit. -/
theorem processSlotsAcross_exists_ok_of_chain_altairWitnessState {count orbit : Nat}
    {spent : ChainSpend} {reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    (orbitLe : orbit ≤ 10 ^ 12)
    (reaches : ChainReaches Config.mainnet checks BlockLimits.mainnet (2 ^ 57) 0 0
      ⟨.altair, altairWitnessState⟩ count spent reached)
    (spentLe : spent ≤ BlockStep.mainnet.allowance)
    (later : reached.state.slot < slot)
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ 74240 + 6500)
    (signers : SignersAtEnds Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    (draws : DrawsEndOfCandidates Config.mainnet checks reached
      (slot.toNat - reached.state.slot.toNat))
    (available : DrawsAvailableAtEnds Config.mainnet checks reached
      (slot.toNat - reached.state.slot.toNat))
    (sized : StatesSized Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    (limit : EpochLimitBeforeAltair reached (slot.toNat - reached.state.slot.toNat))
    (supply : PqEpochsSupply Config.mainnet checks (2 ^ 57) orbit 10256 reached
      (slot.toNat - reached.state.slot.toNat)) :
    ∃ after, processSlotsAcross Config.mainnet checks reached slot = .ok after ∧
      ChainHolds Config.mainnet ((RunStart.mainnet 74240).spend spent)
        ((BlockStep.mainnetAt reached.fork orbit).spend spent) (2 ^ 57) 74240 count
          after.state := by
  have result := processSlotsAcross_exists_ok_of_chain_mainnet (by decide) orbitLe
    (runHolds_altairWitnessState.toChainHolds_step
      (step := BlockStep.mainnetAt reached.fork orbit) altairWitness_effective) reaches spentLe
    later within signers draws available sized limit supply
  rwa [Nat.zero_add] at result

end EthLib.Consensus
