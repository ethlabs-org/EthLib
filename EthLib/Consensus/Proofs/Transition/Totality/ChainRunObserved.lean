module

public import EthLib.Consensus.Proofs.Transition.Totality.ChainRunGenesis
-- The proofs use the private numbers and the empty slots of a scenario.
import all EthLib.Consensus.Proofs.Transition.Totality.ChainRun
import all EthLib.Consensus.Proofs.Transition.Totality.ChainRunEmpty
-- The proofs use the private square roots and rewards at the budget of the wide chain.
import all EthLib.Consensus.Proofs.Transition.Totality.ChainRunWide

/-!
# Proofs: a mainnet chain from 53 million ETH, with limits that every mainnet block has met

The form covers 4015 epochs, 426 fewer than the wide form of `ChainRunWide`.

It pays with them for a higher start, more deposits and every slashing that a block can carry.

Its limits hold for each mainnet block from genesis to 2026-12-24.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {config : Config} {checks : SignatureChecks}

/-- Bounds on a mainnet state that an observed chain may start from, at an epoch.

They are those of `RunStart.mainnetWide`, with 53 million ETH in place of 48 million. -/
def RunStart.mainnetObserved (startEpoch : Nat) : RunStart :=
  -- `RunBounded.effective` also accepts effective balances of 4/3 of the supply bound.
  --
  -- That is about 70.7 million ETH at this supply.
  { RunStart.mainnetWide startEpoch with
    supply := 53 * 10 ^ 15, effective := 53 * 10 ^ 15,
    depositChurn := 53 * 10 ^ 15, exitChurn := 53 * 10 ^ 15,
    consolidationChurn := 53 * 10 ^ 15, slashed := 53 * 10 ^ 15 }

/-- Limits on a block body on mainnet that each block up to 2026-12-24 has met.

The largest deposits of a block are 163,200 ETH, at slot 13574943.

The slashings may name as many validators as a block can hold. -/
def BlockLimits.mainnetObserved : BlockLimits :=
  { BlockLimits.mainnetWide with
    -- From Electra a body has one attester slashing of at most `2^17` signers.
    --
    -- It also has at most 16 proposer slashings.
    slashings := 2 ^ 17 + 2 ^ 4,
    -- From Izar the attester slashings of a block carry at most 128 signatures.
    slashingsIzar := 2 ^ 7 + 2 ^ 4 }

/-- The step of a block on an observed chain, at a budget of `171 * 10^15` Gwei.

The chain deposits at most 5 million ETH and carries at most 350,000 requests.

The whistle and slashed bounds cover the top of the potential over 4015 epochs.

They also cover the slashings of a block before Izar, at Electra's cap of 2048 ETH each.

The other bounds follow from the budget and the registry, as in `BlockStep.pqMainnetWide`. -/
def BlockStep.pqMainnetObserved : BlockStep :=
  { BlockStep.pqMainnetWide with
    whistle := 1442202 * 10 ^ 9, slashed := 739 * 10 ^ 15,
    allowance := { deposits := 5 * 10 ^ 15, load := 350000 } }

private theorem chainBlocks_observed : Preset.mainnet.chainBlocks 4015 = 128512 := by decide

/-- From scores of `2^20`, 4015 epochs are within the horizon at Izar's cap. -/
private theorem horizon_observed : 4015 ≤ Preset.mainnet.horizon Config.mainnet (2 ^ 20)
    Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by decide

/-- On mainnet the observed step covers the observed limits at every fork, over 4015 epochs. -/
theorem blockStep_covers_pqMainnetObserved (startEpoch : Nat) (fork : Fork) :
    BlockStep.pqMainnetObserved.Covers Preset.mainnet BlockLimits.mainnetObserved
      (RunStart.mainnetObserved startEpoch) (171 * 10 ^ 15) 4015 fork := by
  have largest : Preset.mainnet.largestEffectiveBalance = 2048 * 10 ^ 9 := by decide
  -- From Izar a slashing takes at most Izar's cap, and the upgrade raises the potential once.
  have slashable (fork : Fork) : Preset.mainnet.largestCapAt fork =
      if .izar ≤ fork then 8192 * 10 ^ 9 else 2048 * 10 ^ 9 := by
    cases fork <;> decide
  have band : izarPotentialRise Preset.mainnet (2700000 + 2 * 350000) = 850000000000000 := by
    decide
  have increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 10 ^ 9 := by decide
  have perIncrement : Preset.mainnet.largestPerIncrement = 2023907 := by
    unfold Preset.largestPerIncrement
    rw [root_increment]
    decide
  have sync : syncRewardBound Preset.mainnet (171 * 10 ^ 15) = 29536768 := by
    unfold syncRewardBound
    rw [root_wide]
    decide
  have weight (fork : Fork) : flagWeightBound Preset.mainnet fork (171 * 10 ^ 15) =
      (if .pq ≤ fork then 38761866864000000 else 37377514476000000) := by
    unfold flagWeightBound
    rw [increment, perIncrement]
    cases fork <;> decide
  have attestation (fork : Fork) : attestationWeightBound Preset.mainnet fork (171 * 10 ^ 15) =
      (if .pq ≤ fork then 2964235192744 else 2858369650146) := by
    unfold attestationWeightBound
    rw [root_wide, perIncrement]
    cases fork <;> decide
  have departure (fork : Fork) : Preset.mainnet.departureReward fork =
      (if .pq ≤ fork then 2072480768 else if .izar ≤ fork then 1998463598 else 499615900) := by
    unfold Preset.departureReward Preset.departureWeight
    rw [largest, slashable, increment, perIncrement]
    cases fork <;> decide
  have cap : Preset.mainnet.MAX_EFFECTIVE_BALANCE.toNat = 32 * 10 ^ 9 := by decide
  refine ⟨by decide, by decide, fun fork => by cases fork <;> decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · simp only [RunStart.potentialTop, BlockLimits.slashingsAt, BlockLimits.mainnetObserved,
      BlockLimits.mainnetWide, BlockLimits.mainnet, BlockStep.pqMainnetObserved,
      BlockStep.pqMainnetWide, RunStart.mainnetObserved, RunStart.mainnetWide, chainBlocks_observed,
      issuance_wide, slashable, band]
    split_ifs <;> decide
  · simp only [RunStart.potentialTop, BlockLimits.slashingsAt, BlockLimits.mainnetObserved,
      BlockLimits.mainnetWide, BlockLimits.mainnet, BlockStep.pqMainnetObserved,
      BlockStep.pqMainnetWide, RunStart.mainnetObserved, RunStart.mainnetWide, chainBlocks_observed,
      issuance_wide, slashable, band]
    split_ifs <;> decide
  · simp only [BlockLimits.mainnetObserved, BlockLimits.mainnetWide, BlockLimits.mainnet,
      BlockStep.pqMainnetObserved, BlockStep.pqMainnetWide, cap]
    omega
  · simp only [BlockStep.pqMainnetObserved, BlockStep.pqMainnetWide, sync]
    omega
  · simp only [BlockStep.pqMainnetObserved, BlockStep.pqMainnetWide, attestation]
    split_ifs <;> decide
  · simp only [BlockStep.pqMainnetObserved, BlockStep.pqMainnetWide, RunStart.chainTop,
      RunStart.spend, RunStart.afterChain, RunStart.afterBlocks, RunStart.mainnetObserved,
      RunStart.mainnetWide, ChainSpend.add_load, departure]
    split_ifs <;> decide
  · simp only [BlockStep.pqMainnetObserved, BlockStep.pqMainnetWide, weight]
    split_ifs <;> decide
  · simp only [BlockLimits.mainnetObserved, BlockLimits.mainnetWide, BlockLimits.mainnet,
      BlockStep.pqMainnetObserved, BlockStep.pqMainnetWide, RunStart.chainTop, RunStart.spend,
      RunStart.afterChain, RunStart.afterBlocks, RunStart.mainnetObserved, RunStart.mainnetWide,
      ChainSpend.add_load, increment, slashable]
    split_ifs <;> omega

/-- The conditions of an observed chain hold for 4015 epochs, from any epoch up to `2^40`. -/
theorem chainConditions_pqMainnetObserved {startEpoch : Nat} (early : startEpoch ≤ 2 ^ 40) :
    ChainConditions Preset.mainnet Config.mainnet (RunStart.mainnetObserved startEpoch)
      BlockStep.pqMainnetObserved (171 * 10 ^ 15) 4015 (startEpoch + 4015) := by
  have run := runConditions_mainnet early
  have seed : Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat = 1 := by decide
  have longest : Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat = 4 := by decide
  have slots : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
  have roots : Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat = 8192 := by decide
  have mixes : Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat = 65536 := by decide
  have slashings : Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat = 8192 := by decide
  have increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 10 ^ 9 := by decide
  have delay : Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = 256 := by decide
  have top : (RunStart.mainnetObserved startEpoch).chainTop Preset.mainnet
      BlockStep.pqMainnetObserved 4015 =
      { RunStart.mainnetObserved startEpoch with
        supply := 53 * 10 ^ 15 + 128512 * (3 * 10 ^ 7) +
          (4015 + 1 + 1) * (3395 * 10 ^ 9 + 11862 * 10 ^ 9) +
          7114346 * 10 ^ 9 + 89910 * 10 ^ 9 +
          1442202 * 10 ^ 9 + (5 * 10 ^ 15 + 2 * 10 ^ 14)
        effective := 53 * 10 ^ 15 + 128512 * (16 * 32 * 10 ^ 9)
        load := 2700000 + 2 * (350000 + 2 ^ 14)
        ceiling := startEpoch + 2 ^ 20 + 128512 * 2 ^ 32
        slashed := 53 * 10 ^ 15 + 739 * 10 ^ 15 } := by
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks,
      RunStart.mainnetObserved, RunStart.mainnetWide, RunStart.mainnet, BlockStep.pqMainnetObserved,
      BlockStep.pqMainnetWide, ChainSpend.add_deposits, ChainSpend.add_load, chainBlocks_observed]
  refine ⟨?_, ?_, ?_⟩
  · rw [top]
    clear top
    refine { run with
      effectiveStart := ?_
      supplyRatio := ?_
      supplyRoom := ?_
      tripled := by decide
      product := by decide
      fit := fun _ early => rewardsFit_wide.mono (capMaxAt_le_electra CapOrder.mainnet early)
      horizon := fun fork _ => horizon_observed.trans (Preset.mainnet.horizon_anti Config.mainnet _
        (by unfold capMaxAt; split_ifs <;> decide)
        (capMaxAt_le_izar CapOrder.mainnet (by decide)))
      half := fun _ _ => (Preset.mainnet.rewardsCeiling_mono _
        (capMaxAt_le_izar CapOrder.mainnet (by decide))).trans_lt rewardsCeiling_wide
      fitBefore := ⟨run.fitBefore.product, ?_, run.fitBefore.penalties⟩
      halfBefore := ?_
      firstStart := ?_
      exitRoom := ?_
      churnRoom := ?_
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
    · rw [issuance_wide]
      dsimp only
      decide
    · simp only [issuance_wide, Preset.epochIssuance, root_wide]
      decide
    · simp only [Preset.baseRewardBoundBeforeAltair, root_increment]
      decide
    · simp only [Preset.rewardsCeilingBeforeAltair, Preset.baseRewardBoundBeforeAltair,
        root_increment]
      decide
    · simp only [longest]
      omega
    · simp only [RunStart.ceilingAt, RunStart.exitStep, increment, delay]
      omega
    · dsimp only [RunStart.mainnetObserved, RunStart.mainnetWide]
      decide
    · dsimp only [RunStart.mainnetObserved, RunStart.mainnetWide]
      decide
    · intro fork
      dsimp only
      cases fork <;> decide
    · dsimp only [RunStart.mainnetObserved, RunStart.mainnetWide, RunStart.mainnet]
      decide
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
  · simp only [RunStart.mainnetObserved, RunStart.mainnetWide, RunStart.mainnet, longest]
    omega
  · have step : (RunStart.mainnetObserved startEpoch).exitStep Preset.mainnet (171 * 10 ^ 15) =
        173700001 := by
      simp only [RunStart.exitStep, RunStart.mainnetObserved, RunStart.mainnetWide, increment]
      decide
    rw [step]
    decide

/-- The numbers of the observed chain meet `ScenarioNumbers` at a least stake of 16 ETH.

At a least stake of 15 ETH the worst-case bound on a flag numerator exceeds 64 bits.

At the registry load of 3,400,000, the 1024-seat orbit needs scale at most 3,321. -/
theorem scenarioNumbers_pqMainnetObserved {startEpoch : Nat} (early : startEpoch ≤ 2 ^ 40)
    (last : Fork) :
    ScenarioNumbers (RunStart.mainnetObserved startEpoch) BlockStep.pqMainnetObserved
      BlockLimits.mainnetObserved (171 * 10 ^ 15) 4015 startEpoch (16 * 10 ^ 9) 3321 last := by
  have least : Nat.sqrt (16 * 10 ^ 9) = 126491 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have wideRoot : (max Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat (171 * 10 ^ 15)).sqrt =
      413521462 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  refine ⟨chainConditions_pqMainnetObserved early,
    fun fork _ => blockStep_covers_pqMainnetObserved startEpoch fork, by decide, ?_, ?_, ?_,
    ⟨⟨by decide, by decide, rewardsCeiling_wide.trans (by decide), ?_,
      rewardsFit_wide.penaltyQuotient⟩, ?_⟩,
    horizon_observed, rewardsCeiling_wide, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  · rw [issuance_wide]
    decide
  · change 2700000 + 2 * 350000 < 2 ^ 26
    decide
  · change 2700000 + 2 * 350000 ≤ 3321 * 1024
    decide
  · change Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat * 2 ^ 20 < 2 ^ 64
    decide
  · rw [wideRoot, root_increment]
    decide
  · simp only [Preset.rewardsCeilingPq, Preset.baseRewardCeiling, root_increment]
    decide
  · rw [least]
    decide
  · rw [issuance_wide, root_wide, least]
    decide
  · unfold orbitFloorBound
    rw [root_wide]
    decide
  · rw [issuance_wide]
    decide

/-- For a chain already at Izar, the scenario gives slot advancement through `startEpoch + 4015`.

The 4015 epochs count the block history and the final advance together.

It takes states with the tag `.pq` as given.

`Config.mainnet` has no Izar date, so no chain from genesis reaches such a state.

These limits decide which mainnet windows the theorem covers.

Up to 2026-12-24, each mainnet block since genesis has met them, and each state since Electra.

- The balances and pending deposits start at most at 53 million ETH.
  The most was about 45.7 million ETH, read at the end of each day.
- The validators plus the pending deposits start at most at 2,700,000.
  Mainnet had 2,427,732 at epoch 498240, the most so far.
  Before Electra each validator counts twice, and mainnet then passed the limit.
- A block deposits at most 200,000 ETH, and all blocks of the chain at most 5 million ETH.
  The most was 163,200 ETH in a block and 3,193,694 ETH in 4016 epochs in a row.
- The blocks of the chain carry at most 350,000 deposit and consolidation requests.
  The most since Electra was 98,096 in 4016 epochs in a row.
- The slashings of a block name at most 131,088 validators before Izar, and 144 from Izar.
  No body holds more before Izar, and no valid block names more from Izar.
- An inactivity score starts at most at `2^20`.
  No score on mainnet has passed 28.

A chain outside these limits can still advance.

The theorem then says nothing about it.

At each PQ epoch end the active stake must be at least 16 ETH.

`TotalActiveFloor` asks at least 16 ETH of active stake for each orbit candidate.

The other premises are those of `processSlotsAcross_exists_ok_of_chain_pqMainnet`. -/
theorem processSlotsAcross_exists_ok_of_chain_pqMainnetObserved {startEpoch blocks count : Nat}
    {spent : ChainSpend}
    {forked reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    -- The first epoch of the chain is at most `2^40`.
    (early : startEpoch ≤ 2 ^ 40)
    (holds : ChainHolds Config.mainnet (RunStart.mainnetObserved startEpoch)
      BlockStep.pqMainnetObserved (171 * 10 ^ 15) startEpoch blocks forked.state)
    (chain : ScenarioChainWithin BlockLimits.mainnetObserved (16 * 10 ^ 9) checks forked count spent
      reached)
    -- The blocks of the chain spend at most the allowance of the step.
    (spentLe : spent ≤ BlockStep.pqMainnetObserved.allowance)
    -- The target slot is after the slot of the reached state.
    (later : reached.state.slot < slot)
    -- The advance ends at most 4015 epochs past the first epoch of the chain.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 4015)
    (ends : ScenarioEndsFrom (16 * 10 ^ 9) checks reached
      (slot.toNat - reached.state.slot.toNat))
    (draws : DrawsEnd Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    (sized : StatesSized Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    (limit : EpochLimitBeforeAltair reached (slot.toNat - reached.state.slot.toNat)) :
    -- The slots up to the target slot process.
    ∃ after, processSlotsAcross Config.mainnet checks reached slot = .ok after ∧
      -- The facts of the chain then hold after the slots, counting its blocks and what they spend.
      ChainHolds Config.mainnet ((RunStart.mainnetObserved startEpoch).spend spent)
        (BlockStep.pqMainnetObserved.spend spent) (171 * 10 ^ 15) startEpoch (blocks + count)
        after.state :=
  processSlotsAcross_exists_ok_of_scenario (scenarioNumbers_pqMainnetObserved early reached.fork)
    holds chain spentLe later within ends draws sized limit

/-- Under the stated conditions, a chain that starts before Izar can advance through the upgrade.

It is `processSlotsAcross_exists_ok_of_chain_pqMainnetWideScheduled` with the observed limits.

That docstring says when the crossing happens and what each premise asks.

The window here has 4015 epochs. -/
theorem processSlotsAcross_exists_ok_of_chain_pqMainnetObservedScheduled {config : Config}
    {startEpoch blocks count : Nat} {spent : ChainSpend}
    {forked reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    (scheduled : config.RescheduledFrom Config.mainnet)
    -- The first epoch of the chain is at most `2^40`.
    (early : startEpoch ≤ 2 ^ 40)
    (holds : ChainHolds config (RunStart.mainnetObserved startEpoch)
      BlockStep.pqMainnetObserved (171 * 10 ^ 15) startEpoch blocks forked.state)
    (chain : ScenarioChainWithinAt config BlockLimits.mainnetObserved (16 * 10 ^ 9) checks forked
      count spent reached)
    -- The blocks of the chain spend at most the allowance of the step.
    (spentLe : spent ≤ BlockStep.pqMainnetObserved.allowance)
    -- The target slot is after the slot of the reached state.
    (later : reached.state.slot < slot)
    -- The advance ends at most 4015 epochs past the first epoch of the chain.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 4015)
    (ends : ScenarioEndsFromAt config (16 * 10 ^ 9) checks reached
      (slot.toNat - reached.state.slot.toNat))
    (draws : DrawsEnd config checks reached (slot.toNat - reached.state.slot.toNat))
    (sized : StatesSized config checks reached (slot.toNat - reached.state.slot.toNat))
    (limit : EpochLimitBeforeAltair reached (slot.toNat - reached.state.slot.toNat))
    (indices : IzarUpgradeIndices config checks reached (slot.toNat - reached.state.slot.toNat))
    (izarInputs : IzarUpgradeInputs config checks reached (slot.toNat - reached.state.slot.toNat)) :
    -- The slots up to the target slot process.
    ∃ after, processSlotsAcross config checks reached slot = .ok after ∧
      -- The facts of the chain then hold after the slots, counting its blocks and what they spend.
      ChainHolds config ((RunStart.mainnetObserved startEpoch).spend spent)
        (BlockStep.pqMainnetObserved.spend spent) (171 * 10 ^ 15) startEpoch (blocks + count)
        after.state :=
  processSlotsAcross_exists_ok_of_scenarioAt scheduled
    (scenarioNumbers_pqMainnetObserved early reached.fork) holds chain spentLe later within ends
    draws sized limit indices izarInputs

/-- At the top of the observed chain, the arithmetic of an epoch end that reads no signer holds.

The registry load there is 3,432,768, so an orbit seat has at most 3,353 candidates. -/
private theorem pqRunConditions_observed (startEpoch : Nat) :
    PqRunConditions Preset.mainnet Config.mainnet
      ((RunStart.mainnetObserved startEpoch).chainTop Preset.mainnet BlockStep.pqMainnetObserved
        4015)
      (171 * 10 ^ 15) 4015 := by
  have numbers := scenarioNumbers_pqMainnetObserved (startEpoch := 0) (by decide) .pq
  have load : ((RunStart.mainnetObserved startEpoch).chainTop Preset.mainnet
      BlockStep.pqMainnetObserved 4015).load = 3432768 := by
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks,
      RunStart.mainnetObserved, RunStart.mainnetWide, BlockStep.pqMainnetObserved,
      BlockStep.pqMainnetWide, ChainSpend.add_load]
    decide
  have scale : ((RunStart.mainnetObserved startEpoch).chainTop Preset.mainnet
      BlockStep.pqMainnetObserved 4015).orbitScale Config.mainnet = 3353 := by
    rw [RunStart.orbitScale, load]
    decide
  refine ⟨numbers.fit, numbers.horizon, numbers.half, ⟨orbitDeltaFit_mainnet, ?_⟩, ?_, by decide,
    ⟨by decide, by rw [load]; decide⟩, fun _ => ⟨by decide, by decide⟩⟩
  · rw [scale]
    simp only [Preset.rewardsCeilingPq, Preset.baseRewardCeiling, root_increment]
    decide
  · rw [load]
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks,
      RunStart.mainnetObserved, RunStart.mainnetWide, BlockStep.pqMainnetObserved,
      BlockStep.pqMainnetWide, ChainSpend.add_deposits, chainBlocks_observed, issuance_wide,
      orbitIssuance, Preset.baseRewardCeiling, root_increment]
    decide

/-- The same arithmetic holds under any mainnet schedule, since it reads no fork epoch. -/
private theorem MainnetMember.quietRunObserved (member : MainnetMember config) (startEpoch : Nat) :
    PqRunConditions Preset.mainnet config
      ((RunStart.mainnetObserved startEpoch).chainTop Preset.mainnet BlockStep.pqMainnetObserved
        4015)
      (171 * 10 ^ 15) 4015 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := member
  have base := pqRunConditions_observed startEpoch
  exact { base with fit := { base.fit with } }

/-- **After a chain from any bounded start, the empty slots through the Izar upgrade succeed.**

It is `processSlotsAcross_exists_ok_of_chain_pqMainnetWideScheduled_of_start` over 4015 epochs.

It has the observed limits, and that docstring says what each premise asks. -/
theorem processSlotsAcross_exists_ok_of_chain_pqMainnetObservedScheduled_of_start
    {startEpoch blocks count : Nat} {spent : ChainSpend}
    {forked reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    (scheduled : config.RescheduledFrom Config.mainnet)
    -- The first epoch of the chain is at most `2^40`.
    (early : startEpoch ≤ 2 ^ 40)
    (holds : ChainHolds config (RunStart.mainnetObserved startEpoch)
      BlockStep.pqMainnetObserved (171 * 10 ^ 15) startEpoch blocks forked.state)
    -- Before Izar, four facts of the start state, each of which a reader can check.
    (facts : forked.fork < .izar → IzarUpgradeStart forked.state)
    (chain : ScenarioChainAboveFloor config BlockLimits.mainnetObserved (16 * 10 ^ 9) checks forked
      count spent reached)
    -- The blocks of the chain spend at most the allowance of the step.
    (spentLe : spent ≤ BlockStep.pqMainnetObserved.allowance)
    -- The target slot is after the slot of the reached state.
    (later : reached.state.slot < slot)
    -- The advance ends at most 4015 epochs past the first epoch of the chain.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 4015)
    -- A chain whose last block is before Altair must start early, for the penalties to fit.
    (soon : reached.fork < .altair → startEpoch ≤ 1995559)
    -- Before Izar, at the end of the epoch of the last block and of the next one.
    (signers : SignersEarlyBelowFloor config checks reached (slot.toNat - reached.state.slot.toNat))
    -- The same two epoch ends, only if the last block is already at Izar.
    (floors : .pq ≤ reached.fork → ScenarioEndsFromAt config (16 * 10 ^ 9) checks reached
      (min (slot.toNat - reached.state.slot.toNat) (64 - reached.state.slot.toNat % 32)))
    -- From Izar, 32 unslashed validators are active two epochs after each epoch end.
    (enough : EnoughActiveAtEnds config checks reached (slot.toNat - reached.state.slot.toNat))
    -- Each search that has a validator to pick ends, which depends on hashes.
    (draws : DrawsEndOfCandidates config checks reached (slot.toNat - reached.state.slot.toNat))
    (izarInputs : IzarUpgradeInputs config checks reached (slot.toNat - reached.state.slot.toNat)) :
    -- The slots up to the target slot process.
    ∃ after, processSlotsAcross config checks reached slot = .ok after ∧
      -- The facts of the chain then hold after the slots, counting its blocks and what they spend.
      ChainHolds config ((RunStart.mainnetObserved startEpoch).spend spent)
        (BlockStep.pqMainnetObserved.spend spent) (171 * 10 ^ 15) startEpoch (blocks + count)
        after.state := by
  have member : MainnetMember config := scheduled
  exact processSlotsAcross_exists_ok_of_scenarioEmpty member
    (scenarioNumbers_pqMainnetObserved early reached.fork) (member.quietRunObserved startEpoch)
    holds chain spentLe later within
    (fun before => (Nat.add_le_add_right (soon before) 4015).trans
      ((by decide : 1995559 + 4015 ≤ 2000000).trans Preset.epochLimitBeforeAltair_mainnet))
    (.of_start (UpgradeIndicesInside.of_chainSteps chain.chainSteps
      fun before => (facts before).inside holds) member.izarBounds)
    (fun heze => ((facts heze.2).registrations heze).trans (Nat.le_add_right _ _))
    (Nat.le_refl _) signers floors (member.drawsEnd enough draws) izarInputs

/-- **After a mainnet chain, the empty slots of the window succeed under fewer conditions.**

It is `processSlotsAcross_exists_ok_of_chain_pqMainnetWide_of_start` with the observed limits. -/
theorem processSlotsAcross_exists_ok_of_chain_pqMainnetObserved_of_start
    {startEpoch blocks count : Nat} {spent : ChainSpend}
    {forked reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    -- The first epoch of the chain is at most `2^40`.
    (early : startEpoch ≤ 2 ^ 40)
    (holds : ChainHolds Config.mainnet (RunStart.mainnetObserved startEpoch)
      BlockStep.pqMainnetObserved (171 * 10 ^ 15) startEpoch blocks forked.state)
    -- At Heze, the start state has at most `2^64` builder registrations.
    (registrations : ∀ heze : .hegota ≤ forked.fork ∧ forked.fork < .izar,
      (forked.state.builderPqRegistrations heze).data.size ≤ 2 ^ 64)
    (chain : ScenarioChainAboveFloor Config.mainnet BlockLimits.mainnetObserved (16 * 10 ^ 9) checks
      forked count spent reached)
    -- The blocks of the chain spend at most the allowance of the step.
    (spentLe : spent ≤ BlockStep.pqMainnetObserved.allowance)
    -- The target slot is after the slot of the reached state.
    (later : reached.state.slot < slot)
    -- The advance ends at most 4015 epochs past the first epoch of the chain.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 4015)
    -- A chain whose last block is before Altair must start early, for the penalties to fit.
    (soon : reached.fork < .altair → startEpoch ≤ 1995559)
    -- Before Izar, at the end of the epoch of the last block and of the next one.
    (signers : SignersEarlyBelowFloor Config.mainnet checks reached
      (slot.toNat - reached.state.slot.toNat))
    -- The same two epoch ends, for a chain at Izar.
    (floors : .pq ≤ reached.fork → ScenarioEndsFrom (16 * 10 ^ 9) checks reached
      (min (slot.toNat - reached.state.slot.toNat) (64 - reached.state.slot.toNat % 32)))
    -- From Izar, 32 unslashed validators are active two epochs after each epoch end.
    (enough : EnoughActiveAtEnds Config.mainnet checks reached
      (slot.toNat - reached.state.slot.toNat))
    -- Each search that has a validator to pick ends, which depends on hashes.
    (draws : DrawsEndOfCandidates Config.mainnet checks reached
      (slot.toNat - reached.state.slot.toNat)) :
    -- The slots up to the target slot process.
    ∃ after, processSlotsAcross Config.mainnet checks reached slot = .ok after ∧
      -- The facts of the chain then hold after the slots, counting its blocks and what they spend.
      ChainHolds Config.mainnet ((RunStart.mainnetObserved startEpoch).spend spent)
        (BlockStep.pqMainnetObserved.spend spent) (171 * 10 ^ 15) startEpoch (blocks + count)
        after.state :=
  processSlotsAcross_exists_ok_of_scenarioEmpty .mainnet
    (scenarioNumbers_pqMainnetObserved early reached.fork)
    (MainnetMember.mainnet.quietRunObserved startEpoch) holds chain spentLe later within
    (fun before => (Nat.add_le_add_right (soon before) 4015).trans
      ((by decide : 1995559 + 4015 ≤ 2000000).trans Preset.epochLimitBeforeAltair_mainnet))
    (IzarUpgradeIndices.mainnet checks reached _)
    (fun heze => (registrations heze).trans (Nat.le_add_right _ _)) (Nat.le_refl _) signers floors
    (MainnetMember.mainnet.drawsEnd enough draws) (IzarUpgradeInputs.mainnet checks reached _)

/-- **After a chain from genesis, the empty slots through the Izar upgrade succeed.**

It is `processSlotsAcross_exists_ok_of_chain_pqMainnetWideScheduled_of_genesis` over 4015 epochs.

It has the observed limits, so the start holds at most 53 million ETH. -/
theorem processSlotsAcross_exists_ok_of_chain_pqMainnetObservedScheduled_of_genesis
    {count : Nat} {spent : ChainSpend}
    {g forked reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    (scheduled : config.RescheduledFrom Config.mainnet)
    -- The chain runs from genesis to the state where the window of 4015 epochs starts.
    (genesis : Genesis config .bls g) (run : Run config .bls g forked)
    -- The start state is at Altair or later.
    (altair : .altair ≤ forked.fork)
    -- The epoch of the start state is at most `2^40`.
    (early : (getCurrentEpoch forked.state).toNat ≤ 2 ^ 40)
    -- The numbers of the start state are within those of `RunStart.mainnetObserved`.
    (bounded : RunBounded config (RunStart.mainnetObserved (getCurrentEpoch forked.state).toNat)
      (171 * 10 ^ 15) 0 forked.state)
    (chain : ScenarioChainAboveFloor config BlockLimits.mainnetObserved (16 * 10 ^ 9) .bls forked
      count spent reached)
    -- The blocks of the chain spend at most the allowance of the step.
    (spentLe : spent ≤ BlockStep.pqMainnetObserved.allowance)
    -- The target slot is after the slot of the reached state.
    (later : reached.state.slot < slot)
    -- The advance ends at most 4015 epochs past the epoch of the start state.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      (getCurrentEpoch forked.state).toNat + 4015)
    -- Before Izar, at the end of the epoch of the last block and of the next one.
    --
    -- It asks nothing with at least 3 million ETH active.
    (signers : SignersEarlyBelowFloor config .bls reached (slot.toNat - reached.state.slot.toNat))
    -- The same two epoch ends, only if the last block is already at Izar.
    (floors : .pq ≤ reached.fork → ScenarioEndsFromAt config (16 * 10 ^ 9) .bls reached
      (min (slot.toNat - reached.state.slot.toNat) (64 - reached.state.slot.toNat % 32)))
    -- From Izar, 32 unslashed validators are active two epochs after each epoch end.
    (enough : EnoughActiveAtEnds config .bls reached (slot.toNat - reached.state.slot.toNat))
    -- Each search that has a validator to pick ends, which depends on hashes.
    (draws : DrawsEndOfKeys config .bls reached (slot.toNat - reached.state.slot.toNat))
    (izarInputs : IzarUpgradeInputs config .bls reached (slot.toNat - reached.state.slot.toNat)) :
    -- The slots up to the target slot process.
    ∃ after, processSlotsAcross config .bls reached slot = .ok after ∧
      -- The facts of the chain then hold after the slots, counting its blocks and what they spend.
      ChainHolds config
        ((RunStart.mainnetObserved (getCurrentEpoch forked.state).toNat).spend spent)
        (BlockStep.pqMainnetObserved.spend spent) (171 * 10 ^ 15)
        (getCurrentEpoch forked.state).toNat count after.state := by
  have member : MainnetMember config := scheduled
  -- Phase 0 has no queue, no payment and no registration.
  have phase0 := genesis.phase0
  have none : ∀ {later : Fork}, .altair ≤ later → ¬ later ≤ g.fork := fun altair le =>
    absurd (Nat.le_trans altair le) (by rw [phase0]; decide)
  have inside : UpgradeIndicesInside g.state :=
    ⟨fun late => absurd late (none (by decide)), fun late => absurd late (none (by decide)),
      fun late => absurd late.1 (none (by decide)), fun late => absurd late (none (by decide)),
      fun late => absurd late (none (by decide))⟩
  have history := run.chainSteps.trans chain.chainSteps
  -- The effective balances are at most 4/3 of 53 million ETH.
  have budgeted : effectiveBalanceSum forked.state ≤ 171 * 10 ^ 15 := by
    rcases bounded.effective with le | le
    · have effective : (RunStart.mainnetObserved (getCurrentEpoch forked.state).toNat).effective =
        53 * 10 ^ 15 := rfl
      omega
    · have quotient : Preset.mainnet.HYSTERESIS_QUOTIENT.toNat = 4 := by decide
      have down : Preset.mainnet.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat = 1 := by decide
      have supply : (RunStart.mainnetObserved (getCurrentEpoch forked.state).toNat).supply =
        53 * 10 ^ 15 := rfl
      rw [quotient, down, supply] at le
      omega
  have holds := ChainHolds.of_genesis (step := BlockStep.pqMainnetObserved) genesis run altair
    .mainnet .mainnet (by decide) (by decide) member.withdrawable bounded budgeted
  have result := processSlotsAcross_exists_ok_of_scenarioEmpty member
    (scenarioNumbers_pqMainnetObserved early reached.fork) (member.quietRunObserved _) holds chain
    spentLe later within
    (fun before => absurd (Nat.le_trans altair (fork_le_of_chainSteps chain.chainSteps))
      (Nat.not_le_of_lt before))
    (.of_start (UpgradeIndicesInside.of_chainSteps history fun _ => inside) member.izarBounds)
    (builderRegistrationsBounded_of_chainSteps (bound := 0) run.chainSteps
      fun heze => absurd heze.1 (none (by decide)))
    (Nat.zero_le _) signers floors
    (member.drawsEnd enough (draws.drawsEndOfCandidates genesis history)) izarInputs
  rwa [Nat.zero_add] at result

end EthLib.Consensus
