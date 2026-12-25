module

public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun

/-!
# Proofs: a mainnet chain from 48 million ETH with blocks of up to 200,000 ETH of deposits

`processSlotsAcross_exists_ok_of_chain_pqMainnet` covers 1894 epochs from 36 million ETH.

The form here covers 4441 epochs, with a higher start and larger deposits.

It needs at most 48 million ETH at the start; `ChainRunObserved` allows 53 million, for 4015 epochs.

It pays for them with fewer requests, a smaller registry and a least stake of 16 ETH.

Its budget is `171 * 10^15` Gwei, which is 171 million ETH.

Both forms are instances of `processSlotsAcross_exists_ok_of_scenario`.

The scheduled form takes any mainnet schedule with an Izar date.

It is an instance of `processSlotsAcross_exists_ok_of_scenarioAt`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {checks : SignatureChecks}

/-- Bounds on a mainnet state that a wide chain may start from, at an epoch.

They raise the stake, churn and score bounds of `RunStart.mainnet` and lower its registry load. -/
def RunStart.mainnetWide (startEpoch : Nat) : RunStart :=
  -- The balances plus the pending deposits are at most 48 million ETH.
  --
  -- So are the carried churns and the slashed balances.
  --
  -- The `effective` field is 48 million ETH.
  --
  -- It is not a hard cap: `RunBounded.effective` also accepts 4/3 of the supply bound.
  --
  -- That is 64 million ETH at this supply.
  { RunStart.mainnet startEpoch with
    supply := 48 * 10 ^ 15, effective := 48 * 10 ^ 15,
    -- The validators plus the pending deposits are at most 2.7 million.
    load := 2700000,
    -- An inactivity score is at most `2^20`, the rise of 262144 epochs without finality.
    scores := 2 ^ 20,
    depositChurn := 48 * 10 ^ 15, exitChurn := 48 * 10 ^ 15,
    consolidationChurn := 48 * 10 ^ 15, slashed := 48 * 10 ^ 15 }

/-- Limits on a block body on mainnet, with at most 200,000 ETH of deposits. -/
def BlockLimits.mainnetWide : BlockLimits :=
  { BlockLimits.mainnet with deposits := 2 * 10 ^ 14 }

/-- The step of a block on a wide chain, at a budget of `171 * 10^15` Gwei.

The chain deposits at most 4 million ETH and carries at most 350,000 requests.

The registry load at its top is then 3,432,768.

Under `TotalActiveFloor`, the block orbit weight is at most 1,517,630,392,893,440 Gwei.

The whistle and slashed bounds cover the top of the potential over 4441 epochs.

One step serves every fork, so its bounds before Izar are not the smallest. -/
def BlockStep.pqMainnetWide : BlockStep :=
  { supply := 3 * 10 ^ 7, effective := 16 * 32 * 10 ^ 9, ceiling := 2 ^ 32,
    rewards := 3395 * 10 ^ 9, epochOrbit := 11862 * 10 ^ 9, departures := 7114346 * 10 ^ 9,
    cap := 89910 * 10 ^ 9,
    orbit := 1517630392893440,
    whistle := 935903 * 10 ^ 9, slashed := 48 * 10 ^ 16,
    allowance := ⟨4 * 10 ^ 15, 350000⟩,
    reserve := ⟨2 * 10 ^ 14, 2 ^ 14⟩ }

private theorem root_wide : Nat.sqrt (171 * 10 ^ 15) = 413521462 :=
  (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm

private theorem root_increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt = 31622 :=
  (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm

private theorem issuance_wide :
    Preset.mainnet.epochIssuanceBeforeAltair (171 * 10 ^ 15) = 26465373696 := by
  unfold Preset.epochIssuanceBeforeAltair
  rw [root_wide]
  decide

private theorem chainBlocks_wide : Preset.mainnet.chainBlocks 4441 = 142144 := by decide

/-- On mainnet the wide step covers the wide limits at every fork, over 4441 epochs. -/
theorem blockStep_covers_pqMainnetWide (startEpoch : Nat) (fork : Fork) :
    BlockStep.pqMainnetWide.Covers Preset.mainnet BlockLimits.mainnetWide
      (RunStart.mainnetWide startEpoch) (171 * 10 ^ 15) 4441 fork := by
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
  · simp only [RunStart.potentialTop, BlockLimits.slashingsAt, BlockLimits.mainnetWide,
      BlockLimits.mainnet, BlockStep.pqMainnetWide, RunStart.mainnetWide, chainBlocks_wide,
      issuance_wide, slashable, band]
    split_ifs <;> decide
  · simp only [RunStart.potentialTop, BlockLimits.slashingsAt, BlockLimits.mainnetWide,
      BlockLimits.mainnet, BlockStep.pqMainnetWide, RunStart.mainnetWide, chainBlocks_wide,
      issuance_wide, slashable, band]
    split_ifs <;> decide
  · simp only [BlockLimits.mainnetWide, BlockLimits.mainnet, BlockStep.pqMainnetWide, cap]
    omega
  · simp only [BlockStep.pqMainnetWide, sync]
    omega
  · simp only [BlockStep.pqMainnetWide, attestation]
    split_ifs <;> decide
  · simp only [BlockStep.pqMainnetWide, RunStart.chainTop, RunStart.spend, RunStart.afterChain,
      RunStart.afterBlocks, RunStart.mainnetWide, ChainSpend.add_load, departure]
    split_ifs <;> decide
  · simp only [BlockStep.pqMainnetWide, weight]
    split_ifs <;> decide
  · simp only [BlockLimits.mainnetWide, BlockLimits.mainnet, BlockStep.pqMainnetWide,
      RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks,
      RunStart.mainnetWide, ChainSpend.add_load, increment, slashable]
    split_ifs <;> omega

/-- At `MAX_EFFECTIVE_BALANCE_ELECTRA`, the mainnet rewards fit the wide budget.

The scores are at most `2^20`. -/
private theorem rewardsFit_wide : RewardsFit Preset.mainnet Config.mainnet
    Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat (171 * 10 ^ 15) (2 ^ 20) := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, ?_⟩
  · intro weight member
    simp only [PARTICIPATION_FLAG_WEIGHTS, List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [Preset.baseRewardCeiling, root_increment]
    rcases member with rfl | rfl | rfl <;> decide
  · simp only [Preset.rewardsCeiling, Preset.baseRewardCeiling, root_increment]
    decide
  · intro fork
    simp only [parameters]
    split_ifs <;> decide

private theorem rewardsCeiling_wide : Preset.mainnet.rewardsCeiling (171 * 10 ^ 15)
    Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat < 2 ^ 63 := by
  simp only [Preset.rewardsCeiling, Preset.baseRewardCeiling, root_increment]
  decide

/-- From scores of `2^20`, 4441 epochs are within the horizon at Izar's cap, 300,805 epochs. -/
private theorem horizon_wide : 4441 ≤ Preset.mainnet.horizon Config.mainnet (2 ^ 20)
    Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by decide

/-- On mainnet the conditions of a wide chain hold for 4441 epochs, from any epoch up to `2^40`. -/
theorem chainConditions_pqMainnetWide {startEpoch : Nat} (early : startEpoch ≤ 2 ^ 40) :
    ChainConditions Preset.mainnet Config.mainnet (RunStart.mainnetWide startEpoch)
      BlockStep.pqMainnetWide (171 * 10 ^ 15) 4441 (startEpoch + 4441) := by
  have run := runConditions_mainnet early
  have seed : Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat = 1 := by decide
  have longest : Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat = 4 := by decide
  have slots : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
  have roots : Preset.mainnet.SLOTS_PER_HISTORICAL_ROOT.toNat = 8192 := by decide
  have mixes : Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat = 65536 := by decide
  have slashings : Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat = 8192 := by decide
  have increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 10 ^ 9 := by decide
  have delay : Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat = 256 := by decide
  have top : (RunStart.mainnetWide startEpoch).chainTop Preset.mainnet BlockStep.pqMainnetWide
      4441 =
      { RunStart.mainnetWide startEpoch with
        supply := 48 * 10 ^ 15 + 142144 * (3 * 10 ^ 7) +
          (4441 + 1 + 1) * (3395 * 10 ^ 9 + 11862 * 10 ^ 9) +
          7114346 * 10 ^ 9 + 89910 * 10 ^ 9 +
          935903 * 10 ^ 9 + (4 * 10 ^ 15 + 2 * 10 ^ 14)
        effective := 48 * 10 ^ 15 + 142144 * (16 * 32 * 10 ^ 9)
        load := 2700000 + 2 * (350000 + 2 ^ 14)
        ceiling := startEpoch + 2 ^ 20 + 142144 * 2 ^ 32
        slashed := 48 * 10 ^ 15 + 48 * 10 ^ 16 } := by
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks,
      RunStart.mainnetWide, RunStart.mainnet, BlockStep.pqMainnetWide, ChainSpend.add_deposits,
      ChainSpend.add_load, chainBlocks_wide]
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
      horizon := fun fork _ => horizon_wide.trans (Preset.mainnet.horizon_anti Config.mainnet _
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
    · dsimp only [RunStart.mainnetWide]
      decide
    · dsimp only [RunStart.mainnetWide]
      decide
    · intro fork
      dsimp only
      cases fork <;> decide
    · dsimp only [RunStart.mainnetWide, RunStart.mainnet]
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
  · simp only [RunStart.mainnetWide, RunStart.mainnet, longest]
    omega
  · have step : (RunStart.mainnetWide startEpoch).exitStep Preset.mainnet (171 * 10 ^ 15) =
        173700001 := by
      simp only [RunStart.exitStep, RunStart.mainnetWide, increment]
      decide
    rw [step]
    decide

/-- The numbers of the wide chain meet `ScenarioNumbers` at a least stake of 16 ETH.

At a least stake of 15 ETH the worst-case bound on a flag numerator exceeds 64 bits.

At the registry load of 3,400,000, the 1024-seat orbit needs scale at most 3,321. -/
theorem scenarioNumbers_pqMainnetWide {startEpoch : Nat} (early : startEpoch ≤ 2 ^ 40)
    (last : Fork) :
    ScenarioNumbers (RunStart.mainnetWide startEpoch) BlockStep.pqMainnetWide
      BlockLimits.mainnetWide (171 * 10 ^ 15) 4441 startEpoch (16 * 10 ^ 9) 3321 last := by
  have least : Nat.sqrt (16 * 10 ^ 9) = 126491 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have wideRoot : (max Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat (171 * 10 ^ 15)).sqrt =
      413521462 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  refine ⟨chainConditions_pqMainnetWide early,
    fun fork _ => blockStep_covers_pqMainnetWide startEpoch fork, by decide, ?_, ?_, ?_,
    ⟨⟨by decide, by decide, rewardsCeiling_wide.trans (by decide), ?_,
      rewardsFit_wide.penaltyQuotient⟩, ?_⟩,
    horizon_wide, rewardsCeiling_wide, ?_, ?_, ?_, fun _ => ?_, ?_⟩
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

/-- For a chain already at Izar, the scenario gives slot advancement through `startEpoch + 4441`.

The 4441 epochs count the block history and the final advance together.

It takes states with the tag `.pq` as given.

`Config.mainnet` has no Izar date, so no chain from genesis reaches such a state.

These limits decide which mainnet windows the theorem covers.

The mainnet figures were read on 2026-12-24, at epoch 498162.

- The balances and pending deposits start at most at 48 million ETH.
  Mainnet held 44,881,456 ETH.
- The validators plus the pending deposits start at most at 2,700,000.
  Mainnet had 2,427,697.
- A block deposits at most 200,000 ETH, and all blocks of the chain at most 4 million ETH.
  Since 2025-06-24 the largest block deposited 163,200 ETH.
  The largest measured window, of 4450 epochs, deposited 3,467,241 ETH.
- The blocks of the chain carry at most 350,000 deposit and consolidation requests.
  The largest measured window, of 4442 epochs, carried 103,058.
- An inactivity score starts at most at `2^20`.
  Two weeks without finality raise a score by at most 12,600.

These limits leave out real blocks before Izar, and the form of `ChainRunObserved` admits them.

Two mainnet blocks name more than 1024 validators in their slashings.

Slot 12557229 names 32,895, and slot 13677461 names 30,119.

A chain outside these limits can still advance.

The theorem then says nothing about it.

At each PQ epoch end the active stake must be at least 16 ETH.

`TotalActiveFloor` asks at least 16 ETH of active stake for each orbit candidate.

The other premises are those of `processSlotsAcross_exists_ok_of_chain_pqMainnet`. -/
theorem processSlotsAcross_exists_ok_of_chain_pqMainnetWide {startEpoch blocks count : Nat}
    {spent : ChainSpend}
    {forked reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    (early : startEpoch ≤ 2 ^ 40)
    (holds : ChainHolds Config.mainnet (RunStart.mainnetWide startEpoch)
      BlockStep.pqMainnetWide (171 * 10 ^ 15) startEpoch blocks forked.state)
    (chain : ScenarioChainWithin BlockLimits.mainnetWide (16 * 10 ^ 9) checks forked count spent
      reached)
    (spentLe : spent ≤ BlockStep.pqMainnetWide.allowance)
    (later : reached.state.slot < slot)
    -- The advance ends at most 4441 epochs past the first epoch of the chain.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 4441)
    (ends : ScenarioEndsFrom (16 * 10 ^ 9) checks reached
      (slot.toNat - reached.state.slot.toNat))
    (draws : DrawsEnd Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    (sized : StatesSized Config.mainnet checks reached (slot.toNat - reached.state.slot.toNat))
    (limit : EpochLimitBeforeAltair reached (slot.toNat - reached.state.slot.toNat)) :
    ∃ after, processSlotsAcross Config.mainnet checks reached slot = .ok after ∧
      ChainHolds Config.mainnet ((RunStart.mainnetWide startEpoch).spend spent)
        (BlockStep.pqMainnetWide.spend spent) (171 * 10 ^ 15) startEpoch (blocks + count)
        after.state :=
  processSlotsAcross_exists_ok_of_scenario (scenarioNumbers_pqMainnetWide early reached.fork) holds
    chain spentLe later within ends draws sized limit

/-- Under the stated conditions, a chain that starts before Izar can advance through the upgrade.

Success is proved up to the supplied target slot, within 4,441 epochs of `startEpoch`.

Reaching that limit is not guaranteed.

The 4441 epochs form one window from `startEpoch`, across the block history and the final advance.

Let `H` be `config.HEZE_FORK_EPOCH` and `U` be `config.IZAR_FORK_EPOCH`.

`config` must schedule Izar below the sentinel; `Config.mainnet` does not yet, so it is no member.

The crossing happens at the first slot of `U`.

It needs `startEpoch < U ≤ startEpoch + 4441`, and the target slot must reach the first slot of `U`.

The window then has `4441 - (U - startEpoch)` epochs left at `U`, not a fresh 4441.

The end of `U + 1`, the first epoch end that reads a populated attesting set, is processed later.

It needs `U + 2 ≤ startEpoch + 4441`, and the target slot must reach the first slot of `U + 2`.

The premises guarantee neither the crossing nor that either slot is reachable.

A chain whose blocks make the registrations needs `U ≥ H + 3`.

From an empty list, the first Heze payload writes no earlier than slot `H * 32 + 1`.

The first checkpoint that can apply it is `H + 1`.

That checkpoint is finalizable at the end of `H + 2` at the earliest.

That spacing alone does not make the checkpoint final.

An input state that already holds finalized registrations is a separate case.

It is bound by its own checkpoint at the due Heze state.

`izarInputs` applies at a due Heze state on the suffix, under `IzarUpgradeContext`.

For each offset 0 and 1 it asks for at least 32 distinct validators.

Each is unslashed and active at the epoch of that offset.

Each has a last finalized self registration whose key is not legacy.

The validators may differ between the two offsets.

These witnesses meet its registration clause only, not the end of the upgrade's draws or `indices`.

`indices` follows from the history of a chain from genesis (`IzarUpgradeIndices.of_genesis`).

From an arbitrary checkpoint it follows from the stored indices of `reached`.

The advance starts there; the indices are needed only before Izar (`IzarUpgradeIndices.of_start`).

Both also take `IzarUpgradeBounds`, which follows from the mainnet fields `scheduled` keeps.

The upgrade ranks the core once, but it counts the candidates of `U` and of `U + 1` separately.

The blocks of the history are accepted as given; the theorem does not show that blocks succeed.

These limits decide which mainnet windows the theorem covers.

The mainnet figures were read on 2026-12-24, at epoch 498162.

The supply, load and inactivity score limits are start parameters of `RunStart.mainnetWide`.

The supplied state `forked` may already reflect elapsed epochs and earlier blocks.

- The balances and pending deposits start at most at 48 million ETH.
  Mainnet held 44,881,456 ETH.
- The validators plus the pending deposits start at most at 2,700,000.
  Mainnet had 2,427,697.
- A block deposits at most 200,000 ETH, and all blocks of the chain at most 4 million ETH.
  Since 2025-06-24 the largest block deposited 163,200 ETH.
  The largest measured window, of 4450 epochs, deposited 3,467,241 ETH.
- The blocks of the chain carry at most 350,000 deposit and consolidation requests.
  The largest measured window, of 4442 epochs, carried 103,058.
- An inactivity score starts at most at `2^20`.
  Two weeks without finality raise a score by at most 12,600.

The budget is 171 million ETH, and every effective balance is at most Izar's cap of 8,192 ETH.

These limits leave out real blocks before Izar, and the form of `ChainRunObserved` admits them.

Two mainnet blocks name more than 1024 validators in their slashings.

Slot 12557229 names 32,895, and slot 13677461 names 30,119.

A chain outside these limits can still advance.

The theorem then says nothing about it.

At each PQ epoch end the active stake must be at least 16 ETH.

`TotalActiveFloor` asks at least 16 ETH of active stake for each orbit candidate.

The draws, the sizes, the epoch limit and the floors at each end stay premises.

So does the limit on the previous signers, for each flag.

No single chain has been shown to meet all the premises. -/
theorem processSlotsAcross_exists_ok_of_chain_pqMainnetWideScheduled {config : Config}
    {startEpoch blocks count : Nat} {spent : ChainSpend}
    {forked reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    (scheduled : config.RescheduledFrom Config.mainnet)
    (early : startEpoch ≤ 2 ^ 40)
    (holds : ChainHolds config (RunStart.mainnetWide startEpoch)
      BlockStep.pqMainnetWide (171 * 10 ^ 15) startEpoch blocks forked.state)
    (chain : ScenarioChainWithinAt config BlockLimits.mainnetWide (16 * 10 ^ 9) checks forked
      count spent reached)
    (spentLe : spent ≤ BlockStep.pqMainnetWide.allowance)
    (later : reached.state.slot < slot)
    -- The advance ends at most 4441 epochs past the first epoch of the chain.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 4441)
    (ends : ScenarioEndsFromAt config (16 * 10 ^ 9) checks reached
      (slot.toNat - reached.state.slot.toNat))
    (draws : DrawsEnd config checks reached (slot.toNat - reached.state.slot.toNat))
    (sized : StatesSized config checks reached (slot.toNat - reached.state.slot.toNat))
    (limit : EpochLimitBeforeAltair reached (slot.toNat - reached.state.slot.toNat))
    (indices : IzarUpgradeIndices config checks reached (slot.toNat - reached.state.slot.toNat))
    (izarInputs : IzarUpgradeInputs config checks reached (slot.toNat - reached.state.slot.toNat)) :
    ∃ after, processSlotsAcross config checks reached slot = .ok after ∧
      ChainHolds config ((RunStart.mainnetWide startEpoch).spend spent)
        (BlockStep.pqMainnetWide.spend spent) (171 * 10 ^ 15) startEpoch (blocks + count)
        after.state :=
  processSlotsAcross_exists_ok_of_scenarioAt scheduled
    (scenarioNumbers_pqMainnetWide early reached.fork) holds chain spentLe later within ends draws
    sized limit indices izarInputs

end EthLib.Consensus
