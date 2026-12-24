module

public import EthLib.Consensus.Proofs.BlockAccepted.ChainExtend
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRunWide

/-!
# Proofs: a valid Izar block extends a wide mainnet chain

The wide scenario starts from at most 48 million ETH and covers 4441 epochs.

Its numbers leave room for the attestation rewards of one more block.

So a valid block within the limits extends the chain, with one sum left to bound: builder deposits.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz.SszType

variable {config : Config} {checks : SignatureChecks}

/-- **On a wide mainnet chain the rewards of the attestations of one block fit 64 bits.**

The sum is at most `5.7 * 10^18`, and `2^64` is about `18.4 * 10^18`. -/
theorem attestationRewards_fit_pqMainnetWide (scheduled : config.ScheduledFrom Config.mainnet)
    (startEpoch : Nat) :
    attestationBudget config (RunStart.mainnetWide startEpoch) BlockStep.pqMainnetWide
        BlockLimits.mainnetWide (171 * 10 ^ 15) 4441 +
      Preset.mainnet.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
        (64 * (Preset.mainnet.baseRewardCeilingAt .pq * max 1 3321)) / 448 +
      Preset.mainnet.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
        (64 * (Preset.mainnet.baseRewardCeilingAt .pq * max 1 3321)) < 2 ^ 64 := by
  -- At the scale 20512 of `BlockStep.pqMainnetAt` this fails.
  --
  -- There the last term alone is about `22.3 * 10^18`, above `2^64`.
  have budgetLe : attestationBudget config (RunStart.mainnetWide startEpoch)
      BlockStep.pqMainnetWide BlockLimits.mainnetWide (171 * 10 ^ 15) 4441 ≤ 2 * 10 ^ 18 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := scheduled.eq
    -- The bound reads no fork epoch and no start epoch.
    have deposit : depositChurnBound Config.mainnet = 256 * 10 ^ 9 := by decide
    have exit : exitChurnBound Preset.mainnet Config.mainnet (171 * 10 ^ 15) =
        171000129000000000 := by decide
    have cap : Preset.mainnet.largestCapAt .pq = 8192 * 10 ^ 9 := by decide
    change 2 * (171 * 10 ^ 15) + 2 * 10 ^ 14 +
      2 * (48 * 10 ^ 15 + 48 * 10 ^ 16 +
        BlockLimits.mainnet.slashings * Preset.mainnet.largestCapAt .pq) +
      (48 * 10 ^ 15 + 4441 * depositChurnBound Config.mainnet) +
      max (48 * 10 ^ 15) (exitChurnBound Preset.mainnet Config.mainnet (171 * 10 ^ 15)) ≤ _
    rw [deposit, exit, cap]
    decide
  have signatures : Preset.mainnet.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat = 1024 := by decide
  rw [baseRewardCeilingAt_pq_mainnet, signatures]
  omega

/-- **A valid Izar block extends a wide mainnet chain of accepted blocks**, within 4441 epochs.

The numbers of the scenario are discharged: only the sum of the builder deposits stays a premise. -/
theorem ScenarioChainWithinAt.exists_block_of_valid_pqMainnetWide
    {engine : ExecutionEngine Preset.mainnet .pq} {startEpoch blocks count : Nat}
    {spent : ChainSpend} {forked reached : ForkedBeaconState Preset.mainnet}
    {signed : SignedBeaconBlock Preset.mainnet .pq} {validateResult : Bool}
    (scheduled : config.ScheduledFrom Config.mainnet) (early : startEpoch ≤ 2 ^ 40)
    (holds : ChainHolds config (RunStart.mainnetWide startEpoch) BlockStep.pqMainnetWide
      (171 * 10 ^ 15) startEpoch blocks forked.state)
    (chain : ScenarioChainWithinAt config BlockLimits.mainnetWide (16 * 10 ^ 9) checks forked
      count spent reached)
    -- The block is within the limits, and what it spends is within the allowance.
    (bounded : BlockBounded BlockLimits.mainnetWide signed.message.body)
    (spentLe : spent + blockSpend signed.message.body ≤ BlockStep.pqMainnetWide.allowance)
    -- The slot of the block is at most 4441 epochs past the first epoch of the chain.
    (within : signed.message.slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      startEpoch + 4441)
    {advanced : BeaconState Preset.mainnet .pq}
    (advancedOk : processSlotsAcross config checks reached signed.message.slot =
      .ok ⟨.pq, advanced⟩)
    (ends : ScenarioEndsFromAt config (16 * 10 ^ 9) checks reached
      (signed.message.slot.toNat - reached.state.slot.toNat))
    (floor : TotalActiveFloor config advanced)
    -- The registry of builders and the withdrawal index have room for one more payload.
    (room : ChainRoom (2 ^ 40 - 64) (2 ^ 64 - 17) advanced)
    (deposits : builderBalanceSum advanced (by decide) +
      (((signed.message.body.parentExecutionRequests (by decide)).builderDeposits
        (by decide)).data.toList.map (·.amount.toNat)).sum < 2 ^ 64)
    -- The block is valid on the state at its slot.
    (valid : ValidIzarBlock config checks advanced signed.message)
    (envelope : validateResult = true →
      ValidIzarEnvelope config checks engine advanced signed) :
    ∃ after, stateTransitionAcross config checks engine reached signed validateResult =
        .ok after ∧
      ScenarioChainWithinAt config BlockLimits.mainnetWide (16 * 10 ^ 9) checks forked (count + 1)
        (spent + blockSpend signed.message.body) ⟨.pq, after⟩ :=
  chain.exists_block_of_valid scheduled (scenarioNumbers_pqMainnetWide early .pq) holds bounded
    spentLe within advancedOk ends floor (attestationRewards_fit_pqMainnetWide scheduled startEpoch)
    room (by decide) (by decide) deposits valid envelope

end EthLib.Consensus
