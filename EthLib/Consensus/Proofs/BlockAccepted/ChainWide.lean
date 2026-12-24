module

public import EthLib.Consensus.Proofs.BlockAccepted.ChainBlocks
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRunWide

/-!
# Proofs: valid Izar blocks are accepted on a wide mainnet chain

The wide scenario starts from at most 48 million ETH and covers 4441 epochs.

Its numbers leave room for the attestation rewards of one more block.

So a list of valid blocks within the limits is accepted, with no other premise on the rewards.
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

/-- An assumed bound, in Gwei, on what the builders hold at the start plus all they receive.

They receive it by the builder deposits of the blocks.

It is 100 times 128 million ETH, and below `2^64`.

A builder can withdraw ETH and deposit it again, so the supply of ETH gives no bound by itself.

To pass it, builders must deposit about 90,000 ETH on average in each slot of 4441 epochs. -/
def builderEtherMainnetWide : Nat := 100 * (128 * 10 ^ 6 * 10 ^ 9)

/-- **A list of valid Izar blocks is accepted on a wide mainnet chain**, within 4441 epochs.

The numbers of the scenario are discharged. -/
theorem exists_scenarioChain_of_valid_pqMainnetWide
    {engine : ExecutionEngine Preset.mainnet .pq} {startEpoch blocks : Nat}
    {forked : ForkedBeaconState Preset.mainnet}
    {items : List (SignedBeaconBlock Preset.mainnet .pq)} {validateResult : Bool}
    (scheduled : config.ScheduledFrom Config.mainnet) (early : startEpoch ≤ 2 ^ 40)
    -- The first state has the facts of a chain, and room for the builders and the withdrawals.
    (holds : ChainHolds config (RunStart.mainnetWide startEpoch) BlockStep.pqMainnetWide
      (171 * 10 ^ 15) startEpoch blocks forked.state)
    (anchor : AnchorRoom (2 ^ 39) (2 ^ 63) (171 * 10 ^ 15) forked)
    -- The bound is far above the 142,144 slots of 4442 epochs.
    (few : items.length ≤ 2 ^ 32)
    -- The builders hold and receive at most 100 times 128 million ETH.
    --
    -- `anchor` puts the first state at Gloas or later, so this always applies.
    (ether : ∀ gloas : .glamsterdam ≤ forked.fork, builderBalanceSum forked.state gloas +
      (items.map fun signed => blockBuilderDeposits signed.message.body).sum ≤
        builderEtherMainnetWide)
    -- All blocks together deposit at most 4 million ETH and carry at most 350,000 requests.
    (spentLe : (items.map fun signed => blockSpend signed.message.body).foldl (· + ·) 0 ≤
      BlockStep.pqMainnetWide.allowance)
    (within : ∀ signed ∈ items, signed.message.slot.toNat /
      Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 4441)
    (valid : ValidIzarBlocks config BlockLimits.mainnetWide (16 * 10 ^ 9) checks engine
      validateResult items forked) :
    ∃ last, items.foldlM (fun state signed => do
        let after ← stateTransitionAcross config checks engine state signed validateResult
        return ⟨.pq, after⟩) forked = .ok last ∧
      ScenarioChainAboveFloor config BlockLimits.mainnetWide (16 * 10 ^ 9) checks forked
        items.length ((items.map fun signed => blockSpend signed.message.body).foldl (· + ·) 0)
        last := by
  have deposits : Preset.mainnet.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat = 64 := by decide
  have withdrawals : Preset.mainnet.MAX_WITHDRAWALS_PER_PAYLOAD.toNat = 16 := by decide
  have accepted := exists_scenarioChain_of_valid scheduled
    (scenarioNumbers_pqMainnetWide early .pq)
    (attestationRewards_fit_pqMainnetWide scheduled startEpoch) holds anchor .start
    (by rw [deposits]; omega) (by rw [withdrawals]; omega)
    (fun gloas => Nat.lt_of_le_of_lt (ether gloas) (by decide)) spentLe within valid
  rwa [Nat.zero_add] at accepted

end EthLib.Consensus
