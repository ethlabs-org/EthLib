module

public import EthLib.Consensus.Proofs.BlockAccepted.ChainGenesis
public import EthLib.Consensus.Proofs.BlockAccepted.HonestProposer
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRunObserved
-- The proofs use the private facts of a mainnet schedule and of a chain of blocks.
import all EthLib.Consensus.Proofs.Transition.Totality.ChainRun
-- The proofs use the private step from a history to the conditions of a list.
import all EthLib.Consensus.Proofs.BlockAccepted.ChainGenesis

/-!
# Proofs: valid Izar blocks are accepted on a mainnet chain with the observed limits

They are the theorems of `ChainWide` and `ChainGenesis`, from 53 million ETH over 4015 epochs.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz.SszType

variable {config : Config} {checks : SignatureChecks}

/-- From Izar only the deposit requests can pass the observed limits, in Gwei or in number. -/
theorem BlockBounded.mainnetObserved_of_deposits {body : BeaconBlockBody Preset.mainnet .pq}
    (signatures : hasValidSignatureCounts body = true)
    -- The deposit requests bring in at most 200,000 ETH.
    (amount : blockDepositAmount body ≤ 2 * 10 ^ 14)
    -- They are at most `2^14 - 2`.
    (count : (body.parentExecutionRequests (by decide)).deposits.data.size ≤ 2 ^ 14 - 2) :
    BlockBounded BlockLimits.mainnetObserved body :=
  have wide := BlockBounded.mainnetWide_of_deposits signatures amount count
  ⟨wide.deposits, wide.joins, wide.load, blockSlashingCount_le_of_signatures signatures,
    wide.withdrawals⟩

/-- **On an observed mainnet chain the rewards of the attestations of one block fit 64 bits.**

The sum is at most `5.9 * 10^18`, and `2^64` is about `18.4 * 10^18`. -/
theorem attestationRewards_fit_pqMainnetObserved (scheduled : config.ScheduledFrom Config.mainnet)
    (startEpoch : Nat) :
    attestationBudget config (RunStart.mainnetObserved startEpoch) BlockStep.pqMainnetObserved
        BlockLimits.mainnetObserved (171 * 10 ^ 15) 4015 +
      Preset.mainnet.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
        (64 * (Preset.mainnet.baseRewardCeilingAt .pq * max 1 3321)) / 448 +
      Preset.mainnet.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
        (64 * (Preset.mainnet.baseRewardCeilingAt .pq * max 1 3321)) < 2 ^ 64 := by
  -- At the scale 20512 of `BlockStep.pqMainnetAt` this fails.
  --
  -- There the last term alone is about `22.3 * 10^18`, above `2^64`.
  have budgetLe : attestationBudget config (RunStart.mainnetObserved startEpoch)
      BlockStep.pqMainnetObserved BlockLimits.mainnetObserved (171 * 10 ^ 15) 4015 ≤
        22 * 10 ^ 17 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := scheduled.eq
    -- The bound reads no fork epoch and no start epoch.
    have deposit : depositChurnBound Config.mainnet = 256 * 10 ^ 9 := by decide
    have exit : exitChurnBound Preset.mainnet Config.mainnet (171 * 10 ^ 15) =
        171000129000000000 := by decide
    have cap : Preset.mainnet.largestCapAt .pq = 8192 * 10 ^ 9 := by decide
    change 2 * (171 * 10 ^ 15) + 2 * 10 ^ 14 +
      2 * (53 * 10 ^ 15 + 739 * 10 ^ 15 +
        (2 ^ 7 + 2 ^ 4) * Preset.mainnet.largestCapAt .pq) +
      (53 * 10 ^ 15 + 4015 * depositChurnBound Config.mainnet) +
      max (53 * 10 ^ 15) (exitChurnBound Preset.mainnet Config.mainnet (171 * 10 ^ 15)) ≤ _
    rw [deposit, exit, cap]
    decide
  have signatures : Preset.mainnet.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat = 1024 := by decide
  rw [baseRewardCeilingAt_pq_mainnet, signatures]
  omega

/-- **A list of valid Izar blocks is accepted on an observed mainnet chain**, within 4015 epochs.

The numbers of the scenario are discharged. -/
theorem exists_scenarioChain_of_valid_pqMainnetObserved
    {engine : ExecutionEngine Preset.mainnet .pq} {startEpoch blocks : Nat}
    {forked : ForkedBeaconState Preset.mainnet}
    {items : List (SignedBeaconBlock Preset.mainnet .pq)} {validateResult : Bool}
    (scheduled : config.ScheduledFrom Config.mainnet) (early : startEpoch ≤ 2 ^ 40)
    -- The first state has the facts of a chain, and room for the builders and the withdrawals.
    (holds : ChainHolds config (RunStart.mainnetObserved startEpoch) BlockStep.pqMainnetObserved
      (171 * 10 ^ 15) startEpoch blocks forked.state)
    (anchor : AnchorRoom (2 ^ 39) (2 ^ 63) (171 * 10 ^ 15) forked)
    -- The bound is far above the 128,512 slots of 4016 epochs.
    (few : items.length ≤ 2 ^ 32)
    -- The builders hold and receive at most 100 times the ETH that exists.
    (ether : ∀ gloas : .glamsterdam ≤ forked.fork, builderBalanceSum forked.state gloas +
      (items.map fun signed => blockBuilderDeposits signed.message.body).sum ≤
        builderEtherMainnetWide)
    -- All blocks together deposit at most 5 million ETH and carry at most 350,000 requests.
    (spentLe : (items.map fun signed => blockSpend signed.message.body).foldl (· + ·) 0 ≤
      BlockStep.pqMainnetObserved.allowance)
    (within : ∀ signed ∈ items, signed.message.slot.toNat /
      Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 4015)
    (valid : ValidIzarBlocks config BlockLimits.mainnetObserved (16 * 10 ^ 9) checks engine
      validateResult items forked) :
    ∃ last, items.foldlM (fun state signed => do
        let after ← stateTransitionAcross config checks engine state signed validateResult
        return ⟨.pq, after⟩) forked = .ok last ∧
      ScenarioChainWithinAt config BlockLimits.mainnetObserved (16 * 10 ^ 9) checks forked
        items.length ((items.map fun signed => blockSpend signed.message.body).foldl (· + ·) 0)
        last := by
  have deposits : Preset.mainnet.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat = 64 := by decide
  have withdrawals : Preset.mainnet.MAX_WITHDRAWALS_PER_PAYLOAD.toNat = 16 := by decide
  have accepted := exists_scenarioChain_of_valid scheduled
    (scenarioNumbers_pqMainnetObserved early .pq)
    (attestationRewards_fit_pqMainnetObserved scheduled startEpoch) holds anchor .start
    (by rw [deposits]; omega) (by rw [withdrawals]; omega)
    (fun gloas => Nat.lt_of_le_of_lt (ether gloas) (by decide)) spentLe within valid
  rwa [Nat.zero_add] at accepted

/-- **From genesis, every slot and block of a list of valid Izar blocks processes.**

It is `exists_ok_of_validBlocks_of_genesis` with the observed limits, over 4015 epochs.

So the start holds at most 53 million ETH, and the blocks deposit at most 5 million. -/
theorem exists_ok_of_validBlocks_of_genesis_observed {engine : ExecutionEngine Preset.mainnet .pq}
    {validateResult : Bool} {g forked : ForkedBeaconState Preset.mainnet}
    {items : List (SignedBeaconBlock Preset.mainnet .pq)}
    (scheduled : config.ScheduledFrom Config.mainnet)
    (genesis : Genesis config .bls g) (run : Run config .bls g forked)
    (gloas : .glamsterdam ≤ forked.fork)
    (early : (getCurrentEpoch forked.state).toNat ≤ 2 ^ 40)
    -- The numbers of the start state are within their bounds.
    (bounded : RunBounded config (RunStart.mainnetObserved (getCurrentEpoch forked.state).toNat)
      (171 * 10 ^ 15) 0 forked.state)
    (counted : (forked.state.builders gloas).data.size ≤ 2 ^ 39)
    (indexed : (forked.state.nextWithdrawalIndex (Nat.le_trans (by decide) gloas)).toNat ≤ 2 ^ 63)
    (weights : WeightsWithin (171 * 10 ^ 15) forked)
    -- The builders hold and receive at most 100 times the ETH that exists.
    (ether : builderBalanceSum forked.state gloas +
      (items.map fun signed => blockBuilderDeposits signed.message.body).sum ≤
        builderEtherMainnetWide)
    -- The blocks are within the allowance and the window, and each is valid.
    (few : items.length ≤ 2 ^ 32)
    (spentLe : (items.map fun signed => blockSpend signed.message.body).foldl (· + ·) 0 ≤
      BlockStep.pqMainnetObserved.allowance)
    (within : ∀ signed ∈ items, signed.message.slot.toNat /
      Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ (getCurrentEpoch forked.state).toNat + 4015)
    (valid : ValidIzarBlocksOfHistory config BlockLimits.mainnetObserved (16 * 10 ^ 9) engine
      validateResult items forked) :
    ∃ last, items.foldlM (fun state signed => do
        let after ← stateTransitionAcross config .bls engine state signed validateResult
        return ⟨.pq, after⟩) forked = .ok last ∧
      ∀ slot : Slot, last.state.slot < slot →
        slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
          (getCurrentEpoch forked.state).toNat + 4015 →
        -- Only the first two epoch ends after the last block read a signer.
        --
        -- With at least 3 million ETH active, they ask nothing.
        SignersEarlyBelowFloor config .bls last (slot.toNat - last.state.slot.toNat) →
        (.pq ≤ last.fork → ScenarioEndsFromAt config (16 * 10 ^ 9) .bls last
          (min (slot.toNat - last.state.slot.toNat) (64 - last.state.slot.toNat % 32))) →
        DrawsEndOfKeys config .bls last (slot.toNat - last.state.slot.toNat) →
        IzarUpgradeInputs config .bls last (slot.toNat - last.state.slot.toNat) →
        ∃ after, processSlotsAcross config .bls last slot = .ok after := by
  have member : MainnetMember config := scheduled.eq
  have altair : .altair ≤ forked.fork := Nat.le_trans (by decide) gloas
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
  have size := bounded.size_le
  change forked.state.validators.data.size ≤ 2700000 at size
  have anchor := AnchorRoom.of_genesis genesis run gloas (by omega) (by decide) counted indexed
    weights
  obtain ⟨last, ran, chain⟩ := exists_scenarioChain_of_valid_pqMainnetObserved scheduled early holds
    anchor few (fun _ => ether) spentLe within (validIzarBlocks_of_history member
      (scenarioNumbers_pqMainnetObserved early .pq) genesis run holds .start spentLe within valid)
  refine ⟨last, ran, fun slot later slotWithin signers floors draws izarInputs => ?_⟩
  obtain ⟨after, ok, -⟩ :=
    processSlotsAcross_exists_ok_of_chain_pqMainnetObservedScheduled_of_genesis scheduled genesis
      run altair early bounded chain.aboveFloor spentLe later slotWithin signers floors draws
      izarInputs
  exact ⟨after, ok⟩

end EthLib.Consensus
