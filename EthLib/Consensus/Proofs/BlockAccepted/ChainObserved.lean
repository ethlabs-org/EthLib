module

public import EthLib.Consensus.Proofs.BlockAccepted.ChainBlocks
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRunObserved

/-!
# Proofs: valid blocks are accepted on a mainnet chain with the observed limits

The scenario starts from at most 53 million ETH of balances and pending deposits.

The effective balances follow late, so they may sum to 70.7 million ETH, 4/3 of that.

It covers 4015 epochs, and blocks whose slashings name as many validators as the types allow.

Its numbers leave room for the attestation rewards of one more block.

So a list of valid blocks within the limits is accepted, with no other premise on the rewards.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz.SszType

variable {config : Config} {checks : SignatureChecks}

/-- **From Izar the slashings of a valid block name at most 144 validators.**

The attester slashings carry at most 128 signatures, and there are at most 16 proposer slashings. -/
private theorem blockSlashingCount_le_of_signatures {fork : Base.Fork}
    {body : BeaconBlockBody Preset.mainnet fork}
    (signatures : hasValidSignatureCounts body = true) :
    blockSlashingCount body ≤ 2 ^ 7 + 2 ^ 4 := by
  have proposers := body.proposerSlashings.size_le_limit
  have proposerLimit : Preset.mainnet.MAX_PROPOSER_SLASHINGS.toNat = 16 := by decide
  have signatureLimit : Preset.mainnet.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK.toNat = 128 := by
    decide
  -- Each slashing carries a signature for each index of its first attestation.
  simp only [hasValidSignatureCounts, getAttesterSlashingSignatureCount, Bool.and_eq_true,
    decide_eq_true_eq, ← Array.foldl_toList] at signatures
  have sums : ∀ (items : List (AttesterSlashing Preset.mainnet fork)) (first : Nat),
      first + (items.map fun s => s.attestation1.attestingIndices.data.size).sum ≤
        items.foldl (fun n s => n + s.attestation1.attestingIndices.data.size +
          s.attestation2.attestingIndices.data.size) first := by
    intro items
    induction items with
    | nil => simp
    | cons one rest ih =>
      intro first
      have := ih (first + one.attestation1.attestingIndices.data.size +
        one.attestation2.attestingIndices.data.size)
      simp only [List.map_cons, List.sum_cons, List.foldl_cons]
      omega
  have := sums body.attesterSlashings.data.toList 0
  have capped := signatures.2
  unfold blockSlashingCount
  omega

/-- **Before Izar the slashings of a block body name at most 131,088 validators.**

The body types give it, so no block can pass it.

Before Electra a body has two attester slashings of at most `2^11` signers each.

From Electra it has one, of at most `2^17` signers. -/
private theorem blockSlashingCount_le_of_lt_izar {fork : Base.Fork} (early : fork < .izar)
    (body : BeaconBlockBody Preset.mainnet fork) :
    blockSlashingCount body ≤ 2 ^ 17 + 2 ^ 4 := by
  have proposers := body.proposerSlashings.size_le_limit
  have attesters := body.attesterSlashings.size_le_limit
  have names : (body.attesterSlashings.data.toList.map fun slashing =>
      slashing.attestation1.attestingIndices.data.size).sum ≤
        body.attesterSlashings.data.size * maxAttesters Preset.mainnet fork := by
    have summed := List.sum_le_length_nsmul (body.attesterSlashings.data.toList.map fun slashing =>
      slashing.attestation1.attestingIndices.data.size) (maxAttesters Preset.mainnet fork) (by
        intro size member
        obtain ⟨slashing, -, rfl⟩ := List.mem_map.mp member
        exact slashing.attestation1.attestingIndices.size_le_limit)
    simpa using summed
  have most : (parameters Preset.mainnet fork).MAX_ATTESTER_SLASHINGS.toNat *
      maxAttesters Preset.mainnet fork ≤ 2 ^ 17 := by
    revert early
    cases fork <;> decide
  have limit : Preset.mainnet.MAX_PROPOSER_SLASHINGS.toNat = 2 ^ 4 := by decide
  have total := names.trans ((Nat.mul_le_mul_right _ attesters).trans most)
  unfold blockSlashingCount
  omega

/-- **Only the deposit requests of a valid block from Gloas can pass the observed limits.**

Their amounts in Gwei and their count can each pass.

Before Izar the body types bound the names of the slashings, and from Izar the signature cap does.

The body types also bound the withdrawal and the consolidation requests. -/
theorem ValidBlock.blockBounded_mainnetObserved {fork : Base.Fork}
    -- A state at a fork from Gloas on.
    {state : BeaconState Preset.mainnet fork} {gloas : .glamsterdam ≤ fork}
    -- The block is valid on the state.
    {block : BeaconBlock Preset.mainnet fork} (valid : ValidBlock config checks state gloas block)
    -- The blocks of Izar carry the tag `.pq`, and `.izar` marks a state inside its upgrade.
    (complete : fork ≠ .izar)
    -- The deposit requests bring in at most 200,000 ETH, with those of the deposit contract.
    (amount : blockDepositAmount block.body ≤ 2 * 10 ^ 14)
    -- They are at most `2^14 - 2`.
    (count : (block.body.parentExecutionRequests gloas).deposits.data.size ≤ 2 ^ 14 - 2) :
    -- The body of the block is within the observed limits of mainnet.
    BlockBounded BlockLimits.mainnetObserved block.body := by
  have early : ¬fork < .glamsterdam := Nat.not_lt_of_le gloas
  have consolidations := (block.body.parentExecutionRequests gloas).consolidations.size_le_limit
  have withdrawals := (block.body.parentExecutionRequests gloas).withdrawals.size_le_limit
  have registrations (heze : .hegota ≤ fork) :=
    ((block.body.parentExecutionRequests gloas).validatorPqRegistrations heze).bound
  have registrationLimit :
      Preset.mainnet.MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat = 2 ^ 10 := by decide
  have twoLimit : Preset.mainnet.MAX_CONSOLIDATION_REQUESTS_PER_PAYLOAD.toNat = 2 := by decide
  have sixteenLimit : Preset.mainnet.MAX_WITHDRAWAL_REQUESTS_PER_PAYLOAD.toNat = 16 := by decide
  refine ⟨amount, ?_, ?_, ?_, ?_⟩
  · simp only [blockDepositCount, early, ↓reduceDIte]
    exact Nat.zero_le _
  · simp only [blockLoadBound, blockDepositCount, blockRequestCount, early, gloas, and_false,
      ↓reduceDIte]
    change _ ≤ 2 ^ 14
    by_cases pq : .pq ≤ fork
    · have := registrations (Nat.le_trans (by decide) pq)
      simp only [pq, ↓reduceDIte]
      omega
    · simp only [pq, ↓reduceDIte]
      omega
  · by_cases izar : .izar ≤ fork
    · rw [BlockLimits.slashingsAt, ite_eq_left izar]
      refine blockSlashingCount_le_of_signatures (valid.votes.signatureCounts ?_)
      revert izar complete
      cases fork <;> decide
    · rw [BlockLimits.slashingsAt, ite_eq_right izar]
      exact blockSlashingCount_le_of_lt_izar (Nat.lt_of_not_le izar) _
  · simp only [blockWithdrawalRequests, gloas, ↓reduceDIte, Array.length_toList]
    change _ ≤ 16
    omega

/-- With the observed limits the budget of the attestations is at most 2.8 billion ETH. -/
private theorem attestationBudget_le_pqMainnetObserved
    (scheduled : config.RescheduledFrom Config.mainnet) (startEpoch : Nat) :
    attestationBudget config (RunStart.mainnetObserved startEpoch) BlockStep.pqMainnetObserved
      BlockLimits.mainnetObserved (171 * 10 ^ 15) 4015 ≤ 28 * 10 ^ 17 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := scheduled
  -- The bound reads no fork epoch and no start epoch.
  have deposit : depositChurnBound Config.mainnet = 256 * 10 ^ 9 := by decide
  have exit : exitChurnBound Preset.mainnet Config.mainnet (171 * 10 ^ 15) =
      171000129000000000 := by decide
  -- The slashings of one block count most before Izar, with 131,088 names at 2048 ETH each.
  have names : BlockLimits.mainnetObserved.slashingTop = 268468224 * 10 ^ 9 := by decide
  change 2 * (171 * 10 ^ 15) + 2 * 10 ^ 14 +
    2 * (53 * 10 ^ 15 + 739 * 10 ^ 15 + BlockLimits.mainnetObserved.slashingTop) +
    (53 * 10 ^ 15 + 4015 * depositChurnBound Config.mainnet) +
    max (53 * 10 ^ 15) (exitChurnBound Preset.mainnet Config.mainnet (171 * 10 ^ 15)) ≤ _
  rw [deposit, exit, names]
  decide

/-- **With the observed limits the rewards of one block fit 64 bits**, at each fork from Gloas.

The largest sum is at most `6.4 * 10^18`, and `2^64` is about `18.4 * 10^18`. -/
theorem blockRewardsFit_pqMainnetObserved (scheduled : config.RescheduledFrom Config.mainnet)
    (startEpoch : Nat) (fork : Base.Fork) (gloas : .glamsterdam ≤ fork) :
    BlockRewardsFit config (RunStart.mainnetObserved startEpoch) BlockStep.pqMainnetObserved
      BlockLimits.mainnetObserved (171 * 10 ^ 15) 4015 3321 fork := by
  -- At the scale 20512 of `BlockStep.pqMainnetAt` this fails.
  --
  -- There the last term alone is about `22.3 * 10^18`, above `2^64`.
  have budgetLe := attestationBudget_le_pqMainnetObserved scheduled startEpoch
  have load : (RunStart.mainnetObserved startEpoch).load +
      2 * BlockStep.pqMainnetObserved.allowance.load = 3400000 := by
    change 2700000 + 2 * 350000 = 3400000
    decide
  have izarCeiling : .izar ≤ fork → Preset.mainnet.baseRewardCeilingAt fork = 16579846144 := by
    intro izar
    rw [← baseRewardCeilingAt_pq_mainnet, Preset.baseRewardCeilingAt,
      Preset.mainnet.largestCapAt_of_izar izar, Preset.baseRewardCeilingAt,
      Preset.mainnet.largestCapAt_of_izar (by decide)]
  have earlyCeiling : fork < .izar → Preset.mainnet.baseRewardCeilingAt fork = 4144961536 := by
    intro before
    have root : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt = 31622 :=
      (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
    rw [Preset.mainnet.baseRewardCeilingAt_of_lt_izar before]
    simp only [Preset.baseRewardCeiling, root]
    decide
  -- Before PQ a block has at most `8 * 131072` attesters, and from PQ at most 1024.
  have early : ¬.pq ≤ fork → attesterCap Preset.mainnet fork = 1048576 ∧
      blockScale fork 3321 = 1 := by
    intro before
    refine ⟨?_, ite_eq_right before⟩
    revert before gloas
    cases fork <;> decide
  have notPq : fork < .izar → ¬.pq ≤ fork := fun before =>
    Nat.not_le_of_lt (Nat.lt_trans before (by decide))
  refine ⟨?_, fun before => ?_, fun before => ?_⟩
  · by_cases pq : .pq ≤ fork
    · have cap : attesterCap Preset.mainnet fork = 1024 := (ite_eq_left pq).trans (by decide)
      rw [cap, izarCeiling (Nat.le_trans (by decide) pq), blockScale, ite_eq_left pq]
      omega
    · obtain ⟨cap, scale⟩ := early pq
      rw [cap, scale]
      by_cases izar : .izar ≤ fork
      · rw [izarCeiling izar]
        omega
      · rw [earlyCeiling (Nat.lt_of_not_le izar)]
        omega
  · rw [load, earlyCeiling before]
    omega
  · obtain ⟨cap, scale⟩ := early (notPq before)
    rw [cap, scale, earlyCeiling before]
    omega

/-- An assumed bound, in Gwei, on what the builders hold at the start plus all they receive.

They receive it by the builder deposits of the blocks.

It is 100 times 128 million ETH, and below `2^64`.

A builder can withdraw ETH and deposit it again, so the supply of ETH gives no bound by itself.

To pass it, builders must deposit about 99,600 ETH on average in each slot of 4015 epochs. -/
def builderEtherMainnetObserved : Nat := 100 * (128 * 10 ^ 6 * 10 ^ 9)

/-- **A list of valid blocks is accepted within the observed limits of mainnet**, over 4015 epochs.

The numbers of the scenario are discharged.

The 5 million ETH and the 350,000 requests below are limits of the scenario, not of the protocol. -/
theorem exists_scenarioChain_of_valid_pqMainnetObserved
    {engine : ∀ fork, ExecutionEngine Preset.mainnet fork} {startEpoch blocks : Nat}
    {forked : ForkedBeaconState Preset.mainnet} {ether : Nat}
    {items : List ((fork : Base.Fork) × SignedBeaconBlock Preset.mainnet fork)}
    {validateResult : Bool}
    -- The configuration is mainnet with any fork epochs.
    (scheduled : config.RescheduledFrom Config.mainnet)
    -- The chain starts at epoch `2^40` or earlier.
    (early : startEpoch ≤ 2 ^ 40)
    -- The first state has the facts of a chain, and room for the builders and the withdrawals.
    (holds : ChainHolds config (RunStart.mainnetObserved startEpoch) BlockStep.pqMainnetObserved
      (171 * 10 ^ 15) startEpoch blocks forked.state)
    --
    -- `ether` bounds what the builders hold, and at Fulu what the pending deposits can give them.
    (anchor : AnchorRoom (2 ^ 39) (2 ^ 63) ether (171 * 10 ^ 15) forked)
    -- Before Gloas, `ether` is at least `171 * 10^15`, the budget of the chain facts.
    (waiting : forked.fork < .glamsterdam → 171 * 10 ^ 15 ≤ ether)
    -- The bound is far above the 128,512 slots of 4016 epochs.
    (few : items.length ≤ 2 ^ 32)
    -- The builders hold and receive at most 100 times 128 million ETH.
    (etherLe : ether + (items.map fun signed => blockBuilderDeposits signed.2.message.body).sum ≤
      builderEtherMainnetObserved)
    -- All blocks together deposit at most 5 million ETH and carry at most 350,000 requests.
    (spentLe : (items.map fun signed => blockSpend signed.2.message.body).foldl (· + ·) 0 ≤
      BlockStep.pqMainnetObserved.allowance)
    -- Each block is at most 4015 epochs after the first epoch.
    (within : ∀ signed ∈ items, signed.2.message.slot.toNat /
      Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 4015)
    -- Each block is valid after the ones before it.
    (valid : ValidBlocks config BlockLimits.mainnetObserved (16 * 10 ^ 9) checks engine
      validateResult items forked) :
    -- The transition accepts every block of the list and reaches `last`.
    ∃ last, items.foldlM (fun state signed => do
        let after ← stateTransitionAcross config checks (engine signed.1) state signed.2
          validateResult
        return ⟨signed.1, after⟩) forked = .ok last ∧
      -- The run is a history of blocks within the observed limits, as the scenario records it.
      ScenarioChainAboveFloor config BlockLimits.mainnetObserved (16 * 10 ^ 9) checks forked
        items.length ((items.map fun signed => blockSpend signed.2.message.body).foldl (· + ·) 0)
        last := by
  have deposits : Preset.mainnet.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat = 64 := by decide
  have withdrawals : Preset.mainnet.MAX_WITHDRAWALS_PER_PAYLOAD.toNat = 16 := by decide
  have accepted := exists_scenarioChain_of_valid scheduled
    (scenarioNumbers_pqMainnetObserved early .pq)
    (blockRewardsFit_pqMainnetObserved scheduled startEpoch) holds .start anchor
    (fun fulu => ⟨by change 2700000 + 2 * 350000 ≤ 2 ^ 39; decide, waiting fulu⟩)
    (by rw [deposits]; omega) (by rw [withdrawals]; omega)
    (Nat.lt_of_le_of_lt etherLe (by decide)) spentLe within valid
  rwa [Nat.zero_add] at accepted

end EthLib.Consensus
