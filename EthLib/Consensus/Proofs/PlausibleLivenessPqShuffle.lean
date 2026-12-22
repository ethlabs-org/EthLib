module

public import EthLib.Consensus.Proofs.PlausibleLivenessPq
public import EthLib.Consensus.Proofs.HonestCoreQuorumLight

/-!
# Plausible liveness from PQ, with the actual committees of the last slot

`plausible_liveness_pq` takes the honest core quorum as a premise.

This companion derives that premise from a margin that charges the excluded stake exactly.

The excluded stake is the core's stake in the actual committees of each continuation's last slot.

That stake depends on the shuffle, so the margin is a property of the run, not a guarantee.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Models Serialization.Ssz DirectSafety DirectSafety.Apriori

variable {preset : Preset} {config : Config}

open Classical in
/-- **Plausible liveness from PQ, with the excluded stake of the actual shuffle.**

It is `plausible_liveness_pq` with `quorum` derived from a margin on the actual committees.

The result depends on the shuffle: no premise here makes the margin hold, so it is not guaranteed.
-/
theorem plausible_liveness_pq_of_actual_shuffle
    [∀ fork, LawfulSszProjection (BeaconState preset fork)]
    [∀ fork, LawfulSszType (BeaconBlockBody preset fork)]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (roots : preset.RootsReachPreviousEpoch)
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    (inclusion : preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ 1)
    (committeesPositive : 0 < preset.MAX_COMMITTEES_PER_SLOT)
    (signatureBudget : preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ≤
      preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat)
    (wide : preset.baseRewardCeiling * 2 ^ 26 < 2 ^ 64)
    (seedLookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {g : ForkedBeaconState preset} {x : BeaconState preset .pq}
    (shared : Run config .bls g ⟨.pq, x⟩)
    (genesis : Genesis (config := config) (checks := .bls) g)
    (late : 1 ≤ (getCurrentEpoch x).toNat)
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey}
    (unslashed : ∀ i ∈ honest, (x.validators.data[i.toNat]?).map (·.slashed) = some false)
    {old : Set (ValidatorIndex × AttestationData)}
    (safe : ∀ i ∈ honest, ¬SlashableIn old i)
    (fresh : ∀ i ∈ honest, ∀ data, (i, data) ∈ old →
      data.source.epoch ≤ x.currentJustifiedCheckpoint.epoch ∧
        data.target.epoch ≤ getCurrentEpoch x)
    {proposals : Set Slot} {gap : Nat}
    (covered : ∀ slot : Slot,
      (getCurrentEpoch x).toNat < (computeEpochAtSlot preset slot).toNat →
      (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      (slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0 →
      ∃ proposal ∈ proposals, slot < proposal ∧
        computeEpochAtSlot preset proposal = computeEpochAtSlot preset slot ∧
        proposal.toNat ≤ slot.toNat + gap)
    (continuation : ∀ (t : BeaconState preset .pq) (run : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      run.Honest config honest payloadVote key → run.BlocksAt proposals →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
        ContinuationConditionsPq config honest payloadVote key proposals gap t)
    {R F : Nat}
    -- At each continuation's last slot of `e + 1` and `e + 2`, the core `C` is read at `t`.
    --
    -- The core's stake rises from `x` to `t` by at most `R`, and its honest stake falls by `F`.
    --
    -- `HonestCoreQuorumLight` charges `topStake` in the margin, which does not read the shuffle.
    (rises : ∀ (t : BeaconState preset .pq) (run : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      run.Honest config honest payloadVote key → run.BlocksAt proposals →
      (getCurrentEpoch x).toNat < (getCurrentEpoch t).toNat →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      (t.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ (attestingSet : AttestingSet preset),
        getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet →
        stake (fun index => balanceAt t index.toNat) attestingSet.core.data.toList.toFinset ≤
          stake (fun index => balanceAt x index.toNat) attestingSet.core.data.toList.toFinset +
            R)
    (falls : ∀ (t : BeaconState preset .pq) (run : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      run.Honest config honest payloadVote key → run.BlocksAt proposals →
      (getCurrentEpoch x).toNat < (getCurrentEpoch t).toNat →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      (t.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ (attestingSet : AttestingSet preset),
        getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet →
        stake (fun index => balanceAt x index.toNat)
            (honest.filter (· ∈ attestingSet.core.data)) ≤
          stake (fun index => balanceAt t index.toNat)
            (honest.filter (· ∈ attestingSet.core.data)) + F)
    -- The margin charges `stake_t(C ∩ T)` for the last slot's actual committees `T`.
    (margin : ∀ (t : BeaconState preset .pq) (run : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      run.Honest config honest payloadVote key → run.BlocksAt proposals →
      (getCurrentEpoch x).toNat < (getCurrentEpoch t).toNat →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      (t.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ (attestingSet : AttestingSet preset),
        getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet →
      ∀ committees : List (Array ValidatorIndex), (List.range
          (getCommitteeCountPerSlot t (getCurrentEpoch t)).toNat).mapM
        (fun position => getBeaconCommittee t t.slot position.toUInt64) = .ok committees →
      2 * stake (fun index => balanceAt x index.toNat) attestingSet.core.data.toList.toFinset +
          2 * R + 3 * F +
          3 * stake (fun index => balanceAt t index.toNat)
            (attestingSet.core.data.toList.toFinset ∩
              (committees.flatMap Array.toList).toFinset) ≤
        3 * stake (fun index => balanceAt x index.toNat)
          (honest.filter (· ∈ attestingSet.core.data))) :
    (∃ (y : ForkedBeaconState preset) (run : Run config .bls ⟨.pq, x⟩ y),
      run.Honest config honest payloadVote key ∧ (∀ vote ∈ run.votes, vote.1 ∈ honest) ∧
      y.state.finalizedCheckpoint.epoch.toNat = (getCurrentEpoch x).toNat + 1 ∧
      x.currentJustifiedCheckpoint.epoch < y.state.finalizedCheckpoint.epoch ∧
      (∀ i ∈ honest, ¬SlashableIn (old ∪ run.votes) i) ∧
      ∀ k ∈ [1, 2], ∃ (z : ForkedBeaconState preset) (start : Run config .bls ⟨.pq, x⟩ z)
        (rest : Run config .bls z y), start.append rest = run ∧
        start.Honest config honest payloadVote key ∧
        (getCurrentEpoch z.state).toNat = (getCurrentEpoch x).toNat + k ∧
        (z.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 ∧ CoreTargetQuorum z) ∨
    ∃ (t : BeaconState preset .pq) (run : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      run.Honest config honest payloadVote key ∧ VoteDataCollide payloadVote t :=
  plausible_liveness_pq apart periodFits roots gloasRoots increment scaled incrementLe
    inclusion committeesPositive signatureBudget wide seedLookahead shared genesis late
    unslashed safe fresh covered continuation
    fun t run honestRun blocks low high last attestingSet read committees committeesOk =>
      quorum_of_margin_excluded
        (fun _ member => by simpa using (Finset.mem_filter.mp member).2)
        (rises t run honestRun blocks low high last attestingSet read)
        (falls t run honestRun blocks low high last attestingSet read) le_rfl
        (margin t run honestRun blocks low high last attestingSet read committees committeesOk)

end EthLib.Consensus
