module

public import EthLib.Consensus.Proofs.PlausibleLiveness
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.PlausibleLivenessSteps
import EthLib.Consensus.Proofs.Transition.RunKept

/-!
# Proofs: plausible liveness of the beacon chain from PQ

From PQ only the core of the current epoch counts toward justification.

Honest validators with two thirds of the core's stake, and honest proposers that carry their votes,
justify two epochs and finalize the first (pq-orbit-swarm task 414).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Models Serialization.Ssz DirectSafety DirectSafety.Apriori

variable {preset : Preset} {config : Config}

/-! ## The voters that count -/

open Classical in
/-- The honest validators outside the orbit of the current epoch of a state. -/
noncomputable def coreVoters (honest : Finset ValidatorIndex) {fork : Fork}
    (state : BeaconState preset fork) : Finset ValidatorIndex :=
  honest.filter fun index => ¬InCurrentOrbit state index

/-- Within one epoch, steps that keep `RunKept` keep the orbit of the epoch. -/
theorem inCurrentOrbit_of_runKept {fork : Fork} {s w : BeaconState preset fork}
    (kept : RunKept s w) (same : getCurrentEpoch w = getCurrentEpoch s) (index : ValidatorIndex) :
    InCurrentOrbit w index ↔ InCurrentOrbit s index := by
  -- The run stays in the epoch, so it writes no slot of the ring.
  have apart : RingApart s w (getCurrentEpoch s) := by
    intro c low high
    rw [same] at high
    exact absurd (UInt64.lt_of_le_of_lt low high) (UInt64.lt_irrefl _)
  unfold InCurrentOrbit
  rw [same]
  constructor
  · rintro ⟨pq, attestingSet, read, member⟩
    exact ⟨pq, attestingSet, (kept.attesting pq _ apart).symm.trans read, member⟩
  · rintro ⟨pq, attestingSet, read, member⟩
    exact ⟨pq, attestingSet, (kept.attesting pq _ apart).trans read, member⟩

open Classical in
/-- Within one epoch, the honest voters outside the orbit stay the same. -/
theorem coreVoters_of_runKept {fork : Fork} {s w : BeaconState preset fork}
    (kept : RunKept s w) (same : getCurrentEpoch w = getCurrentEpoch s)
    (honest : Finset ValidatorIndex) : coreVoters honest w = coreVoters honest s := by
  unfold coreVoters
  ext index
  simp only [Finset.mem_filter, inCurrentOrbit_of_runKept kept same index]

open Classical in
/-- An honest block of PQ gathers the votes of each honest voter outside the orbit.

Those voters of the gap must fit the signature cap. -/
theorem gathersVotes_of_gathersVotesPq {fork : Fork} {state after : BeaconState preset fork}
    {honest : Finset ValidatorIndex} {gap : Nat}
    (gathers : GathersVotesPq honest gap state after)
    (fits : ((gapVoters honest gap state).filter fun member =>
        ¬InCurrentOrbit state member).card ≤ preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat) :
    GathersVotes (coreVoters honest state) gap state after := by
  intro altair slot epoch before within index members inside committee member seat counted
  obtain ⟨isHonest, outside⟩ := Finset.mem_filter.mp counted
  exact (gathers altair).2 fits member (Finset.mem_filter.mpr
    ⟨isHonest, slot, index, members, epoch, before, within, inside, committee, seat⟩) outside

/-- The core and the orbit of a set with no repeated member share none. -/
theorem not_mem_orbit_of_mem_core {attestingSet : AttestingSet preset}
    (nodup : attestingSet.members.Nodup) {index : ValidatorIndex}
    (core : index ∈ attestingSet.core.data) : index ∉ attestingSet.orbit.data := by
  intro orbit
  have whole := (List.mergeSort_perm _ _).nodup_iff.mp nodup
  exact List.disjoint_of_nodup_append whole (Array.mem_toList_iff.mpr core)
    (Array.mem_toList_iff.mpr orbit)

/-! ## An honest proposal at PQ -/

/-- No fork follows PQ, so no upgrade is due at a PQ state. -/
theorem upgradeDue_pq (state : BeaconState preset .pq) :
    upgradeDue config ⟨.pq, state⟩ = false := by
  simp [upgradeDue, Config.nextFork]

/-- The honest vote data of two slots of the epoch before a state differ but have one root. -/
def VoteDataCollide (payloadVote : Slot → UInt64) (state : BeaconState preset .pq) : Prop :=
  ∃ (slot other : Slot) (data otherData : AttestationData) (root : Root),
    computeEpochAtSlot preset slot = getCurrentEpoch state ∧ slot < state.slot ∧
    computeEpochAtSlot preset other = getCurrentEpoch state ∧ other < state.slot ∧
    IsVoteData payloadVote state slot data ∧ IsVoteData payloadVote state other otherData ∧
    data ≠ otherData ∧ SszType.hashTreeRoot data = .ok root ∧
      SszType.hashTreeRoot otherData = .ok root

open Classical in
/-- The facts at a PQ state that an honest proposal of `exists_honestBlock_gathersVotesPq` reads.

The honest voters of the gap outside the orbit also fit the signature cap. -/
structure PqProposalConditions (config : Config) (honest : Finset ValidatorIndex)
    (payloadVote : Slot → UInt64) (key : ValidatorIndex → Signatures.SecretKey) (gap : Nat)
    (state : BeaconState preset .pq) : Prop where
  /-- The proposer is honest and meets the conditions of its proposal. -/
  propose : ∃ (budget scoreBound scale : Nat) (proposer : ValidatorIndex),
    getBeaconProposerIndex state = .ok proposer ∧ proposer ∈ honest ∧
    ProposalConditions config honest payloadVote key budget scoreBound gap state proposer ∧
    state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat ∧ BaseRewardRoom state ∧
    AttestingSetsWellFormed state ∧ AttestingSetHeld state (getCurrentEpoch state) ∧
    AttestingSetHeld state (getPreviousEpoch state) ∧
    OrbitScaleFitAt state (by decide) (getPreviousEpoch state) scale ∧
    OrbitScaleFitAt state (by decide) (getCurrentEpoch state) scale ∧
    budget + preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
      (64 * (preset.baseRewardCeiling * max 1 scale)) / 448 +
        preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
          (64 * (preset.baseRewardCeiling * max 1 scale)) < 2 ^ 64 ∧
    state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧
    (∃ (leaves : Cryptography.Xmss.SingleTree.KeyLeaves) (privkey : Bytes32)
      (leafIndex : UInt64),
      packBytes (getValidatorXmssPubkey state (by decide) proposer) =
          Cryptography.Xmss.SingleTree.encodePublicKey
            (Cryptography.Xmss.SingleTree.publicKey privkey leaves) ∧
      ∀ block : BeaconBlock preset .pq, HonestBlock config state (key proposer) block →
        ∀ root, ∃ signature, getBlockXmssSignature config state (by decide)
          { block with stateRoot := root } leaves privkey leafIndex = .ok signature) ∧
    ∀ (slot : Slot) (index : CommitteeIndex) (members : Array ValidatorIndex)
      (member : ValidatorIndex),
      computeEpochAtSlot preset slot = getCurrentEpoch state → slot < state.slot →
      state.slot.toNat ≤ slot.toNat + gap →
      index < getCommitteeCountPerSlot state (getCurrentEpoch state) →
      getBeaconCommittee state slot index = .ok members → member ∈ members → member ∈ honest →
      ∀ root, IsVoteRoot config payloadVote state slot 0 root → ∃ signature,
        leanXmssVerify (getValidatorXmssPubkey state (by decide) member)
          (pqSigningMessage root) signature = true
  /-- The honest voters of the gap outside the orbit fit the signature cap. -/
  coreFits : ((gapVoters honest gap state).filter fun member =>
    ¬InCurrentOrbit state member).card ≤ preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat

/-- An honest proposal at PQ gathers the votes of the honest voters of the gap outside the orbit.

The honest vote data of the epoch must not collide under `hash_tree_root`. -/
theorem exists_honestBlock_gathersCoreVotes [LawfulSszType (BeaconBlockBody preset .pq)]
    [LawfulSszProjection (BeaconState preset .pq)] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    {gap : Nat}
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
    {state : BeaconState preset .pq} {honest : Finset ValidatorIndex}
    {payloadVote : Slot → UInt64} {key : ValidatorIndex → Signatures.SecretKey}
    (fresh : state.latestBlockHeader.slot < state.slot)
    (conditions : PqProposalConditions config honest payloadVote key gap state)
    (distinct : ¬VoteDataCollide payloadVote state) :
    ∃ (after : BeaconState preset .pq) (engine : ExecutionEngine preset .pq)
      (signed : SignedBeaconBlock preset .pq) (due : upgradeDue config ⟨.pq, state⟩ = false)
      (ok : applySignedBlock config .bls engine state signed true = .ok after),
      (Step.block engine signed due ok).Honest config honest payloadVote key ∧
        GathersVotes (coreVoters honest state) gap state after := by
  obtain ⟨budget, scoreBound, scale, proposer, proposed, honestProposer, proposal, inTree, room,
    sets, held, previousHeld, fitPrevious, fitCurrent, signerRoom, committeeRoom, xmssSigns,
    xmssVotes⟩ := conditions.propose
  rcases exists_honestBlock_gathersVotesPq apart periodFits roots gloasRoots increment scaled
      incrementLe inclusion committeesPositive signatureBudget proposed honestProposer fresh
      (upgradeDue_pq state) proposal inTree room sets held previousHeld fitPrevious fitCurrent
      wide signerRoom committeeRoom xmssSigns xmssVotes with
    ⟨after, engine, signed, due, ok, honestStep, gathers⟩ | collide
  · exact ⟨after, engine, signed, due, ok, honestStep,
      gathersVotes_of_gathersVotesPq gathers conditions.coreFits⟩
  · exact absurd collide distinct

/-! ## One epoch of the continuation -/

/-- An honest continuation through a PQ epoch gathers the core votes of all its slots but the last.

It is `exists_epochContinuation` at PQ, with the honest proposals of
`exists_honestBlock_gathersCoreVotes`.

The voters that count are the honest validators outside the orbit of the epoch.

At each slot of a proposal the state meets `PqProposalConditions`, and no vote data collide. -/
theorem exists_epochStagePq [LawfulSszType (BeaconBlockBody preset .pq)]
    [LawfulSszProjection (BeaconState preset .pq)] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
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
    {s : BeaconState preset .pq} {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {proposals : Set Slot} {gap : Nat}
    (first : s.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0)
    (fresh : s.latestBlockHeader.slot < s.slot)
    (slots : ∀ (w : ForkedBeaconState preset) (run : Run config .bls ⟨.pq, s⟩ w),
      run.Honest config honest payloadVote key → run.BlocksAt proposals →
      getCurrentEpoch w.state = getCurrentEpoch s →
        ∃ next, advanceSlotAcross config .bls w = .ok next)
    (covered : ∀ slot : Slot, computeEpochAtSlot preset slot = getCurrentEpoch s →
      (slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0 →
      ∃ proposal ∈ proposals, slot < proposal ∧
        computeEpochAtSlot preset proposal = getCurrentEpoch s ∧
        proposal.toNat ≤ slot.toNat + gap)
    (conditions : ∀ (t : BeaconState preset .pq) (run : Run config .bls ⟨.pq, s⟩ ⟨.pq, t⟩),
      run.Honest config honest payloadVote key → run.BlocksAt proposals →
      getCurrentEpoch t = getCurrentEpoch s → t.slot ∈ proposals →
      t.latestBlockHeader.slot < t.slot →
        PqProposalConditions config honest payloadVote key gap t ∧
          ¬VoteDataCollide payloadVote t) :
    ∃ (z : ForkedBeaconState preset) (run : Run config .bls ⟨.pq, s⟩ z),
      run.Honest config honest payloadVote key ∧ run.BlocksAt proposals ∧ z.fork = .pq ∧
      getCurrentEpoch z.state = getCurrentEpoch s ∧
      (z.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 ∧
      z.state.latestBlockHeader.slot ≤ z.state.slot ∧
      z.state.currentJustifiedCheckpoint = s.currentJustifiedCheckpoint ∧
      z.state.justificationBits = s.justificationBits ∧
      VotesGathered (coreVoters honest s) z.state := by
  refine exists_epochContinuation (s := ⟨.pq, s⟩) (voters := coreVoters honest s) positive apart
    (show Fork.altair ≤ Fork.pq by decide) first fresh slots covered ?_
  intro fork w run honestRun blocksRun same proposed fresh'
  -- From PQ the run stays on its fork and keeps the orbit of the epoch.
  obtain ⟨t, reached, kept⟩ := runKept_of_pq (Nat.le_refl _) run
  cases reached
  obtain ⟨proposal, distinct⟩ := conditions t run honestRun blocksRun same proposed fresh'
  obtain ⟨after, engine, signed, due, ok, honestStep, gathers⟩ :=
    exists_honestBlock_gathersCoreVotes apart periodFits roots gloasRoots increment scaled
      incrementLe inclusion committeesPositive signatureBudget wide fresh' proposal distinct
  rw [coreVoters_of_runKept kept same] at gathers
  exact ⟨after, engine, signed, due, ok, honestStep, gathers⟩

/-! ## The justification test at the end of a PQ epoch -/

open Classical in
/-- At the last slot of a PQ epoch, the honest core members outside that slot count.

The honest voters outside the orbit hold their target votes for every other slot.

Each honest core member is unslashed.

The honest core members outside the committees of the last slot hold two thirds of the core's
stake (`quorum`).

Then they are among the indices that justification counts, and they meet its quorum. -/
theorem exists_counted_quorumPq {z : BeaconState preset .pq} {honest : Finset ValidatorIndex}
    {attestingSet : AttestingSet preset}
    (setOk : getAttestingSet z (by decide) (getCurrentEpoch z) = .ok attestingSet)
    (nodup : attestingSet.members.Nodup)
    (last : (z.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    (shuffleRoom : (getActiveValidatorIndices z (getCurrentEpoch z)).length *
      ((getCommitteeCountPerSlot z (getCurrentEpoch z)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64)
    {committees : List (Array ValidatorIndex)}
    (committeesOk : (List.range (getCommitteeCountPerSlot z (getCurrentEpoch z)).toNat).mapM
      (fun position => getBeaconCommittee z z.slot position.toUInt64) = .ok committees)
    (gathered : VotesGathered (coreVoters honest z) z)
    (unslashed : ∀ i ∈ honest, i ∈ attestingSet.core.data →
      (z.validators.data[i.toNat]?).map (·.slashed) = some false)
    (quorum : 2 * stake (fun index => balanceAt z index.toNat) attestingSet.core.data.toList.toFinset ≤
      3 * stake (fun index => balanceAt z index.toNat)
        (honest.filter (· ∈ attestingSet.core.data) \ (committees.flatMap Array.toList).toFinset)) :
    (∀ indices, justificationTargetIndices z (getCurrentEpoch z) = .ok indices →
        honest.filter (· ∈ attestingSet.core.data) \ (committees.flatMap Array.toList).toFinset ⊆
          indices.toFinset) ∧
      2 * stake (fun index => balanceAt z index.toNat)
          (justificationVoters z (getCurrentEpoch z)).toFinset ≤
        3 * stake (fun index => balanceAt z index.toNat)
          (honest.filter (· ∈ attestingSet.core.data) \ (committees.flatMap Array.toList).toFinset) := by
  -- An honest core member is outside the orbit, so it counts among the voters.
  have outside : ∀ i ∈ honest.filter (· ∈ attestingSet.core.data), i ∈ coreVoters honest z := by
    intro i member
    obtain ⟨isHonest, core⟩ := Finset.mem_filter.mp member
    refine Finset.mem_filter.mpr ⟨isHonest, ?_⟩
    rintro ⟨pq, other, read, orbit⟩
    rw [setOk, Except.ok.injEq] at read
    subst read
    exact not_mem_orbit_of_mem_core nodup core orbit
  have gatheredCore : VotesGathered (honest.filter (· ∈ attestingSet.core.data)) z :=
    fun altair slot epoch notLast index members inside committee member seat counted =>
      gathered altair slot epoch notLast index members inside committee member seat
        (outside member counted)
  -- The core is part of the attesting set, whose members are the active validators.
  have active : ∀ i ∈ honest.filter (· ∈ attestingSet.core.data),
      i ∈ getActiveValidatorIndices z (getCurrentEpoch z) := by
    intro i member
    have core := (Finset.mem_filter.mp member).2
    simp only [getActiveValidatorIndices, show Fork.pq ≤ Fork.pq from Nat.le_refl _, ↓reduceDIte,
      setOk, AttestingSet.members, List.mem_mergeSort, List.mem_append]
    exact .inl (Array.mem_toList_iff.mpr core)
  have targets := targetIndices_of_votesGathered (by decide) last shuffleRoom gatheredCore active
    (fun i member => unslashed i (Finset.mem_filter.mp member).1 (Finset.mem_filter.mp member).2)
    committeesOk
  refine ⟨fun indices computed i member => ?_, ?_⟩
  · unfold justificationTargetIndices at computed
    simp only [show Fork.pq ≤ Fork.pq from Nat.le_refl _, ↓reduceDIte, bind_ok_iff] at computed
    obtain ⟨found, foundOk, attesters, attestersOk, final⟩ := computed
    rw [liftAccessor, setOk] at attestersOk
    cases attestersOk
    cases Except.ok.inj final
    have core := (Finset.mem_filter.mp (Finset.mem_sdiff.mp member).1).2
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp
      (targets found foundOk member), by simpa using core⟩)
  · have voters : justificationVoters z (getCurrentEpoch z) = attestingSet.core.data.toList := by
      simp [justificationVoters, setOk]
    rw [voters]
    exact quorum

end EthLib.Consensus
