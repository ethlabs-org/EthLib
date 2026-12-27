module

public import EthLib.Consensus.Proofs.PlausibleLiveness
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.PlausibleLivenessSteps
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.FfgSlotSteps
import EthLib.Consensus.Proofs.Transition.RunAttestingSets
import EthLib.Consensus.Proofs.Transition.RunKept
import EthLib.Consensus.Proofs.Transition.Totality.ShapeBlock

/-!
# Proofs: plausible liveness of the beacon chain from PQ

From PQ only the core of the current epoch counts toward justification.

Honest core members with two thirds of the core's stake justify two epochs.

Honest proposers carry their votes, and the first epoch is finalized (pq-orbit-swarm task 414).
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
  have whole := (Base.mergeSort_perm _ _).nodup_iff.mp nodup
  exact List.disjoint_of_nodup_append whole (Array.mem_toList_iff.mpr core)
    (Array.mem_toList_iff.mpr orbit)

/-! ## An honest proposal at PQ -/

/-- No fork follows PQ, so no upgrade is due at a PQ state. -/
theorem upgradeDue_pq (state : BeaconState preset .pq) :
    upgradeDue config ⟨.pq, state⟩ = false := by
  simp [upgradeDue, Config.nextConsensusFork]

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
      (64 * (preset.baseRewardCeilingAt .pq * max 1 scale)) / 448 +
        preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
          (64 * (preset.baseRewardCeilingAt .pq * max 1 scale)) < 2 ^ 64 ∧
    state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 ∧
    (∃ (leaves : Cryptography.Xmss.SingleTree.KeyLeaves) (privkey : Bytes32)
      (leafIndex : UInt64),
      bytesOfVector (getValidatorXmssPubkey state (by decide) proposer) =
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

The honest vote data of the epoch must not collide under `hash_tree_root`.

`PqProposalConditions` asks that the honest votes verify (`HonestVotersSign.votesVerify`). -/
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
    (wide : preset.baseRewardCeilingAt .pq * 2 ^ 26 < 2 ^ 64)
    {state : BeaconState preset .pq} {honest : Finset ValidatorIndex}
    {payloadVote : Slot → UInt64} {key : ValidatorIndex → Signatures.SecretKey}
    (fresh : state.latestBlockHeader.slot < state.slot)
    (conditions : PqProposalConditions config honest payloadVote key gap state)
    -- Each stored maximum is at most the largest one that a request can set.
    (storedBound : ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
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
      (upgradeDue_pq state) proposal inTree room storedBound sets held previousHeld fitPrevious
      fitCurrent wide signerRoom committeeRoom xmssSigns xmssVotes with
    ⟨after, engine, signed, due, ok, honestStep, gathers⟩ | collide
  · exact ⟨after, engine, signed, due, ok, honestStep,
      gathersVotes_of_gathersVotesPq gathers conditions.coreFits⟩
  · exact absurd collide distinct

/-! ## One epoch of the continuation -/

/-- An honest continuation through a PQ epoch gathers the core votes of all its slots but the last.

It is `exists_epochContinuation` at PQ, with honest proposals.

Each proposal is that of `exists_honestBlock_gathersCoreVotes`.

The voters that count are the honest validators outside the orbit of the epoch.

At each slot of a proposal the state meets `PqProposalConditions`, and no vote data collide.

`HonestVotersSign.votesVerify` gives the condition on the votes, for voters that sign them. -/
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
    (wide : preset.baseRewardCeilingAt .pq * 2 ^ 26 < 2 ^ 64)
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
          ¬VoteDataCollide payloadVote t)
    -- Each state that a run from `s` reaches stores each maximum at most the Izar cap.
    (storedBound : ∀ (t : BeaconState preset .pq) (_run : Run config .bls ⟨.pq, s⟩ ⟨.pq, t⟩),
      ∀ v ∈ t.validators.data, v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) :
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
      incrementLe inclusion committeesPositive signatureBudget wide fresh' proposal
      (storedBound t run) distinct
  rw [coreVoters_of_runKept kept same] at gathers
  exact ⟨after, engine, signed, due, ok, honestStep, gathers⟩

/-! ## The justification test at the end of a PQ epoch -/

open Classical in
/-- At the last slot of a PQ epoch, the honest core members outside that slot count.

The honest voters outside the orbit hold their target votes for every other slot.

Each honest core member is unslashed.

Without the committees of the last slot, the honest core members hold two thirds (`quorum`).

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
    (quorum : 2 * stake (fun index => balanceAt z index.toNat)
        attestingSet.core.data.toList.toFinset ≤
      3 * stake (fun index => balanceAt z index.toNat)
        (honest.filter (· ∈ attestingSet.core.data) \ (committees.flatMap Array.toList).toFinset)) :
    (∀ indices, justificationTargetIndices z (getCurrentEpoch z) = .ok indices →
        honest.filter (· ∈ attestingSet.core.data) \ (committees.flatMap Array.toList).toFinset ⊆
          indices.toFinset) ∧
      2 * stake (fun index => balanceAt z index.toNat)
          (justificationVoters z (getCurrentEpoch z)).toFinset ≤
        3 * stake (fun index => balanceAt z index.toNat)
          (honest.filter (· ∈ attestingSet.core.data) \
            (committees.flatMap Array.toList).toFinset) := by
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
      setOk, AttestingSet.members_eq_mergeSort, List.mem_mergeSort, List.mem_append]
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

/-! ## Plausible liveness from PQ -/

/-- The conditions on a PQ state of the continuation.

The honest core quorum is a premise of `plausible_liveness_pq`, at the measured epochs. -/
structure ContinuationConditionsPq (config : Config) (honest : Finset ValidatorIndex)
    (payloadVote : Slot → UInt64) (key : ValidatorIndex → Signatures.SecretKey)
    (proposals : Set Slot) (gap : Nat) (t : BeaconState preset .pq) : Prop where
  /-- The slot step from the state succeeds. -/
  slot : ∃ next, advanceSlotAcross config .bls ⟨.pq, t⟩ = .ok next
  /-- The active validators times the committees of the current epoch fit in 64 bits. -/
  shuffleRoom : (getActiveValidatorIndices t (getCurrentEpoch t)).length *
    ((getCommitteeCountPerSlot t (getCurrentEpoch t)).toNat * preset.SLOTS_PER_EPOCH.toNat) <
      2 ^ 64
  /-- The committees of each slot of the current epoch have values. -/
  committees : ∀ slot : Slot, computeEpochAtSlot preset slot = getCurrentEpoch t →
    ∃ committees : List (Array ValidatorIndex), (List.range
        (getCommitteeCountPerSlot t (getCurrentEpoch t)).toNat).mapM
      (fun position => getBeaconCommittee t slot position.toUInt64) = .ok committees
  /-- The attesting set of the current epoch is held. -/
  held : AttestingSetHeld t (getCurrentEpoch t)
  /-- At a slot of a proposal after the latest block header, the proposal meets its conditions. -/
  propose : t.slot ∈ proposals → t.latestBlockHeader.slot < t.slot →
    PqProposalConditions config honest payloadVote key gap t

/-- At the end of an epoch, the core's timely-target stake is two thirds of the core's stake.

The read of the target indices succeeds; justification reads exactly these indices and this stake.

With a core of no stake both sides are 0. -/
def CoreTargetQuorum (z : ForkedBeaconState preset) : Prop :=
  ∃ indices, justificationTargetIndices z.state (getCurrentEpoch z.state) = .ok indices ∧
    2 * stake (fun index => balanceAt z.state index.toNat)
        (justificationVoters z.state (getCurrentEpoch z.state)).toFinset ≤
      3 * stake (fun index => balanceAt z.state index.toNat) indices.toFinset

/-- A successful slot step out of the last slot of a late epoch reads the epoch's target indices. -/
theorem justificationTargetIndices_ok_of_advance {z after : ForkedBeaconState preset}
    {checks : SignatureChecks} (altair : .altair ≤ z.fork)
    (advanced : advanceSlotAcross config checks z = .ok after)
    (last : (z.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    (late : GENESIS_EPOCH + 1 < getCurrentEpoch z.state) :
    ∃ indices, justificationTargetIndices z.state (getCurrentEpoch z.state) = .ok indices := by
  obtain ⟨cached, justified, computed, epoch, -, -, targets, -⟩ :=
    advanceSlotAcross_justification advanced last
  rcases processJustificationAndFinalization_reads computed with ⟨early, -⟩ |
    ⟨-, -, current, -, -, -, -, currentOk, -⟩
  · rw [epoch] at early
    exact absurd late (UInt64.not_lt.mpr early)
  · exact ⟨current, by rw [← targets altair, ← epoch]; exact currentOk⟩

/-- From the counted honest core, the core's timely-target stake meets the test. -/
theorem coreTargetQuorum_of_counted {z : ForkedBeaconState preset} {counted : Finset ValidatorIndex}
    (read : ∃ indices, justificationTargetIndices z.state (getCurrentEpoch z.state) = .ok indices)
    (inside : ∀ indices,
      justificationTargetIndices z.state (getCurrentEpoch z.state) = .ok indices →
      counted ⊆ indices.toFinset)
    (quorum : 2 * stake (fun index => balanceAt z.state index.toNat)
        (justificationVoters z.state (getCurrentEpoch z.state)).toFinset ≤
      3 * stake (fun index => balanceAt z.state index.toNat) counted) :
    CoreTargetQuorum z := by
  obtain ⟨indices, computed⟩ := read
  exact ⟨indices, computed,
    quorum.trans (Nat.mul_le_mul_left 3 (stake_mono (inside indices computed)))⟩

open Classical in
/-- **Plausible liveness of the beacon chain from PQ.**

A run from a genesis state `g` reaches a PQ state `x`, in an epoch `e` past the first.

This prefix can include pre-Izar blocks with attester slashings.

The specification's fork choice rejects such blocks during the EIP-8560 pause.

The honest continuation starts at `x`.

Every slot of `e + 1` and `e + 2` but the last of each has a proposal after it, within the gap.

`plausible_liveness_pq_of_votersSign` is the form for validators that sign with their own keys.

Take an honest run from `x` with blocks only at the slots of proposals.

Each of its PQ states up to `e + 2` meets `ContinuationConditionsPq`.

Those are honest proposals that meet `PqProposalConditions`.

At the last slots of `e + 1` and `e + 2`, the honest core quorum holds (`quorum`).

The honest validators are unslashed at `x`, and their old votes are as for the beacon chain.

Then a run from `x` by honest steps finalizes `e + 1`, above the current justified epoch at `x`.

Its votes are votes of honest validators, and no honest validator becomes slashable.

Prefixes of that run reach the last slots of `e + 1` and `e + 2`.

At each, the core's timely-target stake is two thirds of its stake (`CoreTargetQuorum`).

Or an honest run from `x` reaches two slots whose honest vote data collide under `hash_tree_root`.

The room here is the one inside `PqProposalConditions`.

On mainnet, with 1,024 signatures, the room holds for an orbit scale of at most 16,939.

That is with no budget; at a budget of `2^57` it is 16,806 (`signerRoom_mainnet`).

At 32 ETH per candidate and a budget of `2^57` Gwei, funding binds before signer room does.

The first pool that fails has about 17.2 million candidates outside the core.

That is about 551M ETH at 32 ETH each, and the `2^57` budget already fails at that stake.
-/
theorem plausible_liveness_pq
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
    (wide : preset.baseRewardCeilingAt .pq * 2 ^ 26 < 2 ^ 64)
    (seedLookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (caps : CapOrder preset)
    -- A run that crosses Izar needs Electra's largest effective balance to be at most Izar's.
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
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
    -- The honest core quorum, at the last slots of `e + 1` and `e + 2` only.
    --
    -- Without the committees of that slot, the honest core members hold two thirds of its stake.
    (quorum : ∀ (t : BeaconState preset .pq) (run : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      run.Honest config honest payloadVote key → run.BlocksAt proposals →
      (getCurrentEpoch x).toNat < (getCurrentEpoch t).toNat →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      (t.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ (attestingSet : AttestingSet preset),
        getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet →
      ∀ committees : List (Array ValidatorIndex), (List.range
          (getCommitteeCountPerSlot t (getCurrentEpoch t)).toNat).mapM
        (fun position => getBeaconCommittee t t.slot position.toUInt64) = .ok committees →
      2 * stake (fun index => balanceAt t index.toNat) attestingSet.core.data.toList.toFinset ≤
        3 * stake (fun index => balanceAt t index.toNat)
          (honest.filter (· ∈ attestingSet.core.data) \
            (committees.flatMap Array.toList).toFinset)) :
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
      run.Honest config honest payloadVote key ∧ VoteDataCollide payloadVote t := by
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := roots.twoSlots
    omega
  by_cases collide : ∃ (t : BeaconState preset .pq) (run : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      run.Honest config honest payloadVote key ∧ VoteDataCollide payloadVote t
  · exact .inr collide
  left
  have invariantX := Run.invariant (Genesis.invariant genesis) shared
  have setsX : AttestingSetsWellFormed x :=
    shared.attestingSetsWellFormed seedLookahead (.of_lt (by rw [genesis.phase0]; decide) _)
  -- Each state of an honest run from `x` is a PQ state that meets the conditions.
  have conditionsAt : ∀ (w : ForkedBeaconState preset) (run : Run config .bls ⟨.pq, x⟩ w),
      run.Honest config honest payloadVote key → run.BlocksAt proposals →
      (getCurrentEpoch w.state).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∃ t, w = ⟨.pq, t⟩ ∧
        ContinuationConditionsPq config honest payloadVote key proposals gap t := by
    intro w run honestRun blocksRun high
    obtain ⟨t, rfl, -⟩ := runKept_of_pq (Nat.le_refl _) run
    exact ⟨t, rfl, continuation t run honestRun blocksRun high⟩
  -- Empty slots lead from `x` to the first slot of the next epoch.
  obtain ⟨s1, r1, honest1, none1, epoch1, first1, fresh1⟩ :=
    exists_slotsContinuation (honest := honest) (key := key) (payloadVote := payloadVote) positive
      (headerSlot_le_of_run genesis shared) fun w run none same => by
        obtain ⟨t, rfl, conditions⟩ := conditionsAt w run (run.honest_of_blockCount none)
          (run.blocksAt_of_blockCount none) (by rw [same]; exact Nat.le_add_right _ _)
        exact conditions.slot
  have blocks1 : r1.BlocksAt proposals := r1.blocksAt_of_blockCount none1
  obtain ⟨t1, rfl, -⟩ := runKept_of_pq (Nat.le_refl _) r1
  replace epoch1 : (getCurrentEpoch t1).toNat = (getCurrentEpoch x).toNat + 1 := epoch1
  -- One PQ epoch of the continuation from a first state reached from `x`.
  have stage : ∀ (t : BeaconState preset .pq) (pre : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      pre.Honest config honest payloadVote key → pre.BlocksAt proposals →
      (getCurrentEpoch x).toNat < (getCurrentEpoch t).toNat →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      t.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 → t.latestBlockHeader.slot < t.slot →
      ∃ (z : ForkedBeaconState preset) (run : Run config .bls ⟨.pq, t⟩ z),
        run.Honest config honest payloadVote key ∧ run.BlocksAt proposals ∧ z.fork = .pq ∧
        getCurrentEpoch z.state = getCurrentEpoch t ∧
        (z.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 ∧
        z.state.latestBlockHeader.slot ≤ z.state.slot ∧
        z.state.currentJustifiedCheckpoint = t.currentJustifiedCheckpoint ∧
        z.state.justificationBits = t.justificationBits ∧
        VotesGathered (coreVoters honest t) z.state := by
    intro t pre honestPre blocksPre low high first' fresh'
    refine exists_epochStagePq (gap := gap) positive apart periodFits roots gloasRoots increment
      scaled incrementLe inclusion committeesPositive signatureBudget wide first' fresh' ?_ ?_ ?_ ?_
    · intro w run honestRun blocksRun same
      obtain ⟨u, rfl, conditions⟩ := conditionsAt w (pre.append run)
        (honestPre.append honestRun) (blocksPre.append blocksRun)
        (by rw [same]; exact high)
      exact conditions.slot
    · intro slot epoch notLast
      have epochNat := congrArg UInt64.toNat epoch
      obtain ⟨proposal, member, after, sameEpoch, within⟩ :=
        covered slot (by omega) (by omega) notLast
      exact ⟨proposal, member, after, sameEpoch.trans epoch, within⟩
    · intro u run honestRun blocksRun same proposed fresh''
      have conditions := continuation u (pre.append run) (honestPre.append honestRun)
        (blocksPre.append blocksRun) (by rw [same]; exact high)
      exact ⟨conditions.propose proposed fresh'', fun collision =>
        collide ⟨u, pre.append run, honestPre.append honestRun, collision⟩⟩
    -- The run from genesis keeps every stored maximum at most the Izar cap.
    · intro u run
      exact (Run.shaped genesis caps (fun _ => order)
        (shared.append (pre.append run))).storedBound (show Fork.izar ≤ Fork.pq by decide)
  -- The justification test at the end of a stage, from the honest core quorum.
  have counted : ∀ (t u : BeaconState preset .pq) (pre : Run config .bls ⟨.pq, x⟩ ⟨.pq, u⟩)
      (kept : RunKept t u),
      pre.Honest config honest payloadVote key → pre.BlocksAt proposals →
      getCurrentEpoch u = getCurrentEpoch t →
      (getCurrentEpoch x).toNat < (getCurrentEpoch u).toNat →
      (getCurrentEpoch u).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      (u.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      VotesGathered (coreVoters honest t) u →
      ∃ counted : Finset ValidatorIndex,
        (∀ indices, justificationTargetIndices u (getCurrentEpoch u) = .ok indices →
          counted ⊆ indices.toFinset) ∧
        2 * stake (fun index => balanceAt u index.toNat)
            (justificationVoters u (getCurrentEpoch u)).toFinset ≤
          3 * stake (fun index => balanceAt u index.toNat) counted := by
    intro t u pre kept honestPre blocksPre same low high last gathered
    have conditions := continuation u pre honestPre blocksPre high
    obtain ⟨attestingSet, setOk⟩ := conditions.held (Nat.le_refl _)
    obtain ⟨list, listOk⟩ := conditions.committees u.slot rfl
    have nodup := (pre.attestingSetsWellFormed seedLookahead setsX).nodup (Nat.le_refl _) _ _ setOk
    rw [← coreVoters_of_runKept kept same] at gathered
    refine ⟨_, exists_counted_quorumPq setOk nodup last conditions.shuffleRoom listOk gathered
      (fun i member core => unslashed_of_honestRun (epoch := getCurrentEpoch u) honestPre ?_
        (unslashed i member))
      (quorum u pre honestPre blocksPre low high last attestingSet setOk list listOk)⟩
    show i ∈ getActiveValidatorIndices u (getCurrentEpoch u)
    simp only [getActiveValidatorIndices, show Fork.pq ≤ Fork.pq from Nat.le_refl _,
      ↓reduceDIte, setOk, AttestingSet.members_eq_mergeSort, List.mem_mergeSort, List.mem_append]
    exact .inl (Array.mem_toList_iff.mpr core)
  -- The first epoch of the continuation gathers its core votes.
  obtain ⟨z1, q1, honestQ1, blocksQ1, forkZ1, epochZ1, lastZ1, behindZ1, justifiedZ1, bitsZ1,
      gatheredZ1⟩ := stage t1 r1 honest1 blocks1 (by omega) (by omega) first1 fresh1
  obtain ⟨u1, rfl, kept1⟩ := runKept_of_pq (Nat.le_refl _) q1
  have epochZ1Nat : (getCurrentEpoch u1).toNat = (getCurrentEpoch x).toNat + 1 := by
    rw [epochZ1, epoch1]
  have conditions1 := continuation u1 (r1.append q1) (honest1.append honestQ1)
    (blocks1.append blocksQ1) (by omega)
  -- The slot step out of its last slot starts the second epoch.
  obtain ⟨s2, ok1⟩ := conditions1.slot
  obtain ⟨header2, moved2⟩ := headerSlot_of_advanceSlotAcross ok1
  have fresh2 : s2.state.latestBlockHeader.slot < s2.state.slot := by
    rw [header2, UInt64.lt_iff_toNat_lt, moved2]
    have := UInt64.le_iff_toNat_le.mp behindZ1
    omega
  have first2 : s2.state.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
    rw [moved2]
    exact lastZ1
  have epoch2 : (getCurrentEpoch s2.state).toNat = (getCurrentEpoch x).toNat + 2 := by
    rw [getCurrentEpoch_toNat, moved2, Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero lastZ1),
      ← getCurrentEpoch_toNat]
    change (getCurrentEpoch u1).toNat + 1 = _
    rw [epochZ1Nat]
  have honest2 : (r1.append (q1.snoc (.slot ok1))).Honest config honest payloadVote key :=
    honest1.append (Run.Honest.snoc (step := .slot ok1) honestQ1 trivial)
  have blocks2 : (r1.append (q1.snoc (.slot ok1))).BlocksAt proposals :=
    blocks1.append (blocksQ1.snoc (step := .slot ok1) trivial)
  obtain ⟨t2, reached2, -⟩ := runKept_of_pq (Nat.le_refl _) (r1.append (q1.snoc (.slot ok1)))
  subst reached2
  replace epoch2 : (getCurrentEpoch t2).toNat = (getCurrentEpoch x).toNat + 2 := epoch2
  -- The second epoch of the continuation gathers its core votes.
  obtain ⟨z2, q2, honestQ2, blocksQ2, forkZ2, epochZ2, lastZ2, behindZ2, justifiedZ2, bitsZ2,
      gatheredZ2⟩ := stage t2 _ honest2 blocks2 (by omega) (by omega) first2 fresh2
  obtain ⟨u2, rfl, kept2⟩ := runKept_of_pq (Nat.le_refl _) q2
  have epochZ2Nat : (getCurrentEpoch u2).toNat = (getCurrentEpoch x).toNat + 2 := by
    rw [epochZ2, epoch2]
  let tail := (q1.snoc (.slot ok1)).append q2
  have honestTail : tail.Honest config honest payloadVote key :=
    Run.Honest.append (Run.Honest.snoc (step := .slot ok1) honestQ1 trivial) honestQ2
  have honest3 : (r1.append tail).Honest config honest payloadVote key := honest1.append honestTail
  have blocks3 : (r1.append tail).BlocksAt proposals :=
    blocks1.append (Run.BlocksAt.append (blocksQ1.snoc (step := .slot ok1) trivial) blocksQ2)
  have conditions2 := continuation u2 (r1.append tail) honest3 blocks3 (by omega)
  obtain ⟨y, ok2⟩ := conditions2.slot
  -- The tests at the ends of the two epochs count the honest core outside the last slots.
  obtain ⟨counted1, counted1Ok, quorum1⟩ := counted t1 u1 (r1.append q1) kept1
    (honest1.append honestQ1) (blocks1.append blocksQ1) epochZ1 (by omega) (by omega) lastZ1
    gatheredZ1
  obtain ⟨counted2, counted2Ok, quorum2⟩ := counted _ u2 (r1.append tail) kept2 honest3 blocks3
    epochZ2 (by omega) (by omega) lastZ2 gatheredZ2
  have lateZ1 : GENESIS_EPOCH + 1 < getCurrentEpoch u1 := by
    rw [UInt64.lt_iff_toNat_lt, epochZ1Nat]
    have one : (GENESIS_EPOCH + 1 : Epoch).toNat = 1 := rfl
    omega
  have lateZ2 : GENESIS_EPOCH + 1 < getCurrentEpoch u2 := by
    rw [UInt64.lt_iff_toNat_lt, epochZ2Nat]
    have one : (GENESIS_EPOCH + 1 : Epoch).toNat = 1 := rfl
    omega
  -- So the two epochs are justified, and the first is finalized.
  obtain ⟨-, finalizedEpoch, -⟩ := advanceSlotAcross_finalizesTwoEpochs
    (first := ⟨.pq, u1⟩) (second := ⟨.pq, u2⟩) (show Fork.altair ≤ Fork.pq by decide)
    (show Fork.altair ≤ Fork.pq by decide) ok1 lastZ1 lateZ1
    counted1Ok quorum1 justifiedZ2 bitsZ2
    (by change (getCurrentEpoch u2).toNat = (getCurrentEpoch u1).toNat + 1; omega) ok2 lastZ2
    counted2Ok quorum2
  -- The votes of the run are those of its honest blocks, all after the empty slots.
  have votesOf : ∀ {vote}, vote ∈ ((r1.append tail).snoc (.slot ok2)).votes →
      vote ∈ (r1.append tail).votes ∧ vote ∈ tail.votes := fun member =>
    ⟨Run.mem_votes_of_snocSlot member,
      Run.mem_votes_of_append none1 (Run.mem_votes_of_snocSlot member)⟩
  have invariant1 := Run.invariant invariantX r1
  -- Before each step of the run the active validators times the committees fit in 64 bits.
  have room : ∀ (before after : ForkedBeaconState preset)
      (step : Step config .bls before after), (r1.append tail).Contains step →
      (getActiveValidatorIndices before.state (getCurrentEpoch before.state)).length *
        ((getCommitteeCountPerSlot before.state (getCurrentEpoch before.state)).toNat *
          preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64 := by
    intro before after step member
    obtain ⟨pre, post, split⟩ := (r1.append tail).contains_split step member
    have inside : ∀ {u v : ForkedBeaconState preset} {other : Step config .bls u v},
        pre.Contains other → (r1.append tail).Contains other := by
      intro _ _ other contained
      rw [split]
      exact (Run.contains_append _ post other).mpr (.inl (.earlier contained step))
    have later := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps ((Run.nil.snoc step).append post).chainSteps)
    obtain ⟨t, rfl, conditions⟩ := conditionsAt before pre
      (fun other contained => honest3 other (inside contained))
      (fun other contained => blocks3 other (inside contained))
      (by have later' : (getCurrentEpoch before.state).toNat ≤ (getCurrentEpoch u2).toNat := later
          omega)
    exact conditions.shuffleRoom
  refine ⟨y, (r1.append tail).snoc (.slot ok2), honest3.snoc (step := .slot ok2) trivial,
    fun vote member => (honest3.vote_fresh invariantX (votesOf member).1).1, ?_, ?_, ?_, ?_⟩
  · -- The finalized epoch is the first epoch of the continuation.
    rw [finalizedEpoch]
    exact epochZ1Nat
  · -- The finalized epoch is the first epoch of the continuation, past the justified one at `x`.
    have settled := invariantX.settled
    unfold JustifiedSettled at settled
    have previous := getPreviousEpoch_le x
    rw [finalizedEpoch, UInt64.lt_iff_toNat_lt]
    change _ < (getCurrentEpoch u1).toNat
    rw [epochZ1Nat]
    have bound : x.currentJustifiedCheckpoint.epoch.toNat ≤ (getCurrentEpoch x).toNat :=
      UInt64.le_iff_toNat_le.mp (UInt64.le_trans settled previous)
    omega
  · -- No honest validator becomes slashable, as in `plausible_liveness_beacon`.
    intro i member
    refine not_slashableIn_union_of_fresh (source := x.currentJustifiedCheckpoint.epoch)
      (target := getCurrentEpoch t1) (safe i member) (fun data old => ?_)
      (fun data new => ?_) (fun data1 data2 one two same => ?_)
      (fun data1 data2 one two before => ?_)
    · obtain ⟨source, target⟩ := fresh i member data old
      refine ⟨source, ?_⟩
      rw [UInt64.lt_iff_toNat_lt, epoch1]
      have := UInt64.le_iff_toNat_le.mp target
      omega
    · exact ⟨(honest3.vote_fresh invariantX (votesOf new).1).2.1,
        (honestTail.vote_fresh invariant1 (votesOf new).2).2.2⟩
    · exact honest3.vote_eq seedLookahead setsX apart room (votesOf one).1 (votesOf two).1 same
    · exact honest3.source_le invariantX (votesOf one).1 (votesOf two).1 before
  · -- At both epoch ends the core's timely-target stake meets the test.
    intro k listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · refine ⟨_, r1.append q1, ((Run.nil.snoc (.slot ok1)).append q2).snoc (.slot ok2), ?_,
        honest1.append honestQ1, epochZ1Nat, lastZ1,
        coreTargetQuorum_of_counted
          (justificationTargetIndices_ok_of_advance (show Fork.altair ≤ Fork.pq by decide) ok1
            lastZ1 lateZ1) counted1Ok quorum1⟩
      -- The first stage, then the slot step, the second stage and the last slot step.
      change ((r1.append q1).append ((Run.nil.snoc (.slot ok1)).append q2)).snoc (.slot ok2) =
        (r1.append ((q1.snoc (.slot ok1)).append q2)).snoc (.slot ok2)
      rw [Run.snoc_append_eq q1 (.slot ok1) q2, Run.append_assoc r1 q1]
    · exact ⟨_, r1.append tail, Run.nil.snoc (.slot ok2), rfl, honest3, epochZ2Nat, lastZ2,
        coreTargetQuorum_of_counted
          (justificationTargetIndices_ok_of_advance (show Fork.altair ≤ Fork.pq by decide) ok2
            lastZ2 lateZ2) counted2Ok quorum2⟩

open Classical in
/-- **Plausible liveness from PQ, for honest validators that sign with their registered keys.**

It is `plausible_liveness_pq` for validators that hold their own keys, and has its conclusion.

Each honest voter holds the seed of its registered key, and its signer returns a signature.

So no premise asks that a signature of an honest vote verifies. -/
theorem plausible_liveness_pq_of_votersSign
    [∀ fork, LawfulSszProjection (BeaconState preset fork)]
    [∀ fork, LawfulSszType (BeaconBlockBody preset fork)]
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    -- The seed lookahead plus two is below the number of RANDAO mixes kept.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The slots of a voting period on the deposit contract fit in 64 bits.
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The buffer of block roots reaches the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- That buffer holds two epochs.
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- An increment of effective balance is not zero.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The increment is at most the largest effective balance.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    -- A vote may enter a block one slot later.
    (inclusion : preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ 1)
    -- A slot has at least one committee position.
    (committeesPositive : 0 < preset.MAX_COMMITTEES_PER_SLOT)
    -- The signature cap of a block is at most the seats of the committees of one slot.
    (signatureBudget : preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ≤
      preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat)
    -- The base reward curve has room.
    (wide : preset.baseRewardCeilingAt .pq * 2 ^ 26 < 2 ^ 64)
    -- The least seed lookahead plus one is at most the greatest.
    (seedLookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The caps on effective balances are in order.
    (caps : CapOrder preset)
    -- A run that crosses Izar needs Electra's largest effective balance to be at most Izar's.
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {g : ForkedBeaconState preset} {x : BeaconState preset .pq}
    -- A run leads from `g` to the PQ state `x`.
    (shared : Run config .bls g ⟨.pq, x⟩)
    -- The state `g` is a genesis state.
    (genesis : Genesis (config := config) (checks := .bls) g)
    -- The epoch of `x` is not the first.
    (late : 1 ≤ (getCurrentEpoch x).toNat)
    {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey}
    -- No honest validator is slashed at `x`.
    (unslashed : ∀ i ∈ honest, (x.validators.data[i.toNat]?).map (·.slashed) = some false)
    {old : Set (ValidatorIndex × AttestationData)}
    -- The old votes make no honest validator slashable.
    (safe : ∀ i ∈ honest, ¬SlashableIn old i)
    -- No old vote of an honest validator is ahead of `x`.
    (fresh : ∀ i ∈ honest, ∀ data, (i, data) ∈ old →
      data.source.epoch ≤ x.currentJustifiedCheckpoint.epoch ∧
        data.target.epoch ≤ getCurrentEpoch x)
    {proposals : Set Slot} {gap : Nat}
    -- Every slot of the next two epochs but the last of each has a proposal within the gap.
    (covered : ∀ slot : Slot,
      (getCurrentEpoch x).toNat < (computeEpochAtSlot preset slot).toNat →
      (computeEpochAtSlot preset slot).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      (slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0 →
      ∃ proposal ∈ proposals, slot < proposal ∧
        computeEpochAtSlot preset proposal = computeEpochAtSlot preset slot ∧
        proposal.toNat ≤ slot.toNat + gap)
    -- Take an honest run from `x` with blocks only at proposal slots, up to two epochs later.
    (continuation : ∀ (t : BeaconState preset .pq) (run : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      run.Honest config honest payloadVote key → run.BlocksAt proposals →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      -- Suppose that, at a proposal after the latest block, the honest votes of the gap verify.
      (t.slot ∈ proposals → t.latestBlockHeader.slot < t.slot →
        HonestVotesVerify config honest payloadVote gap t) →
        -- Then the state meets the conditions of `plausible_liveness_pq`.
        ContinuationConditionsPq config honest payloadVote key proposals gap t)
    -- At each such proposal, the honest voters of the gap sign with their registered keys.
    (voters : ∀ (t : BeaconState preset .pq) (run : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      run.Honest config honest payloadVote key → run.BlocksAt proposals →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      t.slot ∈ proposals → t.latestBlockHeader.slot < t.slot →
        HonestVotersSign config honest payloadVote gap t)
    -- The honest core quorum, at the last slots of `e + 1` and `e + 2` only.
    --
    -- Without the committees of that slot, the honest core members hold two thirds of its stake.
    (quorum : ∀ (t : BeaconState preset .pq) (run : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      run.Honest config honest payloadVote key → run.BlocksAt proposals →
      (getCurrentEpoch x).toNat < (getCurrentEpoch t).toNat →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      (t.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ (attestingSet : AttestingSet preset),
        getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet →
      ∀ committees : List (Array ValidatorIndex), (List.range
          (getCommitteeCountPerSlot t (getCurrentEpoch t)).toNat).mapM
        (fun position => getBeaconCommittee t t.slot position.toUInt64) = .ok committees →
      2 * stake (fun index => balanceAt t index.toNat) attestingSet.core.data.toList.toFinset ≤
        3 * stake (fun index => balanceAt t index.toNat)
          (honest.filter (· ∈ attestingSet.core.data) \
            (committees.flatMap Array.toList).toFinset)) :
    -- An honest run from `x` finalizes the next epoch.
    --
    -- The old votes and those of the run give no slashable pair for an honest validator.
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
    -- Or an honest run from `x` reaches a state with a collision of vote data.
    --
    -- The vote data of two earlier slots of its epoch differ but have the same hash tree root.
    ∃ (t : BeaconState preset .pq) (run : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      run.Honest config honest payloadVote key ∧ VoteDataCollide payloadVote t := by
  exact plausible_liveness_pq apart periodFits roots gloasRoots increment scaled incrementLe
    inclusion committeesPositive signatureBudget wide seedLookahead caps order shared genesis late
    unslashed safe fresh covered
    (fun t run honestRun blocksRun high => continuation t run honestRun blocksRun high
      fun proposed fresh' =>
        (voters t run honestRun blocksRun high proposed fresh').votesVerify) quorum

end EthLib.Consensus
