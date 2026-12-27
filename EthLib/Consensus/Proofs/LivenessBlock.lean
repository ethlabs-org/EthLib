module

public import EthLib.Consensus.Proofs.HonestBlock
public import EthLib.Consensus.Proofs.HonestXmssSigner
public import EthLib.Consensus.Proofs.LivenessContinuation

/-!
# Proofs: an honest proposer gathers the target votes of the slots shortly before it

An honest proposer at a slot carries the honest votes of the recent slots of its epoch.

Those are the slots of the current epoch before its own, by at most a gap.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz Serialization.Ssz.SszType

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- The signing root of the honest vote at a slot, targeting the current epoch, for a committee. -/
def IsVoteRoot (config : Config) (payloadVote : Slot → UInt64) (state : BeaconState preset fork)
    (slot : Slot) (index : CommitteeIndex) (root : Root) : Prop :=
  -- The vote is at the slot; its index is the committee before Electra, and zero from Electra.
  --
  -- From Gloas its index is the payload vote of the slot.
  ∃ (data : AttestationData) (domain : Domain), data.slot = slot ∧
    data.index = (if .glamsterdam ≤ fork then payloadVote slot
      else if .pectra ≤ fork then 0 else index) ∧
    -- It heads the latest block at its slot or before.
    getBlockRootAtSlot state slot = .ok data.beaconBlockRoot ∧
    -- Its source is the current justified checkpoint.
    data.source = state.currentJustifiedCheckpoint ∧
    -- It targets the latest block at the first slot of the current epoch or before.
    data.target.epoch = getCurrentEpoch state ∧
    getBlockRoot state (getCurrentEpoch state) = .ok data.target.root ∧
    -- The root is under the attester domain at that epoch.
    getDomain config state DOMAIN_BEACON_ATTESTER (some data.target.epoch) = .ok domain ∧
    computeSigningRoot data domain = .ok root

/-- The conditions on a state for its honest proposer to carry the votes of the gap before it. -/
structure ProposalConditions (config : Config) (honest : Finset ValidatorIndex)
    (payloadVote : Slot → UInt64) (key : ValidatorIndex → Signatures.SecretKey)
    (budget scoreBound gap : Nat)
    (state : BeaconState preset fork) (proposer : ValidatorIndex) : Prop where
  /-- Each honest validator is in the registry and holds its keys.

  Before PQ its key field is the public key of its BLS secret key.

  From PQ its XMSS key is that of a seed it holds, in the form that the signing premises read. -/
  registered : ∀ index ∈ honest, ∃ validator, getValidator state index = .ok validator ∧
    (fork < .pq → validator.pubkey = Signatures.skToPk (key index)) ∧
    ∀ pq : .pq ≤ fork, ∃ (leaves : Cryptography.Xmss.SingleTree.KeyLeaves) (privkey : Bytes32),
      bytesOfVector (getValidatorXmssPubkey state (Nat.le_trans (by decide) pq) index) =
        Cryptography.Xmss.SingleTree.encodePublicKey
          (Cryptography.Xmss.SingleTree.publicKey privkey leaves)
  /-- The proposer is not slashed. -/
  unslashed : ∀ validator, getValidator state proposer = .ok validator →
    validator.slashed = false
  /-- The state is within the budget. -/
  holds : WithinBudget budget scoreBound state
  /-- The flags of participation match the registry. -/
  participation : ParticipationMatches state
  /-- The inactivity scores match the registry. -/
  scores : InactivityScoresMatch state
  /-- Before Heze, the votes on the deposit contract leave room for one more. -/
  votesRoom : ∀ before : fork < .hegota, (state.eth1DataVotes before).data.size <
    preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat
  /-- From Altair to before PQ, each key of the current sync committee is in the registry. -/
  syncKeys : ∀ during : .altair ≤ fork ∧ fork < .izar,
    ∀ pubkey ∈ (state.currentSyncCommittee during).value.pubkeys.toList,
      ∃ validator ∈ state.validators.data.toList, validator.pubkey = pubkey
  /-- The slot plus the length of the buffer of roots fits in 64 bits. -/
  slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64
  /-- The budget leaves room for the rewards of a full block of attestations. -/
  room : budget + (parameters preset fork).MAX_ATTESTATIONS.toNat *
      (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) +
    state.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64
  /-- From Gloas, the payload vote of each slot of the gap is 0 or 1.

  A vote on the block of its own slot cannot see the payload, so there it is 0.

  The theorems hold for every such choice, so they cover the vote of an honest attester.

  That vote is 1 when it sees the payload of its head block, and 0 otherwise. -/
  payloadVotes : .glamsterdam ≤ fork → ∀ slot : Slot,
    computeEpochAtSlot preset slot = getCurrentEpoch state → slot < state.slot →
    state.slot.toNat ≤ slot.toNat + gap →
      payloadVote slot < 2 ∧ ∀ data : AttestationData, data.slot = slot →
        getBlockRootAtSlot state slot = .ok data.beaconBlockRoot →
        isAttestationSameSlot state data = .ok true → payloadVote slot = 0
  /-- From Gloas, the weight of each pending payment of a builder has room for the budget.

  The votes of the block add their stake to the payment that they name. -/
  paymentRoom : ∀ gloas : .glamsterdam ≤ fork,
    ∀ payment ∈ (state.builderPendingPayments gloas).elements.toList,
      payment.weight.toNat + budget < 2 ^ 64
  /-- The active validators times the committees of the current epoch fit in 64 bits. -/
  shuffleRoom : (getActiveValidatorIndices state (getCurrentEpoch state)).length *
    ((getCommitteeCountPerSlot state (getCurrentEpoch state)).toNat *
      preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64
  /-- Each committee of the current epoch has at most the largest size of a committee.

  This is an assumption.

  A bound on the active count gives it, for a preset whose committee sizes fit. -/
  committeeSizes : ∀ (slot : Slot) (index : CommitteeIndex) committee,
    computeEpochAtSlot preset slot = getCurrentEpoch state →
    index < getCommitteeCountPerSlot state (getCurrentEpoch state) →
    getBeaconCommittee state slot index = .ok committee →
      committee.size ≤ preset.MAX_VALIDATORS_PER_COMMITTEE.toNat
  /-- The gap times the attestations of one slot fit in a block. -/
  capacity : gap * (if .pectra ≤ fork then 1
      else (getCommitteeCountPerSlot state (getCurrentEpoch state)).toNat) ≤
    (parameters preset fork).MAX_ATTESTATIONS.toNat
  /-- The signatures of the vote of a committee of the gap by its honest members do not cancel.

  They do not aggregate to the point at infinity, so their keys do not sum to zero either.

  This is an assumption, before PQ only: from PQ no honest vote is a BLS signature. -/
  committeeKeys : fork < .pq → ∀ (slot : Slot) (index : CommitteeIndex) committee,
    computeEpochAtSlot preset slot = getCurrentEpoch state → slot < state.slot →
    state.slot.toNat ≤ slot.toNat + gap →
    index < getCommitteeCountPerSlot state (getCurrentEpoch state) →
    getBeaconCommittee state slot index = .ok committee → honestSigners honest committee ≠ [] →
    ∀ root, IsVoteRoot config payloadVote state slot index root →
      Signatures.Apart ((honestSigners honest committee).map key) (bytesOfVector root)
  /-- From Electra to before PQ, the honest signatures of a slot vote of the gap do not cancel.

  This is an assumption. -/
  slotKeys : .pectra ≤ fork → fork < .pq → ∀ (slot : Slot) committees,
    computeEpochAtSlot preset slot = getCurrentEpoch state → slot < state.slot →
    state.slot.toNat ≤ slot.toNat + gap →
    (List.range (getCommitteeCountPerSlot state (getCurrentEpoch state)).toNat).mapM
      (fun position => getBeaconCommittee state slot position.toUInt64) = .ok committees →
    committees.flatMap (honestSigners honest) ≠ [] →
    ∀ root, IsVoteRoot config payloadVote state slot 0 root →
      Signatures.Apart ((committees.flatMap (honestSigners honest)).map key) (bytesOfVector root)
  /-- Any list of attestations that fits in a block completes to an honest block of the proposer.

  That is an assumption, on the execution layer and on the deposit data.

  From Gloas it also assumes the withdrawals, and the sizes of the body and of the state after.

  A lemma gives the withdrawals from conditions on the state; some of them are assumptions.

  Before Gloas, its execution part passes on the state after its header.

  Its deposits have proofs, and the registry and the pending deposits have room for them.

  Before Electra, the budget after the rewards of a full block has room for their amounts.

  From Gloas it also meets these conditions.

  - Every count of its body fits in 256 bits, since the body is a progressive container.
  - The withdrawals pass after its parent payload and its header; only a full parent can fail them.
  - Every count of the state after it fits in 256 bits, an assumption, so that it has a root. -/
  complete : ∀ attestations : List (Attestation preset fork),
    attestations.length ≤ (parameters preset fork).MAX_ATTESTATIONS.toNat →
    ∃ (engine : ExecutionEngine preset fork) (block : BeaconBlock preset fork),
      HonestBlock config state (key proposer) block ∧
      block.body.attestations.data.toList = attestations ∧
      (fork < .glamsterdam → ∀ headed, processBlockHeader state block = .ok headed →
        ∀ bellatrix : .bellatrix ≤ fork, ∃ executed,
          processBlockExecution config .bls engine headed block.body bellatrix = .ok executed) ∧
      (∀ (before : fork < .hegota) (position : Nat)
        (inside : position < (block.body.deposits before).data.size), ∃ leaf,
          hashTreeRoot (block.body.deposits before).data[position].data = .ok leaf ∧
          isValidMerkleBranch leaf (block.body.deposits before).data[position].proof.toList
            (DEPOSIT_CONTRACT_TREE_DEPTH.toNat + 1)
            ((state.eth1DepositIndex before).toNat + position)
            (state.eth1Data before).depositRoot = true) ∧
      (∀ before : fork < .hegota, state.validators.data.size +
        (block.body.deposits before).data.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat) ∧
      (∀ (electra : .pectra ≤ fork) (before : fork < .hegota),
        (state.pendingDeposits electra).data.size + (block.body.deposits before).data.size ≤
          preset.PENDING_DEPOSITS_LIMIT.toNat) ∧
      (fork < .pectra → ∀ before : fork < .hegota,
        budget + (parameters preset fork).MAX_ATTESTATIONS.toNat *
          (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) +
        ((block.body.deposits before).data.toList.map (·.data.amount.toNat)).sum < 2 ^ 64) ∧
      (.glamsterdam ≤ fork → Sized block.body) ∧
      (∀ (gloas : .glamsterdam ≤ fork) (parented headed : BeaconState preset fork),
        processParentExecutionPayload config .bls state gloas block.body = .ok parented →
        processBlockHeader parented block = .ok headed → ∃ withdrawn,
          processWithdrawals headed (Nat.le_trans (by decide) gloas)
            (fun before => absurd gloas (Nat.not_le_of_lt before)) = .ok withdrawn) ∧
      (.glamsterdam ≤ fork → ∀ after, processBlock config .bls engine state block = .ok after →
        Sized after)

/-! ## The slots of the gap -/

/-- The slots of the current epoch before the slot of a state, by at most a gap, form a list.

The list has at most the gap as length. -/
private theorem exists_window (state : BeaconState preset fork) (gap : Nat)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) :
    ∃ window : List Slot, (∀ slot, slot ∈ window ↔
      computeEpochAtSlot preset slot = getCurrentEpoch state ∧ slot < state.slot ∧
        state.slot.toNat ≤ slot.toNat + gap) ∧ window.length ≤ gap := by
  set S := state.slot.toNat with hS
  set P := preset.SLOTS_PER_EPOCH.toNat with hP
  set low := max (S / P * P) (S - gap) with hlow
  refine ⟨(List.range' low (S - low)).map Nat.toUInt64, fun slot => ?_, by simp; omega⟩
  have small : S < 2 ^ 64 := UInt64.toNat_lt _
  have epochIff : computeEpochAtSlot preset slot = getCurrentEpoch state ↔
      slot.toNat / P = S / P := by
    rw [getCurrentEpoch, computeEpochAtSlot, computeEpochAtSlot, ← UInt64.toNat_inj,
      UInt64.toNat_div, UInt64.toNat_div]
  rw [epochIff, UInt64.lt_iff_toNat_lt, List.mem_map]
  constructor
  · rintro ⟨a, member, rfl⟩
    rw [List.mem_range'_1] at member
    have aSmall : a < 2 ^ 64 := by omega
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' aSmall]
    refine ⟨Nat.le_antisymm (Nat.div_le_div_right (by omega)) ?_, by omega, by omega⟩
    exact (Nat.le_div_iff_mul_le positive).mpr (by omega)
  · rintro ⟨same, before, within⟩
    refine ⟨slot.toNat, List.mem_range'_1.mpr ⟨?_, by omega⟩, by simp⟩
    have := Nat.div_mul_le_self slot.toNat P
    rw [same] at this
    omega

/-! ## The committees of a slot -/

/-- The committees of a slot all have values, when one of them has a member. -/
private theorem committees_exists_ok {state : BeaconState preset fork} {slot : Slot}
    {index : CommitteeIndex} {members : Array ValidatorIndex} {member : ValidatorIndex}
    -- The committee at `index` of the slot is `members`.
    (committeeOk : getBeaconCommittee state slot index = .ok members)
    -- The committee has the member `member`.
    (seated : member ∈ members)
    -- An epoch has a slot at least.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The active count times the committee count of the epoch of the slot fits in 64 bits.
    (room : (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length *
      ((getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64) :
    -- The committee of each position below the count of committees per slot has a value.
    ∃ committees, (List.range
        (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat).mapM
      (fun position => getBeaconCommittee state slot position.toUInt64) = .ok committees := by
  obtain ⟨active, shuffled, shuffleOk⟩ :=
    attesterShuffle_ok_of_getBeaconCommittee committeeOk (Array.size_pos_of_mem seated)
  obtain ⟨seed, -, activeEq⟩ := attesterShuffle_ok shuffleOk
  -- The member is active, so the count of committees alone fits in 64 bits.
  have nonempty : 0 < (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length :=
    List.length_pos_of_mem (mem_getActiveValidatorIndices_of_getBeaconCommittee committeeOk seated)
  have countFits : (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ nonempty) room
  have activeFits : active.size *
      ((getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat *
        preset.SLOTS_PER_EPOCH.toNat) < 2 ^ 64 := by
    rw [activeEq.2, List.size_toArray]
    exact room
  refine mapM_exists_ok fun position listed => ?_
  have below := Uint64.toUInt64_lt_of_lt (List.mem_range.mp listed)
  rw [getBeaconCommittee_eq_of_attesterShuffle shuffleOk]
  exact beaconCommitteeOf_ok_of_lt positive countFits activeFits below
    (inBounds_of_attesterShuffle shuffleOk)

/-! ## The signed block -/

/-- A block of an honest proposer whose steps pass is signed into an honest step of a run.

From Izar its leanXMSS signature is assumed to verify, as `HonestXmssBlockSignature` states. -/
private theorem exists_signed_of_processBlock [LawfulSszProjection (BeaconState preset fork)]
    {state after : BeaconState preset fork} {honest : Finset ValidatorIndex}
    {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {block : BeaconBlock preset fork}
    {engine : ExecutionEngine preset fork} {gathered : BeaconState preset fork → Prop}
    -- The proposer of the block is honest.
    (honestProposer : block.proposerIndex ∈ honest)
    -- The block is one that an honest proposer builds with its secret key.
    (honestBlock : HonestBlock config state (key block.proposerIndex) block)
    -- Before Izar, the registry holds the proposer with the public key of its secret key.
    (owned : fork < .izar → ∃ validator, getValidator state block.proposerIndex = .ok validator ∧
      validator.pubkey = Signatures.skToPk (key block.proposerIndex))
    -- From Izar the proposer holds the seed of the key that the state registers for it.
    --
    -- It signs at a leaf of its own.
    --
    -- Its leanXMSS signature of the block, with any state root, is found.
    (xmssSigns : ∀ izar : .izar ≤ fork, ∃ (leaves : Cryptography.Xmss.SingleTree.KeyLeaves)
      (privkey : Bytes32) (leafIndex : UInt64),
      bytesOfVector (getValidatorXmssPubkey state (Nat.le_trans (by decide) izar)
        block.proposerIndex) =
          Cryptography.Xmss.SingleTree.encodePublicKey
            (Cryptography.Xmss.SingleTree.publicKey privkey leaves) ∧
      ∀ root, ∃ signature, getBlockXmssSignature config state izar
        { block with stateRoot := root } leaves privkey leafIndex = .ok signature)
    -- No fork upgrade is due at the state.
    (notDue : upgradeDue config ⟨fork, state⟩ = false)
    -- The steps of the block, with BLS signatures checked, take the state to `after`.
    (processed : processBlock config .bls engine state block = .ok after)
    -- From Gloas, every count of `after` fits the 256-bit word mixed into its root.
    (sized : .glamsterdam ≤ fork → Sized after)
    -- Each vote that the block carries is an honest vote.
    (votes : ∀ vote ∈ blockVotes state block, HonestVote honest payloadVote state vote)
    -- The block gathers the votes of the gap.
    (gathers : gathered after) :
    -- A signed block applies with its signature and state-root checks, to a state `after`.
    ∃ (after : BeaconState preset fork) (engine : ExecutionEngine preset fork)
      (signed : SignedBeaconBlock preset fork) (due : upgradeDue config ⟨fork, state⟩ = false)
      (ok : applySignedBlock config .bls engine state signed true = .ok after),
      -- The step of the signed block is a step of an honest continuation.
      (Step.block engine signed due ok).Honest config honest payloadVote key ∧
        -- The step gathers the votes of the gap.
    gathered after := by
  -- The block steps read no state root, so the block with any state root is honest too.
  have signedHonest : ∀ root, HonestBlock config state (key block.proposerIndex)
      { block with stateRoot := root } := by
    intro root
    cases honestBlock
    constructor <;> assumption
  by_cases izar : .izar ≤ fork
  · -- From Izar the state after the block is sized, since Izar is past Gloas.
    -- The honest signer's signature verifies, at the epoch of the state's slot.
    obtain ⟨leaves, privkey, leafIndex, registered, found⟩ := xmssSigns izar
    obtain ⟨root, signature, -, -, applied⟩ :=
      applySignedBlock_of_processBlock_pq izar processed (sized (Nat.le_trans (by decide) izar))
        fun root _ => by
          obtain ⟨signature, signed⟩ := found root
          exact ⟨signature, honestXmssBlockSignature_of_getBlockXmssSignature izar registered
            (by rw [honestBlock.slot]; rfl) signed⟩
    exact ⟨after, engine, _, notDue, applied, ⟨honestProposer, signedHonest root, votes⟩,
      gathers⟩
  · have beforeIzar : fork < .izar := Nat.lt_of_not_le izar
    obtain ⟨root, signature, -, -, applied⟩ :=
      applySignedBlock_of_processBlock beforeIzar honestBlock.slot (owned beforeIzar) processed
        sized
    exact ⟨after, engine, _, notDue, applied, ⟨honestProposer, signedHonest root, votes⟩,
      gathers⟩

/-- From Altair to Heze, an honest proposer gathers the votes of the gap before its slot.

From Izar no honest vote is aggregated, so it stays before Izar. -/
theorem exists_honestBlock_gathersVotes
    -- The encoding of a block body is lawful.
    [LawfulSszType (BeaconBlockBody preset fork)]
    -- The encoding of a state is lawful.
    [LawfulSszProjection (BeaconState preset fork)]
    -- The sync committee is not empty.
    [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    {budget scoreBound gap : Nat}
    -- The fork is from Altair to Heze.
    (altair : .altair ≤ fork) (beforeIzar : fork < .izar)
    -- The ring of mixes spans more than the seed lookahead plus two epochs.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The voting period on the deposit contract, in slots, fits in 64 bits.
    (periodFits :
      preset.EPOCHS_PER_ETH1_VOTING_PERIOD.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- An epoch has two slots at least, and the buffer of roots reaches the previous epoch.
    (roots : preset.RootsReachPreviousEpoch)
    -- From Gloas, the buffer of roots holds two epochs.
    (gloasRoots : .glamsterdam ≤ fork →
      2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The balance increment is nonzero.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    -- The increment times the base reward factor fits in 64 bits.
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    -- The increment is at most the largest effective balance.
    (incrementLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ preset.largestEffectiveBalance)
    -- The least inclusion delay is at most one slot.
    (inclusion : preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ 1)
    -- The largest number of committees per slot is positive.
    (committeesPositive : 0 < preset.MAX_COMMITTEES_PER_SLOT)
    {state : BeaconState preset fork} {honest : Finset ValidatorIndex} {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {proposer : ValidatorIndex}
    -- The proposer of the slot of the state is `proposer`.
    (proposed : getBeaconProposerIndex state = .ok proposer)
    -- That proposer is honest.
    (honestProposer : proposer ∈ honest)
    -- The slot of the state is after the slot of the latest block header.
    (fresh : state.latestBlockHeader.slot < state.slot)
    -- No fork upgrade is due at the state.
    (notDue : upgradeDue config ⟨fork, state⟩ = false)
    -- The state meets the conditions of a proposal, with more of them from Gloas.
    (conditions : ProposalConditions config honest payloadVote key
        budget scoreBound gap state proposer) :
    -- A signed block applies with its signature and state-root checks, to a state `after`.
    ∃ (after : BeaconState preset fork) (engine : ExecutionEngine preset fork)
      (signed : SignedBeaconBlock preset fork) (due : upgradeDue config ⟨fork, state⟩ = false)
      (ok : applySignedBlock config .bls engine state signed true = .ok after),
      -- The step of the signed block is a step of an honest continuation.
      (Step.block engine signed due ok).Honest config honest payloadVote key ∧
        -- The step gathers the votes of the gap.
        GathersVotes honest gap state after := by
  classical
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := roots.twoSlots
    omega
  have reach := roots.reach
  have epochNat : (getCurrentEpoch state).toNat =
      state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div]
  obtain ⟨window, windowMem, windowLength⟩ := exists_window state gap positive
  -- A slot of the gap is in the epoch of the state and before it, so within one epoch of it.
  have withinEpoch : ∀ slot ∈ window,
      state.slot.toNat < slot.toNat + preset.SLOTS_PER_EPOCH.toNat := by
    intro slot member
    obtain ⟨sameEpoch, -, -⟩ := (windowMem slot).mp member
    have slotEpochNat := congrArg UInt64.toNat sameEpoch
    simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div] at slotEpochNat
    have low := Nat.div_mul_le_self slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have high := Nat.lt_mul_div_succ state.slot.toNat positive
    rw [slotEpochNat] at low
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm] at high
    omega
  -- A read of a root that has a value gives that value.
  obtain ⟨rootOf, rootOfOk⟩ : ∃ rootOf : Except AccessorError Root → Root,
      ∀ result root, result = .ok root → rootOf result = root :=
    ⟨fun result => match result with
      | .ok root => root
      | .error _ => default, fun _ _ read => by subst read; rfl⟩
  -- The head of each slot of the gap has a root.
  have headOk : ∀ slot ∈ window,
      getBlockRootAtSlot state slot = .ok (rootOf (getBlockRootAtSlot state slot)) := by
    intro slot member
    obtain ⟨-, before, -⟩ := (windowMem slot).mp member
    have before' := UInt64.lt_iff_toNat_lt.mp before
    have within := withinEpoch slot member
    obtain ⟨root, read⟩ := getBlockRootAtSlot_exists (state := state) (slot := slot) before'
      (by have := conditions.slotRoom; omega) (by omega) (by omega)
    rw [read, rootOfOk _ _ rfl]
  -- The first slot of the current epoch has a root, once the gap holds a slot.
  have targetOk : ∀ slot ∈ window, getBlockRoot state (getCurrentEpoch state) =
      .ok (rootOf (getBlockRoot state (getCurrentEpoch state))) := by
    intro slot member
    obtain ⟨sameEpoch, before, -⟩ := (windowMem slot).mp member
    have before' := UInt64.lt_iff_toNat_lt.mp before
    have slotEpochNat := congrArg UInt64.toNat sameEpoch
    simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div] at slotEpochNat
    have low := Nat.div_mul_le_self slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have high := Nat.lt_mul_div_succ state.slot.toNat positive
    have startLe := Nat.div_mul_le_self state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    rw [slotEpochNat] at low
    obtain ⟨root, read⟩ := getBlockRoot_exists (state := state) (epoch := getCurrentEpoch state)
      (by rw [epochNat]; omega) (by rw [epochNat]; have := conditions.slotRoom; omega)
      (by rw [epochNat]; rw [Nat.mul_add, Nat.mul_one] at high; rw [Nat.mul_comm]; omega)
    rw [read, rootOfOk _ _ rfl]
  -- The data of the votes of the gap, at a slot and for a committee.
  --
  -- Each vote heads the latest block at its slot or before.
  --
  -- It targets the latest block at the first slot of the epoch or before.
  --
  -- Its source is the current justified checkpoint.
  obtain ⟨voteData, voteDataEq⟩ : ∃ voteData : Slot → CommitteeIndex → AttestationData,
      ∀ slot committeeIndex, voteData slot committeeIndex =
        { slot, index := if .glamsterdam ≤ fork then payloadVote slot
            else if .pectra ≤ fork then 0 else committeeIndex,
          beaconBlockRoot := rootOf (getBlockRootAtSlot state slot),
          source := state.currentJustifiedCheckpoint,
          target :=
            ⟨getCurrentEpoch state, rootOf (getBlockRoot state (getCurrentEpoch state))⟩ } :=
    ⟨_, fun _ _ => rfl⟩
  -- The signing root of the vote of a slot of the gap is that of an honest vote.
  --
  -- From Electra the index of a vote is zero, so any committee index names it.
  have voteRoot : ∀ slot ∈ window, ∀ (committeeIndex index : CommitteeIndex) domain root,
      (¬.pectra ≤ fork → committeeIndex = index) →
      getDomain config state DOMAIN_BEACON_ATTESTER
        (some (voteData slot committeeIndex).target.epoch) = .ok domain →
      computeSigningRoot (voteData slot committeeIndex) domain = .ok root →
      IsVoteRoot config payloadVote state slot index root := by
    intro slot member committeeIndex index domain root named domained rooted
    refine ⟨voteData slot committeeIndex, domain, ?_, ?_, ?_, ?_, ?_, ?_, domained, rooted⟩
    all_goals rw [voteDataEq]
    · by_cases electra : .pectra ≤ fork
      · simp only [electra, ↓reduceIte]
      · simp only [electra, ↓reduceIte, named electra]
    · exact headOk slot member
    · exact targetOk slot member
  -- The vote of a slot has a signing root.
  have rootOfVote : ∀ (slot : Slot) (committeeIndex : CommitteeIndex), ∃ domain root,
      getDomain config state DOMAIN_BEACON_ATTESTER
        (some (voteData slot committeeIndex).target.epoch) = .ok domain ∧
      computeSigningRoot (voteData slot committeeIndex) domain = .ok root := by
    intro slot committeeIndex
    obtain ⟨domain, domained⟩ := getDomain_total config state DOMAIN_BEACON_ATTESTER
      (some (voteData slot committeeIndex).target.epoch)
    obtain ⟨root, rooted⟩ := computeSigningRoot_total (voteData slot committeeIndex)
      (AlwaysSized.sized _) domain
    exact ⟨domain, root, domained, rooted⟩
  -- An honest member of a committee of a slot of the gap casts an honest vote with that data.
  have honestVote : ∀ slot ∈ window, ∀ (committeeIndex : CommitteeIndex) members index,
      committeeIndex < getCommitteeCountPerSlot state (getCurrentEpoch state) →
      getBeaconCommittee state slot committeeIndex = .ok members → index ∈ members →
      index ∈ honest → ∀ position, (¬.pectra ≤ fork → position = committeeIndex) →
        HonestVote honest payloadVote state (index, voteData slot position) := by
    intro slot member committeeIndex members index below committeeOk seated honestIndex position
      named
    obtain ⟨sameEpoch, -, -⟩ := (windowMem slot).mp member
    refine ⟨honestIndex, ?_, ?_, ?_, ?_, ?_, ⟨committeeIndex, members, below, ?_, seated, ?_⟩⟩
    · rw [voteDataEq]
      exact sameEpoch
    · rw [voteDataEq]
      exact headOk slot member
    · rw [voteDataEq]
    · rw [voteDataEq]
    · rw [voteDataEq]
      exact targetOk slot member
    · rw [voteDataEq]
      exact committeeOk
    · rw [voteDataEq]
      by_cases electra : .pectra ≤ fork
      · simp only [electra, ↓reduceIte]
      · simp only [electra, ↓reduceIte, named electra]
  have proposerEq : ∀ block : BeaconBlock preset fork,
      HonestBlock config state (key proposer) block → block.proposerIndex = proposer :=
    fun block honestBlock => Except.ok.inj (honestBlock.proposer.symm.trans proposed)
  have registered : ∀ index ∈ insert proposer honest, ∃ validator,
      getValidator state index = .ok validator ∧
        (fork < .izar → validator.pubkey = Signatures.skToPk (key index)) := by
    rw [Finset.insert_eq_of_mem honestProposer]
    intro index member
    obtain ⟨validator, found, pubkey, -⟩ := conditions.registered index member
    exact ⟨validator, found, fun before => pubkey (Nat.lt_trans before (by decide))⟩
  by_cases electra : .pectra ≤ fork
  · -- From Electra the block carries one honest aggregate per slot with an honest member.
    obtain ⟨datas, datasMem, datasLength⟩ : ∃ datas : List AttestationData,
        (∀ data, data ∈ datas ↔ ∃ slot ∈ window, (∃ committeeIndex : CommitteeIndex,
          ∃ members, ∃ index,
            committeeIndex < getCommitteeCountPerSlot state (getCurrentEpoch state) ∧
            getBeaconCommittee state slot committeeIndex = .ok members ∧ index ∈ members ∧
            index ∈ honest) ∧ data = voteData slot 0) ∧ datas.length ≤ gap := by
      refine ⟨(window.filter fun slot => decide (∃ committeeIndex : CommitteeIndex,
          ∃ members, ∃ index,
            committeeIndex < getCommitteeCountPerSlot state (getCurrentEpoch state) ∧
            getBeaconCommittee state slot committeeIndex = .ok members ∧ index ∈ members ∧
            index ∈ honest)).map (voteData · 0), fun data => ?_, ?_⟩
      · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨slot, ⟨member, seated⟩, rfl⟩
          exact ⟨slot, member, seated, rfl⟩
        · rintro ⟨slot, member, seated, rfl⟩
          exact ⟨slot, ⟨member, seated⟩, rfl⟩
      · rw [List.length_map]
        exact (List.length_filter_le _ _).trans windowLength
    -- The committees of a slot of the gap with an honest member have values.
    have committeesOk : ∀ slot ∈ window, ∀ (committeeIndex : CommitteeIndex) members index,
        getBeaconCommittee state slot committeeIndex = .ok members → index ∈ members →
        ∃ committees, (List.range
            (getCommitteeCountPerSlot state (getCurrentEpoch state)).toNat).mapM
          (fun position => getBeaconCommittee state slot position.toUInt64) = .ok committees := by
      intro slot member committeeIndex members index committeeOk seated
      have sameEpoch := ((windowMem slot).mp member).1
      have room := conditions.shuffleRoom
      rw [← sameEpoch] at room ⊢
      exact committees_exists_ok committeeOk seated positive room
    -- The count of committees of a slot is at most the largest number, which is positive.
    have countBelow : (getCommitteeCountPerSlot state (getCurrentEpoch state)).toNat ≤
        preset.MAX_COMMITTEES_PER_SLOT.toNat := by
      exact toNat_getCommitteeCountPerSlot_le state _ committeesPositive
    -- The committees of a slot of the gap have at most the attesters of an aggregate.
    have boundedSlot : ∀ slot ∈ window, ∀ committees, (List.range
        (getCommitteeCountPerSlot state (getCurrentEpoch state)).toNat).mapM
          (fun position => getBeaconCommittee state slot position.toUInt64) = .ok committees →
        (committees.map (·.size)).sum ≤ maxAttesters preset fork := by
      intro slot member committees listedOk
      have sameEpoch := ((windowMem slot).mp member).1
      -- Each committee of the slot has at most the largest size, and there are few enough.
      have total := Base.sum_map_le (xs := committees) (f := Array.size)
          (high := preset.MAX_VALIDATORS_PER_COMMITTEE.toNat) fun committee committeeListed => by
        obtain ⟨position, positionListed, read⟩ := mapM_ok_mem listedOk committee committeeListed
        exact conditions.committeeSizes slot _ committee sameEpoch
          (Uint64.toUInt64_lt_of_lt (List.mem_range.mp positionListed)) read
      rw [mapM_ok_length listedOk, List.length_range] at total
      simp only [maxAttesters, electra, ↓reduceIte]
      exact total.trans (Nat.mul_comm _ _ ▸ Nat.mul_le_mul_left _ countBelow)
    -- Each slot of the gap with an honest member has an honest aggregate.
    obtain ⟨attestations, attestationsOk⟩ := mapM_exists_ok
        (f := honestSlotAggregate electra config state honest key) (xs := datas)
        fun data listed => by
      obtain ⟨slot, member, ⟨committeeIndex, members, index, below, committeeOk, seated,
        honestIndex⟩, rfl⟩ := (datasMem data).mp listed
      have sameEpoch := ((windowMem slot).mp member).1
      obtain ⟨committees, listedOk⟩ :=
        committeesOk slot member committeeIndex members index committeeOk seated
      obtain ⟨-, before, within⟩ := (windowMem slot).mp member
      have someSigner : committees.flatMap (honestSigners honest) ≠ [] :=
        List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨members,
          mem_of_mapM_getBeaconCommittee listedOk (UInt64.lt_iff_toNat_lt.mp below)
            committeeOk, mem_honestSigners.mpr ⟨seated, honestIndex⟩⟩)
      refine honestSlotAggregate_exists_ok_of_slot_fits electra beforeIzar committeesPositive
        (committees := committees)
        (by rw [voteDataEq]; dsimp only; rw [sameEpoch]; exact listedOk) ?_
        ⟨members, mem_of_mapM_getBeaconCommittee listedOk (UInt64.lt_iff_toNat_lt.mp below)
          committeeOk, List.ne_nil_of_mem (mem_honestSigners.mpr ⟨seated, honestIndex⟩)⟩
        (fun committee committeeListed signer domain root domained rooted => ?_)
        (fun domain root domained rooted =>
          conditions.slotKeys electra (Nat.lt_trans beforeIzar (by decide)) slot committees
            sameEpoch before within listedOk
            someSigner root (voteRoot slot member 0 0 domain root (fun _ => rfl) domained rooted))
      swap
      · -- Each committee of the slot is read at a position below the count.
        obtain ⟨position, positionListed, read⟩ := mapM_ok_mem listedOk committee committeeListed
        exact conditions.committeeKeys (Nat.lt_trans beforeIzar (by decide)) slot position.toUInt64
          committee sameEpoch before within
          (Uint64.toUInt64_lt_of_lt (List.mem_range.mp positionListed)) read signer root
          (voteRoot slot member 0 _ domain root (fun later => absurd electra later) domained
            rooted)
      exact boundedSlot slot member committees listedOk
    have made := List.mapM_eq_ok_iff_forall₂.mp attestationsOk
    have attestationsLength : attestations.length = datas.length := mapM_ok_length attestationsOk
    have lengthFits : datas.length ≤ (parameters preset fork).MAX_ATTESTATIONS.toNat := by
      have capacity := conditions.capacity
      rw [ite_eq_left electra, Nat.mul_one] at capacity
      exact datasLength.trans capacity
    obtain ⟨engine, block, honestBlock, carried, executes, proven, registryRoom, pendingRoom,
      -, bodySized, withdraws, afterSized⟩ :=
        conditions.complete attestations (by rw [attestationsLength]; exact lengthFits)
    have proposerIs := proposerEq block honestBlock
    have honestBlock' : HonestBlock config state (key block.proposerIndex) block := by
      rw [proposerIs]
      exact honestBlock
    have room := conditions.room
    have scaledLe := Nat.mul_le_mul_right
      (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) lengthFits
    obtain ⟨after, processed, flagged⟩ := processBlock_honestBlock_honestSlotAggregate
      (datas := datas) (sized := bodySized) (withdraws := withdraws) (gloasRoots := gloasRoots)
      (paymentRoom := conditions.paymentRoom)
      electra apart honestBlock'
      (by rw [proposerIs]; exact registered)
      (by rw [proposerIs]; exact conditions.unslashed) fresh
      (fun pq => absurd pq (Nat.not_le_of_lt beforeIzar)) conditions.votesRoom periodFits proven
      registryRoom (fun before => pendingRoom electra before) conditions.scores executes
      conditions.syncKeys roots conditions.slotRoom increment scaled incrementLe
      conditions.holds conditions.participation
      (fun izar => absurd izar (Nat.not_le_of_lt beforeIzar))
      (by rw [preset.baseRewardCeilingAt_of_lt_izar beforeIzar]; omega)
      (fun data listed => by
        obtain ⟨slot, -, -, rfl⟩ := (datasMem data).mp listed
        rw [voteDataEq]
        exact .inr rfl)
      (fun data listed => by
        obtain ⟨slot, member, -, rfl⟩ := (datasMem data).mp listed
        rw [voteDataEq]
        exact ((windowMem slot).mp member).1.symm)
      (fun data listed => by
        obtain ⟨slot, member, -, rfl⟩ := (datasMem data).mp listed
        rw [voteDataEq]
        exact UInt64.lt_iff_toNat_lt.mp ((windowMem slot).mp member).2.1)
      (fun data listed => by
        obtain ⟨slot, member, -, rfl⟩ := (datasMem data).mp listed
        rw [voteDataEq]
        have := UInt64.lt_iff_toNat_lt.mp ((windowMem slot).mp member).2.1
        dsimp only
        omega)
      (fun data listed => by
        -- From Gloas the index of each aggregate is the payload vote of its slot.
        obtain ⟨slot, member, -, rfl⟩ := (datasMem data).mp listed
        obtain ⟨sameEpoch, before, within⟩ := (windowMem slot).mp member
        rw [voteDataEq]
        split
        · rename_i gloas
          obtain ⟨small, sameSlot⟩ :=
            conditions.payloadVotes gloas slot sameEpoch before within
          exact ⟨small, sameSlot _ rfl (headOk slot member)⟩
        · simp)
      (fun data listed => by
        obtain ⟨slot, -, -, rfl⟩ := (datasMem data).mp listed
        rw [voteDataEq]
        exact conditions.shuffleRoom)
      (fun data listed => by
        obtain ⟨slot, -, -, rfl⟩ := (datasMem data).mp listed
        rw [voteDataEq]
        simp)
      (fun data listed committees listedOk => by
        obtain ⟨slot, member, ⟨committeeIndex, members, index, below, committeeOk, seated,
          honestIndex⟩, rfl⟩ := (datasMem data).mp listed
        rw [voteDataEq] at listedOk
        obtain ⟨sameEpoch, before, within⟩ := (windowMem slot).mp member
        have someSigner : committees.flatMap (honestSigners honest) ≠ [] :=
          List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨members,
            mem_of_mapM_getBeaconCommittee listedOk (UInt64.lt_iff_toNat_lt.mp below)
              committeeOk, mem_honestSigners.mpr ⟨seated, honestIndex⟩⟩)
        -- Signatures that do not cancel come from keys that do not sum to zero.
        obtain ⟨domain, root, domained, rooted⟩ := rootOfVote slot 0
        exact Signatures.sum_ne_zero_of_apart (by simpa using someSigner)
          (conditions.slotKeys electra (Nat.lt_trans beforeIzar (by decide)) slot committees
            sameEpoch before within listedOk
            someSigner root (voteRoot slot member 0 0 domain root (fun _ => rfl) domained rooted)))
      (by rw [carried]; exact made)
    refine exists_signed_of_processBlock (by rw [proposerIs]; exact honestProposer)
      honestBlock'
      (fun before => (registered _ (by rw [proposerIs]; exact Finset.mem_insert_self _ _)).imp
        fun _ found => ⟨found.1, found.2 before⟩)
      (fun pq => absurd pq (Nat.not_le_of_lt beforeIzar)) notDue processed
      (fun gloas => afterSized gloas after processed) ?_ ?_
    · -- Each vote of the block is that of an honest member of a committee of the gap.
      rintro ⟨index, data⟩ ⟨attestation, listed, sameData, indices, indicesOk, attesting⟩
      have listed' : attestation ∈ attestations := by
        rw [← carried]
        exact Array.mem_toList_iff.mpr listed
      obtain ⟨vote, voteListed, built⟩ := exists_mem_of_forall₂ made.flip listed'
      obtain ⟨slot, member, -, rfl⟩ := (datasMem vote).mp voteListed
      obtain ⟨dataEq, signers⟩ := honestSlotAggregate_signers electra built
      obtain ⟨honestIndex, committeeIndex, committee, below, committeeOk, seated⟩ :=
        signers indices indicesOk index attesting
      dsimp only at sameData
      rw [sameData, dataEq]
      rw [voteDataEq] at below committeeOk
      dsimp only at below committeeOk
      rw [((windowMem slot).mp member).1] at below
      exact honestVote slot member committeeIndex committee index below committeeOk seated
        honestIndex 0 (fun before => absurd electra before)
    · -- Each honest member of a committee of the gap has the flag.
      intro altair' slot sameEpoch before within committeeIndex members below committeeOk member
        seated honestMember
      have windowed := (windowMem slot).mpr ⟨sameEpoch, before, within⟩
      have listed := (datasMem (voteData slot 0)).mpr
        ⟨slot, windowed, ⟨committeeIndex, members, member, below, committeeOk, seated,
          honestMember⟩, rfl⟩
      have flag := flagged _ listed (by rw [voteDataEq]; exact targetOk slot windowed)
        committeeIndex members (by rw [voteDataEq]; exact below)
        (by rw [voteDataEq]; exact committeeOk) member seated honestMember
      rw [voteDataEq] at flag
      simpa [recentParticipation] using flag
  · -- Before Electra the block carries one honest attestation per committee with an honest member.
    --
    -- Gloas comes after Electra, so the conditions of Gloas say nothing here.
    have beforeGloas : ¬.glamsterdam ≤ fork := fun gloas => electra (Nat.le_trans (by decide) gloas)
    simp only [beforeGloas, ↓reduceIte] at voteDataEq
    obtain ⟨votes, votesMem, votesLength⟩ : ∃ votes : List (AttestationData × CommitteeIndex),
        (∀ vote, vote ∈ votes ↔ ∃ slot ∈ window, ∃ committeeIndex : CommitteeIndex, ∃ members,
          committeeIndex < getCommitteeCountPerSlot state (getCurrentEpoch state) ∧
          getBeaconCommittee state slot committeeIndex = .ok members ∧
          honestSigners honest members ≠ [] ∧
          vote = (voteData slot committeeIndex, committeeIndex)) ∧
        votes.length ≤ gap * (getCommitteeCountPerSlot state (getCurrentEpoch state)).toNat := by
      refine ⟨window.flatMap fun slot => (((List.range
          (getCommitteeCountPerSlot state (getCurrentEpoch state)).toNat).map Nat.toUInt64).filter
            fun committeeIndex => decide (∃ members,
              getBeaconCommittee state slot committeeIndex = .ok members ∧
                honestSigners honest members ≠ [])).map
          fun committeeIndex => (voteData slot committeeIndex, committeeIndex),
        fun vote => ?_, ?_⟩
      · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
          decide_eq_true_eq]
        constructor
        · rintro ⟨slot, member, committeeIndex, ⟨⟨position, below, rfl⟩, members, committeeOk,
            someSigner⟩, rfl⟩
          exact ⟨slot, member, _, members, Uint64.toUInt64_lt_of_lt below, committeeOk, someSigner,
            rfl⟩
        · rintro ⟨slot, member, committeeIndex, members, below, committeeOk, someSigner, rfl⟩
          exact ⟨slot, member, committeeIndex, ⟨⟨committeeIndex.toNat,
            UInt64.lt_iff_toNat_lt.mp below, by simp⟩, members, committeeOk, someSigner⟩, rfl⟩
      · rw [List.length_flatMap]
        refine Nat.le_trans (Base.sum_map_le (xs := window)
          (high := (getCommitteeCountPerSlot state (getCurrentEpoch state)).toNat)
          fun slot _ => ?_) (Nat.mul_le_mul_right _ windowLength)
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans (by simp)
    have lengthFits : votes.length ≤ (parameters preset fork).MAX_ATTESTATIONS.toNat := by
      have capacity := conditions.capacity
      rw [ite_eq_right electra] at capacity
      exact votesLength.trans capacity
    -- Each vote has an honest attestation.
    obtain ⟨attestations, attestationsOk⟩ := mapM_exists_ok
        (f := fun vote : AttestationData × CommitteeIndex =>
          honestAttestation config state honest key vote.1 vote.2) (xs := votes)
        fun vote listed => by
      obtain ⟨slot, member, committeeIndex, members, below, committeeOk, someSigner, rfl⟩ :=
        (votesMem vote).mp listed
      obtain ⟨sameEpoch, before, within⟩ := (windowMem slot).mp member
      refine honestAttestation_exists_ok (committee := members) beforeIzar
        (fun _ => by rw [voteDataEq]; simp [electra]) (by rw [voteDataEq]; exact committeeOk)
        ?_ (fun electra' => absurd electra' electra) someSigner
        (fun domain root domained rooted =>
          conditions.committeeKeys (Nat.lt_trans beforeIzar (by decide)) slot committeeIndex members
            sameEpoch before within below
            committeeOk someSigner root
            (voteRoot slot member committeeIndex committeeIndex domain root (fun _ => rfl)
              domained rooted))
      simp only [maxAttesters, electra, ↓reduceIte]
      exact conditions.committeeSizes slot committeeIndex members sameEpoch below committeeOk
    have made := List.mapM_eq_ok_iff_forall₂.mp attestationsOk
    have attestationsLength : attestations.length = votes.length := mapM_ok_length attestationsOk
    obtain ⟨engine, block, honestBlock, carried, executes, proven, registryRoom, pendingRoom,
      depositRoom, -⟩ :=
        conditions.complete attestations (by rw [attestationsLength]; exact lengthFits)
    have proposerIs := proposerEq block honestBlock
    have honestBlock' : HonestBlock config state (key block.proposerIndex) block := by
      rw [proposerIs]
      exact honestBlock
    have room := conditions.room
    have scaledLe := Nat.mul_le_mul_right
      (state.validators.data.size * (64 * preset.baseRewardCeiling) / 448) lengthFits
    obtain ⟨after, processed, flagged⟩ := processBlock_honestBlock (votes := votes)
      (sized := fun gloas => absurd gloas beforeGloas)
      (withdraws := fun gloas => absurd gloas beforeGloas)
      (gloasRoots := fun gloas => absurd gloas beforeGloas)
      (paymentRoom := fun gloas => absurd gloas beforeGloas)
      altair apart honestBlock' (by rw [proposerIs]; exact registered)
      (by rw [proposerIs]; exact conditions.unslashed) fresh
      (fun pq => absurd pq (Nat.not_le_of_lt beforeIzar)) conditions.votesRoom periodFits proven
      registryRoom pendingRoom conditions.scores executes conditions.syncKeys
      roots
      conditions.slotRoom increment scaled incrementLe conditions.holds conditions.participation
      (fun izar => absurd izar (Nat.not_le_of_lt beforeIzar))
      (by rw [preset.baseRewardCeilingAt_of_lt_izar beforeIzar]; omega)
      (fun lt before => by have := depositRoom lt before; omega)
      (fun vote listed => by
        obtain ⟨slot, -, committeeIndex, -, -, -, -, rfl⟩ := (votesMem vote).mp listed
        rw [voteDataEq]
        exact .inr rfl)
      (fun vote listed => by
        obtain ⟨slot, member, committeeIndex, -, -, -, -, rfl⟩ := (votesMem vote).mp listed
        rw [voteDataEq]
        exact ((windowMem slot).mp member).1.symm)
      (fun vote listed => by
        obtain ⟨slot, member, committeeIndex, -, -, -, -, rfl⟩ := (votesMem vote).mp listed
        rw [voteDataEq]
        exact UInt64.lt_iff_toNat_lt.mp ((windowMem slot).mp member).2.1)
      (fun vote listed => by
        obtain ⟨slot, member, committeeIndex, -, -, -, -, rfl⟩ := (votesMem vote).mp listed
        rw [voteDataEq]
        have := UInt64.lt_iff_toNat_lt.mp ((windowMem slot).mp member).2.1
        dsimp only
        omega)
      (fun vote listed _ => by
        obtain ⟨slot, member, committeeIndex, -, -, -, -, rfl⟩ := (votesMem vote).mp listed
        rw [voteDataEq]
        have := withinEpoch slot member
        dsimp only
        omega)
      (fun vote listed => by
        rw [ite_eq_right beforeGloas]
        obtain ⟨slot, -, committeeIndex, -, -, -, -, rfl⟩ := (votesMem vote).mp listed
        rw [voteDataEq])
      (fun vote listed => by
        obtain ⟨slot, -, committeeIndex, -, below, -, -, rfl⟩ := (votesMem vote).mp listed
        rw [voteDataEq]
        exact below)
      (fun vote listed => by
        obtain ⟨slot, -, committeeIndex, -, -, -, -, rfl⟩ := (votesMem vote).mp listed
        rw [voteDataEq]
        simp)
      (fun vote listed committee committeeOk => by
        obtain ⟨slot, member, committeeIndex, members, below, membersOk, someSigner, rfl⟩ :=
          (votesMem vote).mp listed
        rw [voteDataEq] at committeeOk
        rw [membersOk, Except.ok.injEq] at committeeOk
        subst committeeOk
        obtain ⟨sameEpoch, before, within⟩ := (windowMem slot).mp member
        -- Signatures that do not cancel come from keys that do not sum to zero.
        obtain ⟨domain, root, domained, rooted⟩ := rootOfVote slot committeeIndex
        exact Signatures.sum_ne_zero_of_apart (by simpa using someSigner)
          (conditions.committeeKeys (Nat.lt_trans beforeIzar (by decide)) slot committeeIndex _
            sameEpoch before within below membersOk
            someSigner root
            (voteRoot slot member committeeIndex committeeIndex domain root (fun _ => rfl)
              domained rooted)))
      (by rw [carried]; exact made)
    refine exists_signed_of_processBlock (by rw [proposerIs]; exact honestProposer)
      honestBlock'
      (fun before => (registered _ (by rw [proposerIs]; exact Finset.mem_insert_self _ _)).imp
        fun _ found => ⟨found.1, found.2 before⟩)
      (fun pq => absurd pq (Nat.not_le_of_lt beforeIzar)) notDue processed
      (fun gloas => absurd gloas beforeGloas) ?_ ?_
    · -- Each vote of the block is that of an honest member of a committee of the gap.
      rintro ⟨index, data⟩ ⟨attestation, listed, sameData, indices, indicesOk, attesting⟩
      have listed' : attestation ∈ attestations := by
        rw [← carried]
        exact Array.mem_toList_iff.mpr listed
      obtain ⟨vote, voteListed, built⟩ := exists_mem_of_forall₂ made.flip listed'
      obtain ⟨slot, member, committeeIndex, members, below, -, -, rfl⟩ :=
        (votesMem vote).mp voteListed
      obtain ⟨dataEq, signers⟩ := honestAttestation_signers electra built
      obtain ⟨honestIndex, committee, committeeOk, seated⟩ :=
        signers indices indicesOk index attesting
      dsimp only at sameData
      rw [sameData, dataEq]
      rw [voteDataEq] at committeeOk
      simp only [electra, ↓reduceIte] at committeeOk
      exact honestVote slot member committeeIndex committee index below committeeOk seated
        honestIndex committeeIndex (fun _ => rfl)
    · -- Each honest member of a committee of the gap has the flag.
      intro altair' slot sameEpoch before within committeeIndex members below committeeOk member
        seated honestMember
      have windowed := (windowMem slot).mpr ⟨sameEpoch, before, within⟩
      have someSigner : honestSigners honest members ≠ [] :=
        List.ne_nil_of_mem (mem_honestSigners.mpr ⟨seated, honestMember⟩)
      have listed := (votesMem (voteData slot committeeIndex, committeeIndex)).mpr
        ⟨slot, windowed, committeeIndex, members, below, committeeOk, someSigner, rfl⟩
      have flag := flagged _ listed (by rw [voteDataEq]; exact targetOk slot windowed) members
        (by rw [voteDataEq]; exact committeeOk) member seated honestMember
      rw [voteDataEq] at flag
      simpa [recentParticipation] using flag


/-! ## From PQ: the groups of the collector -/

/-- From PQ, the data of the honest vote of a slot, which targets the current epoch.

Its index is the payload vote of the slot, and its head the latest block at the slot or before.

Its source is the current justified checkpoint, and its target the block at the epoch's start. -/
def IsVoteData (payloadVote : Slot → UInt64) (state : BeaconState preset fork) (slot : Slot)
    (data : AttestationData) : Prop :=
  data.slot = slot ∧ data.index = payloadVote slot ∧
    getBlockRootAtSlot state slot = .ok data.beaconBlockRoot ∧
    data.source = state.currentJustifiedCheckpoint ∧ data.target.epoch = getCurrentEpoch state ∧
    getBlockRoot state (getCurrentEpoch state) = .ok data.target.root

/-- From PQ, each honest voter of the gap has a signature of its vote that verifies.

It does not say who made the signature.

It is the premise `xmssVotes` of `exists_honestBlock_gathersVotesPq`. -/
def HonestVotesVerify (config : Config) (honest : Finset ValidatorIndex)
    (payloadVote : Slot → UInt64) (gap : Nat) (state : BeaconState preset .pq) : Prop :=
  ∀ (slot : Slot) (index : CommitteeIndex) (members : Array ValidatorIndex)
    (member : ValidatorIndex),
    computeEpochAtSlot preset slot = getCurrentEpoch state → slot < state.slot →
    state.slot.toNat ≤ slot.toNat + gap →
    index < getCommitteeCountPerSlot state (getCurrentEpoch state) →
    getBeaconCommittee state slot index = .ok members → member ∈ members → member ∈ honest →
    ∀ root, IsVoteRoot config payloadVote state slot 0 root → ∃ signature,
      leanXmssVerify (getValidatorXmssPubkey state (by decide) member)
        (pqSigningMessage root) signature = true

/-- From PQ, each honest voter of the gap signs its vote with its registered key.

It holds the seed of the key, and its signer returns a signature of the vote at some leaf. -/
def HonestVotersSign (config : Config) (honest : Finset ValidatorIndex)
    (payloadVote : Slot → UInt64) (gap : Nat) (state : BeaconState preset .pq) : Prop :=
  ∀ (slot : Slot) (index : CommitteeIndex) (members : Array ValidatorIndex)
    (member : ValidatorIndex),
    computeEpochAtSlot preset slot = getCurrentEpoch state → slot < state.slot →
    state.slot.toNat ≤ slot.toNat + gap →
    index < getCommitteeCountPerSlot state (getCurrentEpoch state) →
    getBeaconCommittee state slot index = .ok members → member ∈ members → member ∈ honest →
    ∃ (leaves : Cryptography.Xmss.SingleTree.KeyLeaves) (privkey : Bytes32),
      bytesOfVector (getValidatorXmssPubkey state (by decide) member) =
          Cryptography.Xmss.SingleTree.encodePublicKey
            (Cryptography.Xmss.SingleTree.publicKey privkey leaves) ∧
        -- The signer reads only the signing domain from the state.
        ∀ data, IsVoteData payloadVote state slot data → ∃ (leafIndex : UInt64) (signature : _),
          getAttestationXmssSignature config state (by decide) data leaves privkey leafIndex =
            .ok signature

/-- When the honest voters of the gap sign with their registered keys, their votes verify. -/
theorem HonestVotersSign.votesVerify {honest : Finset ValidatorIndex}
    {payloadVote : Slot → UInt64} {gap : Nat} {state : BeaconState preset .pq}
    (signs : HonestVotersSign config honest payloadVote gap state) :
    HonestVotesVerify config honest payloadVote gap state := by
  intro slot index members member epoch before within below committeeOk seat isHonest root voteRoot
  obtain ⟨leaves, privkey, registered, signer⟩ :=
    signs slot index members member epoch before within below committeeOk seat isHonest
  obtain ⟨data, domain, atSlot, payload, head, source, target, targetRoot, domained, rooted⟩ :=
    voteRoot
  simp only [show Fork.glamsterdam ≤ Fork.pq from by decide, ↓reduceIte] at payload
  obtain ⟨leafIndex, signature, signed⟩ :=
    signer data ⟨atSlot, payload, head, source, target, targetRoot⟩
  obtain ⟨root', rootOf, verifies⟩ :=
    getAttestationXmssSignature_verifies (by decide) rfl rfl registered signed
  -- The signature verifies on the signing root of the data, which is the root of the vote.
  have same : root' = root := by
    simpa [signingRootAtEpoch, domained, rooted, bind, Except.bind, Except.mapError] using
      rootOf.symm
  exact ⟨signature, same ▸ verifies⟩

/-- From PQ, the collector admits a single whose attester signed its data with the registered key.

Its committee position is below the count of its slot, and that committee holds the attester.

The data has a root, which the collector returns. -/
private theorem collectCheck_of_xmssVerify {state : BeaconState preset .pq}
    {s : SingleAttestationPq} {committee : Array ValidatorIndex} {domain : Domain} {root : Root}
    {dataRoot : Root} (inRange : AttestingSetsInRange state)
    (includable : singleDataIncludable state s.data = .ok true)
    (below : s.committeeIndex <
      getCommitteeCountPerSlot state (computeEpochAtSlot preset s.data.slot))
    (committeeOk : getBeaconCommittee state s.data.slot s.committeeIndex = .ok committee)
    (seat : s.attesterIndex ∈ committee)
    (domainOk : getDomain config state DOMAIN_BEACON_ATTESTER (some s.data.target.epoch) =
      .ok domain)
    (rootOk : computeSigningRoot s.data domain = .ok root)
    (verified : leanXmssVerify (getValidatorXmssPubkey state (by decide) s.attesterIndex)
      (pqSigningMessage root) s.signature = true)
    (rooted : hashTreeRoot s.data = .ok dataRoot) :
    collectCheck config .bls state s = .ok (some dataRoot) := by
  -- The collector reads the count at the target epoch, which is the epoch of the slot.
  have slotEpoch := (singleDataIncludable_eq_true includable).slotEpoch
  have counted := getCommitteeCountPerSlotChecked_of_getBeaconCommittee committeeOk
  rw [← slotEpoch] at counted below
  have notAbove : ¬s.committeeIndex ≥ getCommitteeCountPerSlot state s.data.target.epoch :=
    UInt64.not_le.mpr below
  have contains : (!committee.contains s.attesterIndex) = false := by simpa using seat
  -- A member of a committee is active, so the registry holds its record and its key.
  have inside := lt_size_of_mem_getActiveValidatorIndices inRange
    (mem_getActiveValidatorIndices_of_getBeaconCommittee committeeOk seat)
  have found : getValidator state s.attesterIndex =
      .ok state.validators.data[s.attesterIndex.toNat] :=
    getValidator_eq_ok_iff.mpr (Array.getElem?_eq_getElem inside)
  have key : getValidatorXmssPubkey state (by decide) s.attesterIndex =
      state.validators.data[s.attesterIndex.toNat].xmssPubkey := by
    rw [getValidatorXmssPubkey, Array.getElem?_eq_getElem inside]
  have passes : (!SignatureChecks.bls.xmssVerify
      state.validators.data[s.attesterIndex.toNat].xmssPubkey
      (pqSigningMessage root) s.signature) = false := by
    show (!leanXmssVerify _ (pqSigningMessage root) s.signature) = false
    rw [← key, verified]
    rfl
  unfold collectCheck
  simp only [includable, Bool.not_true, counted, notAbove, ↓reduceIte, committeeOk,
    Except.mapError, bind, Except.bind, contains, Bool.false_eq_true, domainOk, found, rootOk,
    passes, rooted, pure, Except.pure]

/-- From PQ, an honest proposer gathers the votes of a gap of at most 16 slots, up to the cap.

The gap is at most `MAX_ATTESTATIONS_PQ` slots, which `capacity` of the conditions states.

The PQ validator guide says that a longer gap can exceed the caps (validator.md:345–347).

The honest votes of one slot share one data, so each slot fills one attestation of the block.

The proposer takes the core voters of the gap first, then its orbit voters.

The block then carries all core voters and up to the orbit cap of orbit voters, within the cap.

The orbit cap is `MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK` (`GathersVotesPq`).

The conditions are those of `exists_honestBlock_gathersVotes`, with these for PQ:

- The slot is a leaf of the VRF tree, and the base reward curve has room.
- The attesting sets are well formed, and the committees of an epoch fit in 64 bits.
- The recent attesting sets are held and meet `OrbitScaleFitAt` for `scale`.
  `B * 2^26` fits for `B = baseRewardCeilingAt .pq`.
  Each stored maximum is at most the Izar cap.
  The budget has room for the rewards of a block of the most signatures.
  It counts `B * max 1 scale` for each signature.
- The signature cap is within the attesters of one slot.
- The proposer holds its registered leanXMSS key, and the honest signer finds its signature.
- The leanXMSS signature of each honest voter of the gap on its vote verifies, an assumption.
  It follows when the voters sign with their registered keys (`HonestVotersSign.votesVerify`).

Then a block of the proposer passes the step of a run, with the signature and state-root checks.

It is a step of an honest continuation, and it gathers the votes of the gap up to the caps.

Or the honest vote data of two slots of the epoch before it differ but have one `hash_tree_root`.

On mainnet, with 1,024 signatures, the room holds for an orbit scale of at most 16,939.

That is with no budget; at a budget of `2^57` it is 16,806 (`signerRoom_mainnet`).

At 32 ETH per candidate and a budget of `2^57` Gwei, funding binds before signer room does.

The first pool that fails has about 17.2 million candidates outside the core.

That is about 551M ETH at 32 ETH each, and the `2^57` budget already fails at that stake.
-/
theorem exists_honestBlock_gathersVotesPq [LawfulSszType (BeaconBlockBody preset .pq)]
    [LawfulSszProjection (BeaconState preset .pq)] [NeZero preset.SYNC_COMMITTEE_SIZE.toNat]
    {budget scoreBound gap scale : Nat}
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
    {state : BeaconState preset .pq} {honest : Finset ValidatorIndex}
    {payloadVote : Slot → UInt64}
    {key : ValidatorIndex → Signatures.SecretKey} {proposer : ValidatorIndex}
    (proposed : getBeaconProposerIndex state = .ok proposer) (honestProposer : proposer ∈ honest)
    (fresh : state.latestBlockHeader.slot < state.slot)
    (notDue : upgradeDue config ⟨.pq, state⟩ = false)
    (conditions : ProposalConditions config honest payloadVote key
        budget scoreBound gap state proposer)
    (inTree : state.slot.toNat < 2 ^ VRF_TREE_DEPTH.toNat)
    (pqRoom : BaseRewardRoom state)
    -- Each stored maximum is at most the largest one that a request can set.
    (storedBound : ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (sets : AttestingSetsWellFormed state) (held : AttestingSetHeld state (getCurrentEpoch state))
    (previousHeld : AttestingSetHeld state (getPreviousEpoch state))
    (fitPrevious : OrbitScaleFitAt state (by decide) (getPreviousEpoch state) scale)
    (fitCurrent : OrbitScaleFitAt state (by decide) (getCurrentEpoch state) scale)
    (wide : preset.baseRewardCeilingAt .pq * 2 ^ 26 < 2 ^ 64)
    (signerRoom : budget + preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
      (64 * (preset.baseRewardCeilingAt .pq * max 1 scale)) / 448 +
        preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat *
          (64 * (preset.baseRewardCeilingAt .pq * max 1 scale)) < 2 ^ 64)
    (committeeRoom : state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The proposer holds the seed of the key that the state registers for it.
    --
    -- It signs at a leaf of its own.
    --
    -- Its leanXMSS signature of each honest block, with any state root, is found.
    (xmssSigns : ∃ (leaves : Cryptography.Xmss.SingleTree.KeyLeaves) (privkey : Bytes32)
      (leafIndex : UInt64),
      bytesOfVector (getValidatorXmssPubkey state (by decide) proposer) =
          Cryptography.Xmss.SingleTree.encodePublicKey
            (Cryptography.Xmss.SingleTree.publicKey privkey leaves) ∧
      ∀ block : BeaconBlock preset .pq, HonestBlock config state (key proposer) block →
        ∀ root, ∃ signature, getBlockXmssSignature config state (by decide)
          { block with stateRoot := root } leaves privkey leafIndex = .ok signature)
    -- Each honest voter of the gap signs the root of its vote with its registered key.
    (xmssVotes : ∀ (slot : Slot) (index : CommitteeIndex) (members : Array ValidatorIndex)
      (member : ValidatorIndex),
      computeEpochAtSlot preset slot = getCurrentEpoch state → slot < state.slot →
      state.slot.toNat ≤ slot.toNat + gap →
      index < getCommitteeCountPerSlot state (getCurrentEpoch state) →
      getBeaconCommittee state slot index = .ok members → member ∈ members → member ∈ honest →
      ∀ root, IsVoteRoot config payloadVote state slot 0 root → ∃ signature,
        leanXmssVerify (getValidatorXmssPubkey state (by decide) member)
          (pqSigningMessage root) signature = true) :
    (∃ (after : BeaconState preset .pq) (engine : ExecutionEngine preset .pq)
      (signed : SignedBeaconBlock preset .pq) (due : upgradeDue config ⟨.pq, state⟩ = false)
      (ok : applySignedBlock config .bls engine state signed true = .ok after),
      (Step.block engine signed due ok).Honest config honest payloadVote key ∧
        GathersVotesPq honest gap state after) ∨
      -- Or the honest data of two slots of the epoch collide under `hash_tree_root`.
      ∃ (slot other : Slot) (data otherData : AttestationData) (root : Root),
        computeEpochAtSlot preset slot = getCurrentEpoch state ∧ slot < state.slot ∧
        computeEpochAtSlot preset other = getCurrentEpoch state ∧ other < state.slot ∧
        IsVoteData payloadVote state slot data ∧ IsVoteData payloadVote state other otherData ∧
        data ≠ otherData ∧ hashTreeRoot data = .ok root ∧ hashTreeRoot otherData = .ok root := by
  classical
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := roots.twoSlots
    omega
  have reach := roots.reach
  have positions : 0 < preset.MAX_COMMITTEES_PER_SLOT.toNat := committeesPositive
  have epochNat : (getCurrentEpoch state).toNat =
      state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    rw [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div]
  obtain ⟨window, windowMem, windowLength⟩ := exists_window state gap positive
  -- The gap holds at most the attestations of a block, one for each slot.
  have gapFits : gap ≤ preset.MAX_ATTESTATIONS_PQ.toNat := by
    have capacity := conditions.capacity
    simpa [parameters, show Fork.pectra ≤ Fork.pq from by decide] using capacity
  -- A slot of the gap is in the epoch of the state and before it, so within one epoch of it.
  have withinEpoch : ∀ slot ∈ window,
      state.slot.toNat < slot.toNat + preset.SLOTS_PER_EPOCH.toNat := by
    intro slot member
    obtain ⟨sameEpoch, -, -⟩ := (windowMem slot).mp member
    have slotEpochNat := congrArg UInt64.toNat sameEpoch
    simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div] at slotEpochNat
    have low := Nat.div_mul_le_self slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have high := Nat.lt_mul_div_succ state.slot.toNat positive
    rw [slotEpochNat] at low
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm] at high
    omega
  -- A read of a root that has a value gives that value.
  obtain ⟨rootOf, rootOfOk⟩ : ∃ rootOf : Except AccessorError Root → Root,
      ∀ result root, result = .ok root → rootOf result = root :=
    ⟨fun result => match result with
      | .ok root => root
      | .error _ => default, fun _ _ read => by subst read; rfl⟩
  -- The head of each slot of the gap has a root.
  have headOk : ∀ slot ∈ window,
      getBlockRootAtSlot state slot = .ok (rootOf (getBlockRootAtSlot state slot)) := by
    intro slot member
    obtain ⟨-, before, -⟩ := (windowMem slot).mp member
    have before' := UInt64.lt_iff_toNat_lt.mp before
    have within := withinEpoch slot member
    obtain ⟨root, read⟩ := getBlockRootAtSlot_exists (state := state) (slot := slot) before'
      (by have := conditions.slotRoom; omega) (by omega) (by omega)
    rw [read, rootOfOk _ _ rfl]
  -- The first slot of the current epoch has a root, once the gap holds a slot.
  have targetOk : ∀ slot ∈ window, getBlockRoot state (getCurrentEpoch state) =
      .ok (rootOf (getBlockRoot state (getCurrentEpoch state))) := by
    intro slot member
    obtain ⟨sameEpoch, before, -⟩ := (windowMem slot).mp member
    have before' := UInt64.lt_iff_toNat_lt.mp before
    have slotEpochNat := congrArg UInt64.toNat sameEpoch
    simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div] at slotEpochNat
    have low := Nat.div_mul_le_self slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have high := Nat.lt_mul_div_succ state.slot.toNat positive
    have startLe := Nat.div_mul_le_self state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    rw [slotEpochNat] at low
    obtain ⟨root, read⟩ := getBlockRoot_exists (state := state) (epoch := getCurrentEpoch state)
      (by rw [epochNat]; omega) (by rw [epochNat]; have := conditions.slotRoom; omega)
      (by rw [epochNat]; rw [Nat.mul_add, Nat.mul_one] at high; rw [Nat.mul_comm]; omega)
    rw [read, rootOfOk _ _ rfl]
  -- The data of the honest vote of a slot; from PQ its index is the payload vote of the slot.
  obtain ⟨voteData, voteDataEq⟩ : ∃ voteData : Slot → AttestationData, ∀ slot, voteData slot =
      { slot, index := payloadVote slot,
        beaconBlockRoot := rootOf (getBlockRootAtSlot state slot),
        source := state.currentJustifiedCheckpoint,
        target :=
          ⟨getCurrentEpoch state, rootOf (getBlockRoot state (getCurrentEpoch state))⟩ } :=
    ⟨_, fun _ => rfl⟩
  have voteDataIs : ∀ slot ∈ window, IsVoteData payloadVote state slot (voteData slot) := by
    intro slot member
    unfold IsVoteData
    rw [voteDataEq]
    exact ⟨rfl, rfl, headOk slot member, rfl, rfl, targetOk slot member⟩
  -- The vote of a slot has a signing root under the attester domain, and a root of its own.
  have rootOfVote : ∀ slot : Slot, ∃ (domain : Domain) (root : Root),
      getDomain config state DOMAIN_BEACON_ATTESTER (some (voteData slot).target.epoch) =
        .ok domain ∧ computeSigningRoot (voteData slot) domain = .ok root := by
    intro slot
    obtain ⟨domain, domained⟩ := getDomain_total config state DOMAIN_BEACON_ATTESTER
      (some (voteData slot).target.epoch)
    obtain ⟨root, rooted⟩ := computeSigningRoot_total (voteData slot)
      (AlwaysSized.sized _) domain
    exact ⟨domain, root, domained, rooted⟩
  choose domainOf signingOf domainOk signingOk using rootOfVote
  have dataRooted : ∀ slot : Slot, ∃ root, hashTreeRoot (voteData slot) = .ok root :=
    fun slot => hashTreeRoot_total (AlwaysSized.sized _)
  choose dataRoot dataRootOk using dataRooted
  have voteRoot : ∀ slot ∈ window,
      IsVoteRoot config payloadVote state slot 0 (signingOf slot) := by
    intro slot member
    refine ⟨voteData slot, domainOf slot, ?_, ?_, ?_, ?_, ?_, ?_, domainOk slot,
      signingOk slot⟩
    all_goals first
      | (rw [voteDataEq]; done)
      | (rw [voteDataEq]; simp [show Fork.glamsterdam ≤ Fork.pq from by decide]; done)
      | (rw [voteDataEq]; exact headOk slot member)
      | (rw [voteDataEq]; exact targetOk slot member)
  -- Each voter of the gap has a seat in a committee of a slot of the gap, and a signature there.
  have seated : ∀ v : ValidatorIndex, ∃ (slot : Slot) (index : CommitteeIndex)
      (members : Array ValidatorIndex), v ∈ gapVoters honest gap state →
      slot ∈ window ∧ index < getCommitteeCountPerSlot state (getCurrentEpoch state) ∧
      getBeaconCommittee state slot index = .ok members ∧ v ∈ members := by
    intro v
    by_cases voter : v ∈ gapVoters honest gap state
    · obtain ⟨-, slot, index, members, sameEpoch, before, within, below, committeeOk, seat⟩ :=
        Finset.mem_filter.mp voter
      exact ⟨slot, index, members, fun _ =>
        ⟨(windowMem slot).mpr ⟨sameEpoch, before, within⟩, below, committeeOk, seat⟩⟩
    · exact ⟨0, 0, #[], fun inside => absurd inside voter⟩
  choose slotOf indexOf membersOf seatOf using seated
  have honestOf : ∀ v ∈ gapVoters honest gap state, v ∈ honest :=
    fun v voter => (Finset.mem_filter.mp voter).1
  have signs : ∀ v : ValidatorIndex, ∃ signature : XMSSSignature,
      v ∈ gapVoters honest gap state →
      leanXmssVerify (getValidatorXmssPubkey state (by decide) v)
        (pqSigningMessage (signingOf (slotOf v)))
        signature = true := by
    intro v
    by_cases voter : v ∈ gapVoters honest gap state
    · obtain ⟨member, below, committeeOk, seat⟩ := seatOf v voter
      obtain ⟨sameEpoch, before, within⟩ := (windowMem _).mp member
      obtain ⟨signature, verified⟩ := xmssVotes _ _ _ v sameEpoch before within below
        committeeOk seat (honestOf v voter) _ (voteRoot _ member)
      exact ⟨signature, fun _ => verified⟩
    · exact ⟨default, fun inside => absurd inside voter⟩
  choose signatureOf signatureOk using signs
  -- The single attestation of each voter of the gap, in the order of the set.
  obtain ⟨single, singleEq⟩ : ∃ single : ValidatorIndex → SingleAttestationPq, ∀ v,
      single v = ⟨indexOf v, v, voteData (slotOf v), signatureOf v⟩ := ⟨_, fun _ => rfl⟩
  -- The orbit of the current epoch, which the state holds, splits the voters into core and orbit.
  obtain ⟨currentSet, currentSetOk⟩ := held (by decide)
  set isOrbit : ValidatorIndex → Bool := fun v => currentSet.orbit.data.contains v with isOrbitEq
  set coreVoters := (gapVoters honest gap state).toList.filter (fun v => !isOrbit v)
    with coreVotersEq
  set orbitVoters := (gapVoters honest gap state).toList.filter isOrbit with orbitVotersEq
  -- The core voters come first, so the orbit cap skips none of them.
  set voters := coreVoters ++ orbitVoters with votersEq
  set singles := voters.map single with singlesEq
  have votersMem : ∀ v, v ∈ voters ↔ v ∈ gapVoters honest gap state := fun v => by
    simp only [votersEq, coreVotersEq, orbitVotersEq, List.mem_append, List.mem_filter,
      Finset.mem_toList]
    cases isOrbit v <;> simp
  have votersNodup : voters.Nodup := by
    rw [votersEq, List.nodup_append]
    refine ⟨(Finset.nodup_toList _).filter _, (Finset.nodup_toList _).filter _, ?_⟩
    intro a aIn b bIn same
    subst same
    simp only [coreVotersEq, orbitVotersEq, List.mem_filter] at aIn bIn
    simp [bIn.2] at aIn
  -- A voter's orbit read is that of the current epoch's set.
  have orbitRead : ∀ v ∈ gapVoters honest gap state,
      collectOrbit state (single v) = .ok (isOrbit v) := by
    intro v voter
    have sameEpoch := ((windowMem _).mp (seatOf v voter).1).1
    have slotEq : computeEpochAtSlot preset (single v).data.slot = getCurrentEpoch state := by
      rw [singleEq, voteDataEq]
      exact sameEpoch
    simp only [collectOrbit, slotEq, currentSetOk, Except.mapError, bind, Except.bind, pure,
      Except.pure, isOrbitEq]
    rw [singleEq]
  have orbitSingle : ∀ v ∈ gapVoters honest gap state,
      isOrbitSingle state (single v) = isOrbit v := fun v voter => by
    simp [isOrbitSingle, orbitRead v voter]
  have inOrbit : ∀ v, InCurrentOrbit state v ↔ isOrbit v = true := fun v => by
    simp only [InCurrentOrbit, isOrbitEq, Array.contains_iff_mem]
    constructor
    · rintro ⟨_, set, setOk, mem⟩
      rw [currentSetOk, Except.ok.injEq] at setOk
      exact setOk ▸ mem
    · exact fun mem => ⟨by decide, currentSet, currentSetOk, mem⟩
  -- The single of each voter is eligible, at the root of the data of its slot.
  have eligible : ∀ v ∈ gapVoters honest gap state,
      collectCheck config .bls state (single v) = .ok (some (dataRoot (slotOf v))) := by
    intro v voter
    obtain ⟨member, below, committeeOk, seat⟩ := seatOf v voter
    have sameEpoch := ((windowMem _).mp member).1
    -- The vote data of the slot meets the conditions of attestation processing.
    have includable : singleDataIncludable state (single v).data = .ok true := by
      obtain ⟨sameEpoch', before, within⟩ := (windowMem (slotOf v)).mp member
      obtain ⟨small, sameSlot⟩ :=
        conditions.payloadVotes (by decide) (slotOf v) sameEpoch' before within
      rw [singleEq, voteDataEq]
      refine singleDataIncludable_of_conditions (by have := roots.twoSlots; omega) gloasRoots
        conditions.slotRoom (.inr rfl) sameEpoch'.symm before ?_ (by simp)
        ⟨small, sameSlot _ rfl (headOk (slotOf v) member)⟩
      have := UInt64.lt_iff_toNat_lt.mp before
      dsimp only
      omega
    rw [singleEq] at includable ⊢
    refine collectCheck_of_xmssVerify (committee := membersOf v) sets.inRange includable ?_ ?_
      seat (domainOk _)
      (signingOk _) (signatureOk v voter) (dataRootOk _)
    · show indexOf v < getCommitteeCountPerSlot state
        (computeEpochAtSlot preset (voteData (slotOf v)).slot)
      rw [voteDataEq]
      dsimp only
      rw [sameEpoch]
      exact below
    · show getBeaconCommittee state (voteData (slotOf v)).slot (indexOf v) = .ok (membersOf v)
      rw [voteDataEq]
      exact committeeOk
  have singleOf : ∀ s ∈ singles, ∃ v ∈ gapVoters honest gap state, s = single v := by
    intro s listed
    obtain ⟨v, vIn, rfl⟩ := List.mem_map.mp listed
    exact ⟨v, (votersMem v).mp vIn, rfl⟩
  -- Eligible singles with one root have one data, unless two honest data of the gap collide.
  by_cases sameData : SameDataAtRoot config .bls state singles
  swap
  · right
    simp only [SameDataAtRoot, not_forall] at sameData
    obtain ⟨a, aIn, b, bIn, r, aOk, bOk, differ⟩ := sameData
    obtain ⟨v, voter, rfl⟩ := singleOf a aIn
    obtain ⟨w, other, rfl⟩ := singleOf b bIn
    rw [eligible v voter, Except.ok.injEq, Option.some.injEq] at aOk
    rw [eligible w other, Except.ok.injEq, Option.some.injEq] at bOk
    obtain ⟨vMember, -⟩ := seatOf v voter
    obtain ⟨wMember, -⟩ := seatOf w other
    obtain ⟨vEpoch, vBefore, -⟩ := (windowMem _).mp vMember
    obtain ⟨wEpoch, wBefore, -⟩ := (windowMem _).mp wMember
    rw [singleEq, singleEq] at differ
    exact ⟨_, _, _, _, r, vEpoch, vBefore, wEpoch, wBefore, voteDataIs _ vMember,
      voteDataIs _ wMember, differ, aOk ▸ dataRootOk _, bOk ▸ dataRootOk _⟩
  left
  -- The first singles, up to the signature cap, fit both caps of the collector.
  --
  -- An honest block carries no attester slashing, so the signature budget is the cap.
  set cap := preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat with capEq
  set orbitCap := preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat with orbitCapEq
  -- The chosen voters: the core voters, then up to the orbit cap of orbit voters, up to the cap.
  set chosen := (coreVoters ++ orbitVoters.take orbitCap).take cap with chosenEq
  have chosenPrefix : chosen <+: voters :=
    (List.take_prefix _ _).trans ((List.prefix_append_right_inj coreVoters).mpr
      (List.take_prefix _ _))
  obtain ⟨rest, restEq⟩ := chosenPrefix
  set pre := chosen.map single with preEq
  set suf := rest.map single with sufEq
  have split : singles = pre ++ suf := by
    rw [singlesEq, ← restEq, List.map_append]
  have chosenIn : ∀ v ∈ chosen, v ∈ gapVoters honest gap state := fun v vIn =>
    (votersMem v).mp (restEq ▸ List.mem_append_left _ vIn)
  have signaturesFit : (demandPairs config .bls state pre).length ≤ cap := by
    unfold demandPairs
    refine (List.dedup_sublist _).length_le.trans ?_
    refine (List.length_filterMap_le _ _).trans ?_
    rw [preEq, List.length_map, chosenEq, List.length_take]
    exact Nat.min_le_left _ _
  -- The chosen singles hold at most the orbit cap of orbit singles: the core voters hold none.
  have orbitFit : (pre.filter (isOrbitSingle state)).length ≤ orbitCap := by
    rw [preEq, List.filter_map, List.length_map]
    have same : chosen.filter (isOrbitSingle state ∘ single) = chosen.filter isOrbit :=
      List.filter_congr fun v vIn => by simp [orbitSingle v (chosenIn v vIn)]
    rw [same]
    refine ((List.take_sublist _ _).filter _).length_le.trans ?_
    have noCore : coreVoters.filter isOrbit = [] := by
      rw [List.filter_eq_nil_iff]
      intro v vIn
      simp only [coreVotersEq, List.mem_filter, Bool.not_eq_true'] at vIn
      simp [vIn.2]
    rw [List.filter_append, noCore, List.nil_append]
    exact (List.length_filter_le _ _).trans (List.length_take_le _ _)
  have groupsFit : ((demandPairs config .bls state pre).map (·.1)).dedup.length ≤
      preset.MAX_ATTESTATIONS_PQ.toNat := by
    -- Each root of the demand is the data root of a slot of the gap.
    have rootsIn : ∀ r ∈ (demandPairs config .bls state pre).map (·.1),
        r ∈ window.map dataRoot := by
      intro r listed
      obtain ⟨p, pIn, rfl⟩ := List.mem_map.mp listed
      obtain ⟨s, sIn, sOk, -⟩ := mem_demandPairs.mp pIn
      obtain ⟨v, voter, rfl⟩ := singleOf s (by rw [split]; exact List.mem_append_left _ sIn)
      rw [eligible v voter, Except.ok.injEq, Option.some.injEq] at sOk
      exact List.mem_map.mpr ⟨slotOf v, (seatOf v voter).1, sOk⟩
    rw [← List.card_toFinset]
    refine ((Finset.card_le_card fun r rIn => List.mem_toFinset.mpr
      (rootsIn r (List.mem_toFinset.mp rIn))).trans (List.toFinset_card_le _)).trans ?_
    rw [List.length_map]
    omega
  -- The committees of each group fit the bits of an attestation.
  --
  -- Its members are singles of voters, so each names a committee of a slot of the gap.
  --
  -- The current epoch bounds that committee, and its index is below the count of the slot.
  have committeesFit : ∀ (data : AttestationData) (members : List SingleAttestationPq),
      (∀ m ∈ members, m ∈ pre ++ suf ∧ m.data = data ∧
        ∃ key, collectCheck config .bls state m = .ok (some key)) →
      ∀ committees, List.Forall₂ (fun i c => getBeaconCommittee state data.slot i = .ok c)
        (sortedSet (members.map (·.committeeIndex))) committees →
      (committees.map Array.size).sum ≤ maxAttesters preset .pq := by
    intro data members inMembers committees reads
    -- Each index of the group is that of a voter, at the slot of the data.
    have indexOfMember : ∀ i ∈ sortedSet (members.map (·.committeeIndex)), ∃ v ∈
        gapVoters honest gap state, i = indexOf v ∧ data.slot = slotOf v := by
      intro i iIn
      obtain ⟨m, mIn, rfl⟩ := List.mem_map.mp (mem_sortedSet.mp iIn)
      obtain ⟨mSingle, mData, -⟩ := inMembers m mIn
      rw [← split] at mSingle
      obtain ⟨v, voter, rfl⟩ := singleOf m mSingle
      rw [singleEq] at mData ⊢
      refine ⟨v, voter, rfl, ?_⟩
      rw [← mData, voteDataEq]
    -- Each committee read has at most the largest size of a committee.
    have back : ∀ {l : List CommitteeIndex} {cs : List (Array ValidatorIndex)},
        List.Forall₂ (fun i c => getBeaconCommittee state data.slot i = .ok c) l cs →
        ∀ c ∈ cs, ∃ i ∈ l, getBeaconCommittee state data.slot i = .ok c := by
      intro l cs rel
      induction rel with
      | nil => intro c cIn; cases cIn
      | cons read _ ih =>
        intro c cIn
        rcases List.mem_cons.mp cIn with rfl | cIn
        · exact ⟨_, List.mem_cons_self, read⟩
        · obtain ⟨i, iIn, r⟩ := ih c cIn
          exact ⟨i, List.mem_cons_of_mem _ iIn, r⟩
    have sized : ∀ c ∈ committees, c.size ≤ preset.MAX_VALIDATORS_PER_COMMITTEE.toNat := by
      intro c cIn
      obtain ⟨i, iIn, read⟩ := back reads c cIn
      obtain ⟨v, voter, rfl, slotEq⟩ := indexOfMember i iIn
      obtain ⟨member, below, -, -⟩ := seatOf v voter
      rw [slotEq] at read
      exact conditions.committeeSizes (slotOf v) (indexOf v) c ((windowMem _).mp member).1
        below read
    -- The indices are distinct and below the count of committees, so at most that many.
    have fewIndices : (sortedSet (members.map (·.committeeIndex))).length ≤
        preset.MAX_COMMITTEES_PER_SLOT.toNat := by
      have count := toNat_getCommitteeCountPerSlot_le state (getCurrentEpoch state)
        committeesPositive
      have nodup := (sortedSet_sorted (members.map (·.committeeIndex))).imp
        (fun lt => UInt64.ne_of_lt lt)
      have inRange : ∀ i ∈ (sortedSet (members.map (·.committeeIndex))).map UInt64.toNat,
          i ∈ Finset.range (getCommitteeCountPerSlot state (getCurrentEpoch state)).toNat := by
        intro i iIn
        obtain ⟨j, jIn, rfl⟩ := List.mem_map.mp iIn
        obtain ⟨v, voter, rfl, -⟩ := indexOfMember j jIn
        exact Finset.mem_range.mpr (UInt64.lt_iff_toNat_lt.mp (seatOf v voter).2.1)
      have injective : ((sortedSet (members.map (·.committeeIndex))).map UInt64.toNat).Nodup :=
        (List.nodup_map_iff_inj_on nodup).mpr fun _ _ _ _ same => UInt64.toNat_inj.mp same
      rw [← List.length_map (f := UInt64.toNat), ← List.toFinset_card_of_nodup injective]
      exact (Finset.card_le_card fun i iIn => inRange i (List.mem_toFinset.mp iIn)).trans
        ((Finset.card_range _).le.trans count)
    have total := Base.sum_map_le (xs := committees) (f := Array.size)
      (high := preset.MAX_VALIDATORS_PER_COMMITTEE.toNat) sized
    rw [← reads.length_eq] at total
    simp only [maxAttesters, show Fork.pectra ≤ Fork.pq by decide, ↓reduceIte]
    exact total.trans (Nat.mul_comm _ _ ▸ Nat.mul_le_mul_left _ fewIndices)
  rw [split] at sameData
  obtain ⟨groups, collected, covered⟩ := computeBlockAttestations_covers
    (Classical.choose_spec (computeBlockAttestations_ok (config := config) (checks := .bls)
      (state := state) (singles := pre ++ suf)
      (attesterSlashings := [])
      (fun s sIn => by
        rw [← split] at sIn
        obtain ⟨v, voter, rfl⟩ := singleOf s sIn
        exact ⟨_, eligible v voter⟩)
      sameData signatureBudget (Nat.zero_le _) fun _ looped _ data members gIn =>
        committeesFit data members fun m mIn =>
          let facts := collected_group_members looped sameData gIn m mIn
          ⟨facts.1, facts.2.1, _, facts.2.2⟩))
    conditions.holds.within sets.nodup sets.inRange committeeRoom
    (by rw [slashingSignatureCount_nil, Nat.add_zero]; exact signaturesFit) groupsFit orbitFit
    sameData
  set out := Classical.choose (computeBlockAttestations_ok (config := config) (checks := .bls)
      (state := state) (singles := pre ++ suf)
      (attesterSlashings := [])
      (fun s sIn => by
        rw [← split] at sIn
        obtain ⟨v, voter, rfl⟩ := singleOf s sIn
        exact ⟨_, eligible v voter⟩)
      sameData signatureBudget (Nat.zero_le _) fun _ looped _ data members gIn =>
        committeesFit data members fun m mIn =>
          let facts := collected_group_members looped sameData gIn m mIn
          ⟨facts.1, facts.2.1, _, facts.2.2⟩) with outEq
  -- Each group holds the data of a slot of the gap.
  have groupSlot : ∀ g ∈ groups, ∃ slot ∈ window, g.1 = voteData slot := by
    intro g gIn
    obtain ⟨a, -, group⟩ := exists_mem_of_forall₂ collected.2.2.1 gIn
    obtain ⟨-, nonempty, -, members, -⟩ := group
    obtain ⟨m, mIn⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨mInput, mData, -⟩ := members m mIn
    rw [← split] at mInput
    obtain ⟨v, voter, rfl⟩ := singleOf m mInput
    rw [singleEq] at mData
    exact ⟨slotOf v, (seatOf v voter).1, mData.symm⟩
  have groupsLength : groups.length = out.toList.length := collected.2.2.1.length_eq
  have lengthFits : out.toList.length ≤ (parameters preset .pq).MAX_ATTESTATIONS.toNat := by
    rw [← groupsLength]
    simpa [parameters, show Fork.pectra ≤ Fork.pq from by decide] using collected.1
  obtain ⟨engine, block, honestBlock, carried, -, -, -, -, -, bodySized, withdraws, afterSized⟩ :=
    conditions.complete out.toList lengthFits
  have proposerIs : block.proposerIndex = proposer :=
    Except.ok.inj (honestBlock.proposer.symm.trans proposed)
  have carriedArray : block.body.attestations.data = out := Array.toList_inj.mp carried
  rw [← carriedArray] at collected
  obtain ⟨validator, found, -⟩ := conditions.registered proposer honestProposer
  -- The groups hold at most the signature cap of members.
  have signers := Nat.mul_le_mul_right (64 * (preset.baseRewardCeilingAt .pq * max 1 scale))
    (Nat.le_of_add_right_le collected.2.1)
  have shares := Nat.div_le_div_right (c := 448) signers
  obtain ⟨after, processed, flagged⟩ := processBlock_honestBlock_collected apart honestBlock
    ⟨validator, by rw [proposerIs]; exact found, conditions.unslashed _ found⟩
    fresh inTree periodFits conditions.scores (bodySized (by decide))
    (withdraws (by decide)) roots gloasRoots conditions.slotRoom increment scaled incrementLe
    conditions.holds conditions.participation storedBound (conditions.paymentRoom (by decide))
    pqRoom positions collected sets held previousHeld fitPrevious fitCurrent wide
    (Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left shares _) signers) signerRoom)
    (fun g gIn => by
      obtain ⟨slot, -, eq⟩ := groupSlot g gIn
      rw [eq, voteDataEq]
      exact .inr rfl)
    (fun g gIn => by
      obtain ⟨slot, member, eq⟩ := groupSlot g gIn
      rw [eq, voteDataEq]
      exact ((windowMem slot).mp member).1.symm)
    (fun g gIn => by
      obtain ⟨slot, member, eq⟩ := groupSlot g gIn
      rw [eq, voteDataEq]
      exact UInt64.lt_iff_toNat_lt.mp ((windowMem slot).mp member).2.1)
    (fun g gIn => by
      obtain ⟨slot, member, eq⟩ := groupSlot g gIn
      rw [eq, voteDataEq]
      have := UInt64.lt_iff_toNat_lt.mp ((windowMem slot).mp member).2.1
      dsimp only
      omega)
    (fun g gIn => by
      obtain ⟨slot, -, eq⟩ := groupSlot g gIn
      rw [eq, voteDataEq]
      simp)
    (fun g gIn => by
      obtain ⟨slot, member, eq⟩ := groupSlot g gIn
      obtain ⟨sameEpoch, before, within⟩ := (windowMem slot).mp member
      obtain ⟨small, sameSlot⟩ := conditions.payloadVotes (by decide) slot sameEpoch before within
      rw [eq, voteDataEq]
      exact ⟨small, sameSlot _ rfl (headOk slot member)⟩)
  have honestBlock' : HonestBlock config state (key block.proposerIndex) block := by
    rw [proposerIs]
    exact honestBlock
  refine exists_signed_of_processBlock (by rw [proposerIs]; exact honestProposer)
    honestBlock' (fun before => absurd before (by decide))
    (fun _ => by
      obtain ⟨leaves, privkey, leafIndex, registeredKey, found⟩ := xmssSigns
      exact ⟨leaves, privkey, leafIndex, by rw [proposerIs]; exact registeredKey,
        found block honestBlock⟩)
    notDue processed (fun gloas => afterSized gloas after processed) ?_ ?_
  · -- Each vote of the block is that of an honest voter of the gap, on the data of its slot.
    rintro ⟨index, data⟩ ⟨attestation, listed, sameVote, indices, indicesOk, attesting⟩
    obtain ⟨g, gIn, group⟩ := exists_mem_of_forall₂ collected.2.2.1.flip
      (Array.mem_toList_iff.mpr listed)
    obtain ⟨slot, member, eq⟩ := groupSlot g gIn
    obtain ⟨sameEpoch, before, within⟩ := (windowMem slot).mp member
    have slotEpoch : g.1.target.epoch = computeEpochAtSlot preset g.1.slot := by
      rw [eq, voteDataEq]
      exact sameEpoch.symm
    have payload : g.1.index < 2 := by
      rw [eq, voteDataEq]
      exact (conditions.payloadVotes (by decide) slot sameEpoch before within).1
    obtain ⟨-, attestingOk, -⟩ := CollectedGroup.reads group positions slotEpoch payload
    rw [attestingOk, Except.ok.injEq] at indicesOk
    subst indicesOk
    obtain ⟨m, mIn, rfl⟩ := List.mem_map.mp attesting
    obtain ⟨mInput, mData, -⟩ := group.2.2.2.1 m (List.mem_mergeSort.mp mIn)
    rw [← split] at mInput
    obtain ⟨v, voter, rfl⟩ := singleOf m mInput
    obtain ⟨vMember, below, committeeOk, seat⟩ := seatOf v voter
    obtain ⟨vEpoch, -, -⟩ := (windowMem _).mp vMember
    have dataIs : data = voteData (slotOf v) := by
      dsimp only at sameVote
      rw [sameVote, group.1, ← mData, singleEq]
    rw [singleEq] at ⊢
    dsimp only
    rw [dataIs]
    refine ⟨honestOf v voter, ?_, ?_, ?_, ?_, ?_, ⟨indexOf v, membersOf v, below, ?_, seat, ?_⟩⟩
    all_goals rw [voteDataEq]
    · exact vEpoch
    · exact headOk _ vMember
    · exact targetOk _ vMember
    · exact committeeOk
    · simp [show Fork.glamsterdam ≤ Fork.pq from by decide]
  · -- The chosen voters, core first and then up to the orbit cap of orbit voters, have the flag.
    intro altair
    have flaggedOf : ∀ v ∈ chosen, v ∈ gapVoters honest gap state →
        TargetFlagAt (after.currentEpochParticipation altair) v.toNat := by
      intro v vChosen voter
      have inPrefix : single v ∈ pre := List.mem_map_of_mem vChosen
      obtain ⟨g, gIn, gData, m, mIn, mIndex⟩ :=
        covered (single v) inPrefix _ (eligible v voter)
      obtain ⟨slot, member, eq⟩ := groupSlot g gIn
      have flag := flagged g gIn (by rw [eq, voteDataEq]; exact targetOk slot member) m mIn
      rw [mIndex, singleEq] at flag
      have current : (g.1.target.epoch == getCurrentEpoch state) = true := by
        rw [eq, voteDataEq]
        simp
      rw [current] at flag
      simpa [recentParticipation] using flag
    have chosenNodup : chosen.Nodup := by
      rw [← restEq] at votersNodup
      exact votersNodup.sublist (List.sublist_append_left _ _)
    -- A filter of the voters counts the filter of the gap voters with the same test.
    have counted : ∀ (p : ValidatorIndex → Prop) [DecidablePred p] (q : ValidatorIndex → Bool),
        (∀ v ∈ gapVoters honest gap state, q v = true ↔ p v) →
        ((gapVoters honest gap state).toList.filter q).length =
          ((gapVoters honest gap state).filter p).card := by
      intro p _ q same
      rw [← List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _)]
      congr 1
      ext v
      simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, Finset.mem_filter]
      exact ⟨fun ⟨vIn, test⟩ => ⟨vIn, (same v vIn).mp test⟩,
        fun ⟨vIn, test⟩ => ⟨vIn, (same v vIn).mpr test⟩⟩
    have coreCount : coreVoters.length =
        ((gapVoters honest gap state).filter fun member => ¬InCurrentOrbit state member).card :=
      counted _ _ fun v _ => by rw [inOrbit]; simp
    have orbitCount : orbitVoters.length =
        ((gapVoters honest gap state).filter (InCurrentOrbit state)).card :=
      counted _ _ fun v _ => (inOrbit v).symm
    have chosenCard : chosen.toFinset.card =
        min cap (((gapVoters honest gap state).filter fun member =>
            ¬InCurrentOrbit state member).card +
          min orbitCap ((gapVoters honest gap state).filter (InCurrentOrbit state)).card) := by
      rw [List.toFinset_card_of_nodup chosenNodup, chosenEq, List.length_take, List.length_append,
        List.length_take, coreCount, orbitCount, Nat.min_comm orbitCap]
    -- Each chosen voter holds the flag.
    have flaggedChosen : ∀ v ∈ chosen,
        TargetFlagAt (after.currentEpochParticipation altair) v.toNat := by
      intro v vChosen
      exact flaggedOf v vChosen (chosenIn v vChosen)
    refine ⟨?_, fun fits v voter outside => flaggedChosen v ?_⟩
    · rw [← chosenCard]
      exact Finset.card_le_card fun v vIn =>
        Finset.mem_filter.mpr ⟨chosenIn v (List.mem_toFinset.mp vIn),
          flaggedChosen v (List.mem_toFinset.mp vIn)⟩
    · -- The core voters fit the cap, so the cap keeps all of them.
      have short : coreVoters.length ≤ cap := coreCount ▸ fits
      have core : v ∈ coreVoters := by
        simp only [coreVotersEq, List.mem_filter, Finset.mem_toList]
        refine ⟨voter, ?_⟩
        have notOrbit : isOrbit v = false := by
          cases test : isOrbit v
          · rfl
          · exact absurd ((inOrbit v).mpr test) outside
        simp [notOrbit]
      rw [chosenEq, List.take_append, List.take_of_length_le short]
      exact List.mem_append_left _ core

end EthLib.Consensus
