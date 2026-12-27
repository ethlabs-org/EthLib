module

public import EthLib.Consensus.Proofs.HonestBlockAttestations
public import EthLib.Consensus.Proofs.ForkChoice.SharedAncestry
public import EthLib.Consensus.Proofs.ForkChoice.ReachableRules
public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.RunKept
public import EthLib.Consensus.Proofs.Transition.SigningContextKept
public import EthLib.Consensus.Proofs.Transition.ValidatorKeys
public import EthLib.Consensus.Proofs.Gossip.Attestation
import EthLib.Base.Except
import EthLib.Consensus.Proofs.ForkChoice.AttestingSetsHold
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.ForkChoice.DependentRoot
import EthLib.Consensus.Proofs.ForkChoice.StoreAgreement
import EthLib.Consensus.Proofs.HonestBlockAttestationOrder
import EthLib.Consensus.Proofs.Preset
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.AttestationAccepted
import EthLib.Consensus.Proofs.Transition.BlockRoots
import EthLib.Networking.Proofs.Gossip.Validation
import EthLib.Serialization.Proofs.Ssz.Typed.Root

/-!
# Proofs: the collector accepts the votes that gossip accepted at other stores

The gossip store and the proposer's store are built by the handlers from one anchor.

The link between the two chains is one shuffling dependent root for the epoch of the vote.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz Networking.Gossip Networking.Gossip.ValidationResult

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {anchorState : BeaconState preset .pq} {anchorBlock : BeaconBlock preset .pq}
  {store : Store preset .pq}

/-! ## What gossip read of a single attestation -/

/-- What gossip read and checked of a single attestation that it accepts, from PQ. -/
private structure SinglePqChecksPass (config : Config) (checks : SignatureChecks)
    (store : Store preset .pq) (statuses : PayloadStatuses) (attestation : SingleAttestationPq)
    (head state : BeaconState preset .pq) : Prop where
  /-- The head state of the node. -/
  headOk : gossipHeadState config store = .ok head
  /-- It is at most one epoch after the target. -/
  recent : (getCurrentEpoch head).toNat ≤ attestation.data.target.epoch.toNat + 1
  /-- The state that gossip reads. -/
  stateOk : gossipStateAtEpoch config checks head attestation.data.target.epoch = .ok state
  /-- The data index is allowed. -/
  index : isValidDataIndex .pq attestation.data.index = true
  /-- The target is the epoch of the slot. -/
  slotEpoch : attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot
  /-- The committee index is below the count of the target epoch. -/
  below : ∃ count, getCommitteeCountPerSlotChecked state attestation.data.target.epoch =
    .ok count ∧ attestation.committeeIndex < count
  /-- The attester is a member of the committee. -/
  seat : ∃ committee, getBeaconCommittee state attestation.data.slot attestation.committeeIndex =
    .ok committee ∧ attestation.attesterIndex ∈ committee
  /-- The attester's XMSS key signed the data. -/
  signed : ∃ attester signingRoot, getValidator state attestation.attesterIndex = .ok attester ∧
    signingRootAtEpoch config state DOMAIN_BEACON_ATTESTER attestation.data.target.epoch
      attestation.data = .ok signingRoot ∧
    checks.xmssVerify attester.xmssPubkey (pqSigningMessage signingRoot) attestation.signature =
      true
  /-- The store holds the voted block and its state. -/
  voted : attestation.data.beaconBlockRoot ∈ store.blocks ∧
    attestation.data.beaconBlockRoot ∈ store.blockStates
  /-- The checks of the target, the finalized checkpoint and the payload. -/
  vote : voteOutcome store statuses attestation.data = .ok .accept

/-- A single attestation that gossip accepts passed these checks. -/
private theorem SinglePqChecksPass.of_accept {gossip : Store preset .pq} {seen : Seen}
    {statuses : PayloadStatuses} {attestation : SingleAttestationPq}
    {currentTimeMs subnetId : UInt64}
    (accepted : validateSingleAttestationPq config checks seen gossip statuses (Nat.le_refl _)
      attestation currentTimeMs subnetId = .ok .accept) :
    ∃ head state, SinglePqChecksPass config checks gossip statuses attestation head state := by
  unfold validateSingleAttestationPq at accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨indexOk, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨votedOk, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨epochOk, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨head, headOk, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨next, nextOk, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨recentOk, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨state, stateOk, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨count, countOk, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨below, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨committee, committeeOk, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨seat, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨attester, attesterOk, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨signingRoot, rootOk, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨signature, vote⟩ := andThenM_eq_ok_accept.mp accepted
  simp only [dataIndexOutcome, rejectUnless_eq_accept, ignoreUnless_eq_accept, beq_iff_eq,
    Bool.not_eq_true', decide_eq_false_iff_not] at indexOk epochOk recentOk
  simp only [rejectUnless_eq_accept, decide_eq_true_eq] at below seat signature
  have nextNat : next.toNat = attestation.data.target.epoch.toNat + 1 := by
    have := (Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp nextOk)).2
    simpa using this
  have recent : (getCurrentEpoch head).toNat ≤ attestation.data.target.epoch.toNat + 1 := by
    have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp recentOk)
    omega
  exact ⟨head, state, headOk, recent, stateOk, indexOk, epochOk,
    ⟨count, mapError_ok_iff.mp countOk, below⟩,
    ⟨committee, mapError_ok_iff.mp committeeOk, by simpa using seat⟩,
    ⟨attester, signingRoot, mapError_ok_iff.mp attesterOk, rootOk, signature⟩,
    votedBlockOutcome_eq_accept.mp votedOk, vote⟩

/-! ## What a run keeps of what the collector reads -/

/-- What a run keeps of the reads of a vote: committees, signing context and validator keys. -/
structure VoteReadsKept (s t : BeaconState preset .pq) : Prop where
  /-- The committees. -/
  run : RunKept s t
  /-- What a signature check reads. -/
  signing : SigningContextKept s t
  /-- The keys of the validators. -/
  keys : validatorKeyFields s <+: validatorKeyFields t

theorem VoteReadsKept.refl (s : BeaconState preset .pq) : VoteReadsKept s s :=
  ⟨RunKept.refl s, SigningContextKept.refl s, List.prefix_refl _⟩

theorem VoteReadsKept.trans {s m t : BeaconState preset .pq} (one : VoteReadsKept s m)
    (two : VoteReadsKept m t) : VoteReadsKept s t :=
  ⟨one.run.trans two.run, one.signing.trans two.signing, one.keys.trans two.keys⟩

theorem voteReadsKept_processSlots {s t : BeaconState preset .pq} {slot : Slot}
    (ok : processSlots config checks s slot = .ok t) : VoteReadsKept s t :=
  ⟨runKept_processSlots ok, signingContextKept_processSlots ok,
    relation_of_advanceSlots (fun s t => validatorKeyFields s <+: validatorKeyFields t)
      (fun _ => List.prefix_refl _) (fun one two => one.trans two)
      (fun ok => keyFields_advanceSlot ok) (processSlots_ok_iff.mp ok).2⟩

theorem voteReadsKept_processBlock {s t : BeaconState preset .pq}
    {engine : ExecutionEngine preset .pq} {block : BeaconBlock preset .pq}
    (ok : processBlock config checks engine s block = .ok t) : VoteReadsKept s t :=
  ⟨runKept_processBlock ok, signingContextKept_processBlock ok,
    (frame_processBlock ok).keyFieldsPrefix⟩

/-- A chain between two states from PQ keeps the reads of a vote. -/
theorem VoteReadsKept.of_chainSteps {s t : BeaconState preset .pq}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨.pq, s⟩ ⟨.pq, t⟩) :
    VoteReadsKept s t := by
  generalize last : (⟨.pq, t⟩ : ForkedBeaconState preset) = y at steps
  induction steps generalizing t with
  | refl =>
    simp only [ForkedBeaconState.mk.injEq, heq_eq_eq, true_and] at last
    subst last
    exact .refl _
  | tail rest step ih =>
    subst last
    obtain ⟨m, rfl⟩ := fork_eq_of_chainSteps rest step
    rcases ChainStep.slot_or_block step with slot | ⟨_, _, block⟩
    · exact (ih rfl).trans ⟨runKept_advanceSlot slot, signingContextKept_advanceSlot slot,
        keyFields_advanceSlot slot⟩
    · exact (ih rfl).trans (voteReadsKept_processBlock block)

/-! ## The state that gossip reads -/

/-- Gossip processes its head state to the target epoch as the lookahead does. -/
private theorem lookaheadState_of_gossipStateAtEpoch {head state : BeaconState preset .pq}
    {epoch : Epoch} {start : Slot} (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (startOk : computeStartSlotAtEpoch preset epoch = .ok start)
    (computed : gossipStateAtEpoch config checks head epoch = .ok state) :
    lookaheadState config checks head start = .ok state := by
  have value := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
  have early : getCurrentEpoch head < epoch ↔ head.slot < start := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, getCurrentEpoch_toNat, value]
    exact Nat.div_lt_iff_lt_mul positive
  unfold gossipStateAtEpoch at computed
  unfold lookaheadState
  by_cases before : getCurrentEpoch head < epoch
  · rw [ite_eq_left (early.mp before)]
    rw [ite_eq_left before, startOk] at computed
    simp only [Except.mapError, bind, Except.bind] at computed ⊢
    cases slots : processSlots config checks head start with
    | error e => rw [slots] at computed; simp at computed
    | ok after =>
      rw [slots] at computed
      exact computed
  · rw [ite_eq_right fun lt => before (early.mpr lt)]
    rw [ite_eq_right before] at computed
    exact computed

/-! ## The same-slot read of the proposer -/

/-- A vote that the proposer's state reads as same-slot is for a block at that slot. -/
theorem Store.Reachable.votedSlot_eq_of_sameSlot {parentRoot : Root}
    {parent state : BeaconState preset .pq} {slot : Slot} {data : AttestationData}
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor state keeps the transition invariant, with its block at or before its slot.
    (anchor : Invariant anchorState) (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The anchor state does not hash to the zero root.
    (anchorRoot : SszType.hashTreeRoot anchorState ≠
      .ok (Vector.replicate 32 0))
    -- The parent state does not hash to the zero root.
    --
    -- If it did, the header's state root could stay unset until a later empty slot filled it.
    (parentHash : parent.slot ≤ data.slot → SszType.hashTreeRoot parent ≠
      .ok (Vector.replicate 32 0))
    -- The vote is after the anchor state.
    (afterAnchor : anchorState.slot < data.slot)
    -- The proposer's state is the parent state after the slots up to the block.
    (parentHeld : store.blockStates[parentRoot]? = some parent)
    -- The slots take the parent state to the proposer's state.
    (slotsOk : processSlots config checks parent slot = .ok state)
    -- The buffer of block roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot of the state plus the length of that buffer fits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The vote is before the slot of the state.
    (past : data.slot.toNat < state.slot.toNat)
    -- The state reads the vote as same-slot.
    (same : isAttestationSameSlot state data = .ok true) :
    -- The store holds the voted block, at the slot of the vote.
    ∃ voted, store.blocks[data.beaconBlockRoot]? = some voted ∧ voted.slot = data.slot := by
  obtain ⟨below, stateSlot⟩ := processSlots_slot slotsOk
  have afterNat := UInt64.lt_iff_toNat_lt.mp afterAnchor
  have nonzero : data.slot ≠ 0 := fun zero => by simp [zero] at afterNat
  have one : (1 : UInt64) ≤ data.slot := UInt64.le_iff_toNat_le.mpr (by simp; omega)
  have previous := UInt64.toNat_sub_of_le data.slot 1 one
  rw [UInt64.toNat_one] at previous
  -- The two roots that the check reads.
  have reads := same
  simp only [isAttestationSameSlot, nonzero, ↓reduceIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq, Bool.and_eq_true, Bool.not_eq_true'] at reads
  obtain ⟨here, hereRead, prev, prevRead, isHere, notPrev⟩ := reads
  rw [Base.vectorBEq_iff_eq] at isHere
  have notPrev : data.beaconBlockRoot ≠ prev := fun equal => by
    rw [Base.vectorBEq_iff_eq.mpr equal] at notPrev
    cases notPrev
  obtain ⟨-, advances⟩ := processSlots_ok_iff.mp slotsOk
  by_cases older : data.slot < parent.slot
  · -- The parent state records both roots, so its own check reads the same answer.
    have prevOlder : data.slot - 1 < parent.slot := by
      have := UInt64.lt_iff_toNat_lt.mp older
      exact UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hereParent := getBlockRootAtSlot_of_advanceSlots advances hereRead older
    have prevParent := getBlockRootAtSlot_of_advanceSlots advances prevRead prevOlder
    have parentSame : isAttestationSameSlot parent data = .ok true := by
      simp [isAttestationSameSlot, nonzero, hereParent, prevParent, bind, Except.bind, pure,
        Except.pure, isHere]
      exact fun equal => notPrev (isHere.trans equal)
    have roots :=
      (reachable.chainRoots anchor anchorSlot window parentHeld).resolve_right anchorRoot
    have canonical : store.ancestorRoots parentRoot data.slot data.beaconBlockRoot :=
      isHere ▸ roots.window _ _ (UInt64.le_of_lt afterAnchor) hereParent
    obtain ⟨node, walk, rooted⟩ := canonical
    obtain ⟨voted, votedFound, -⟩ := Store.getAncestor_le walk
    rw [rooted] at votedFound
    have inWindow := (getBlockRootAtSlot_ok_iff.mp prevParent).2.2.1
    have read := reachable.isAttestationSameSlot_eq anchor anchorSlot window anchorRoot parentHeld
      votedFound ⟨node, walk, rooted⟩ afterAnchor (UInt64.lt_iff_toNat_lt.mp older)
      (by omega) (by omega)
    rw [parentSame, Except.ok.injEq] at read
    exact ⟨voted, votedFound, beq_iff_eq.mp read.symm⟩
  -- Otherwise every root from the parent's slot on is the same one.
  obtain ⟨parentBlock, parentKnown⟩ := reachable.known_of_blockState parentHeld
  have fromParent : ∀ query root, getBlockRootAtSlot state query = .ok root →
      parent.slot ≤ query → SszType.hashTreeRoot state.latestBlockHeader = .ok root ∨
        (SszType.hashTreeRoot parent = .ok (Vector.replicate 32 0) ∧
          SszType.hashTreeRoot parent.latestBlockHeader = .ok root) := by
    intro query root read later
    rcases getBlockRootAtSlot_advanceSlots _ advances read with ⟨old, -⟩ | ⟨-, rooted⟩
    · exact absurd later (UInt64.not_le.mpr old)
    · exact rooted
  have atParent : parent.slot ≤ data.slot := UInt64.not_lt.mp older
  have nonzeroRoot := parentHash atParent
  have hereHeader := (fromParent _ _ hereRead atParent).resolve_right fun both =>
    nonzeroRoot both.1
  have atSlot : parent.slot = data.slot := by
    by_cases equal : parent.slot = data.slot
    · exact equal
    have strict : parent.slot.toNat < data.slot.toNat :=
      Nat.lt_of_le_of_ne (UInt64.le_iff_toNat_le.mp atParent)
        fun same => equal (UInt64.toNat_inj.mp same)
    have prevLate : parent.slot ≤ data.slot - 1 := UInt64.le_iff_toNat_le.mpr (by omega)
    have prevHeader := (fromParent _ _ prevRead prevLate).resolve_right fun both =>
      nonzeroRoot both.1
    exact absurd (isHere.trans (Except.ok.inj (hereHeader.symm.trans prevHeader))) notPrev
  obtain ⟨kept, keptFound, isAnchor, -⟩ := reachable.blockStatesFromParents parentKnown
  rw [parentHeld, Option.some.injEq] at keptFound
  subst keptFound
  have other : parentBlock ≠ anchorBlock := fun equal => by
    rw [isAnchor equal] at atSlot
    rw [atSlot] at afterNat
    exact Nat.lt_irrefl _ afterNat
  obtain ⟨blockSlot, stateRoot, bodyRoot, bodyRooted, latest⟩ :=
    reachable.blockState_header parentKnown parentHeld other
  -- The header of the parent block, once the slots fill its state root.
  have filled : SszType.hashTreeRoot state.latestBlockHeader = .ok parentRoot := by
    have hashed : parentBlock.stateRoot ≠ Vector.replicate 32 0 := fun zero =>
      nonzeroRoot (zero ▸ stateRoot)
    have own := BeaconBlock.hashTreeRoot_header bodyRooted
    have eq : state.latestBlockHeader =
        { parent.latestBlockHeader with stateRoot := parentBlock.stateRoot } :=
      processSlots_latestBlockHeader_of_zero (by rw [latest]) stateRoot hashed slotsOk
    rw [eq, latest, own]
    exact reachable.root parentKnown
  have isParent : data.beaconBlockRoot = parentRoot :=
    isHere.trans (Except.ok.inj (hereHeader.symm.trans filled))
  exact ⟨parentBlock, isParent ▸ parentKnown, blockSlot.symm.trans atSlot⟩

/-! ## The collector -/

/-- **The proposer's collector accepts a single that gossip accepted at another store.**

It does, or the gossip store and the proposer's store hold different blocks at one root.

The fork is PQ, the fork that starts at `IZAR_FORK_EPOCH`, with its gossip check and collector.

Accepting a vote is not yet including it: the block also has limits. -/
theorem Store.ForwardReachableWith.collectCheck_of_gossip_accept
    {gossip : Store preset .pq} {seen : Seen} {statuses : PayloadStatuses}
    {currentTimeMs subnetId : UInt64} {single : SingleAttestationPq} {head : ForkChoiceNode}
    {parentRoot dependentRoot : Root} {parent state : BeaconState preset .pq} {slot : Slot}
    -- The handlers build both stores from one anchor.
    (built : Store.ForwardReachableWith config checks anchorState anchorBlock gossip)
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The attesting sets of the anchor state name validators of its registry.
    (sets : AttestingSetsInRange anchorState)
    -- Gossip accepts the single at the gossip node, whose head is `head`.
    (headOk : gossip.getHead config = .ok head)
    -- Gossip accepts the single there.
    (accepted : validateSingleAttestationPq config checks seen gossip statuses (Nat.le_refl _)
      single currentTimeMs subnetId = .ok .accept)
    -- The link between the two chains: one dependent root for the epoch `e` of the vote.
    --
    -- That is the root of the last block before epoch `e - MIN_SEED_LOOKAHEAD`, or of slot 0.
    --
    -- Mainnet and minimal set `MIN_SEED_LOOKAHEAD` to 1: the last block up to epoch `e - 2`.
    --
    -- From epoch 2 on mainnet, 32 to 63 slots lie between the dependent slot and the vote.
    --
    -- The chains may differ in any of them, and in every later slot.
    --
    -- A vote whose dependent slot is before the anchor block has no dependent root in a store.
    (gossipDependent : gossip.getShufflingDependentRoot head.root single.data.target.epoch =
      .ok dependentRoot)
    -- The proposer's parent has the same dependent root for that epoch.
    (dependent : store.getShufflingDependentRoot parentRoot single.data.target.epoch =
      .ok dependentRoot)
    -- The proposer's state is its parent state after the slots up to the block.
    (parentHeld : store.blockStates[parentRoot]? = some parent)
    -- The slots take the parent state to the proposer's state.
    (slotsOk : processSlots config checks parent slot = .ok state)
    -- A block drops votes for reasons that gossip does not check, so they are premises.
    --
    -- The target is the previous or the current epoch of the block's state.
    (recent : getPreviousEpoch state ≤ single.data.target.epoch)
    -- The inclusion delay has passed.
    (delay : single.data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤
      state.slot.toNat)
    -- The source is the justified checkpoint that the state records for the target epoch.
    --
    -- `processAttestation` asks it, and gossip does not check the source at all.
    --
    -- An honest vote takes its source from the chain of its voter.
    --
    -- That chain and the proposer's can differ in the blocks after the dependent slot.
    --
    -- Then only one of them may reach two thirds for a checkpoint.
    --
    -- A reorg across the epoch boundary with participation near two thirds is an example.
    (source : single.data.source =
      if single.data.target.epoch = getCurrentEpoch state then state.currentJustifiedCheckpoint
      else state.previousJustifiedCheckpoint)
    -- Only for a nonzero index: whether the vote is same-slot is read from the chain.
    --
    -- The anchor state keeps the transition invariant.
    (anchor : single.data.index ≠ 0 → Invariant anchorState)
    -- The anchor state does not hash to the zero root.
    (anchorRoot : single.data.index ≠ 0 →
      SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0))
    -- When the vote is at or after the parent's slot, the parent state does not hash to zero.
    --
    -- If it did, the header's state root could stay unset until a later empty slot filled it.
    (parentHash : single.data.index ≠ 0 → parent.slot ≤ single.data.slot →
      SszType.hashTreeRoot parent ≠ .ok (Vector.replicate 32 0))
    -- The vote is after the anchor state.
    (afterAnchor : single.data.index ≠ 0 → anchorState.slot < single.data.slot)
    -- Preset facts, all true of mainnet and minimal.
    --
    -- A vote waits at least one slot before a block includes it.
    (waits : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    -- A seed is fixed one epoch ahead.
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    -- The ring of attesting sets holds three epochs.
    (ring : preset.ATTESTING_SET_EPOCHS = 3)
    -- Activity is fixed at least as far ahead as seeds.
    (activity : preset.MIN_SEED_LOOKAHEAD.toNat ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The ring of mixes is longer than three epochs.
    (mixes : 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The buffer of block roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot of the state plus the length of the buffer of block roots fits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64) :
    -- The collector finds the single eligible, at the root of its data.
    (∃ root, SszType.hashTreeRoot single.data = .ok root ∧
      collectCheck config checks state single = .ok (some root)) ∨
    -- Or the two stores hold different blocks at one root.
    ∃ root collision, Store.findBlockCollision gossip store [root] = some collision := by
  by_cases collides : ∃ root collision,
      Store.findBlockCollision gossip store [root] = some collision
  · exact .inr collides
  refine .inl ?_
  obtain ⟨gossipHead, gossipState, pass⟩ := SinglePqChecksPass.of_accept accepted
  have headState : gossip.blockStates[head.root]? = some gossipHead := by
    have read := pass.headOk
    rw [gossipHeadState, headOk] at read
    exact Store.blockState_ok_iff.mp read
  obtain ⟨committee, gossipCommittee, seat⟩ := pass.seat
  have positive := preset.slotsPerEpoch_toNat_pos
  -- The dependent block has one state in both stores.
  obtain ⟨base, baseFound⟩ := built.held_of_dependentRoot gossipDependent
  obtain ⟨base', baseFound'⟩ := reached.held_of_dependentRoot dependent
  obtain ⟨start, startOk⟩ := start_of_dependentRoot gossipDependent
  have bases : base = base' :=
    (built.blockStates_eq_or_collision reached baseFound baseFound').resolve_right
      fun found => collides found
  subst bases
  -- The slot of the vote, the epochs of the two states and the two lookaheads.
  have delayNat : single.data.slot.toNat < state.slot.toNat := by omega
  obtain ⟨below, stateSlot⟩ := processSlots_slot slotsOk
  have fits : single.data.target.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
    rw [pass.slotEpoch, computeEpochAtSlot, UInt64.toNat_div]
    exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) single.data.slot.toNat_lt
  obtain ⟨voteStart, voteStartOk⟩ : ∃ voteStart,
      computeStartSlotAtEpoch preset single.data.target.epoch = .ok voteStart :=
    ⟨UInt64.ofNatLT _ fits, computeStartSlotAtEpoch_ok_iff.mpr ⟨fits, rfl⟩⟩
  have voteStartLe : voteStart ≤ single.data.slot :=
    computeStartSlotAtEpoch_le_of_epoch_le voteStartOk (by rw [pass.slotEpoch])
  have gossipRun := lookaheadState_of_gossipStateAtEpoch positive voteStartOk pass.stateOk
  have gossipLate : voteStart ≤ gossipState.slot := by
    rcases lookaheadState_eq_ok_iff.mp gossipRun with ⟨-, slotsOk'⟩ | ⟨le, rfl⟩
    · exact UInt64.le_of_eq (processSlots_slot slotsOk').2.symm
    · exact le
  have startLe : start ≤ voteStart := by
    have value := (computeStartSlotAtEpoch_ok_iff.mp voteStartOk).2
    have lookValue := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
    rw [toNat_saturatingSub] at lookValue
    rw [UInt64.le_iff_toNat_le, value, lookValue]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have parentRun : lookaheadState config checks parent slot = .ok state :=
    lookaheadState_eq_ok_iff.mpr (.inl ⟨stateSlot ▸ below, slotsOk⟩)
  have stateLate : start ≤ state.slot :=
    UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp startLe)
      (Nat.le_trans (UInt64.le_iff_toNat_le.mp voteStartLe) (Nat.le_of_lt delayNat)))
  -- The epochs of the two states are the vote's epoch or the next.
  have voteEpoch : single.data.target.epoch.toNat ≤ (getCurrentEpoch state).toNat := by
    rw [pass.slotEpoch]
    exact epoch_le_of_slot_le _ _ (Nat.le_of_lt delayNat)
  have stateEpoch : (getCurrentEpoch state).toNat ≤ single.data.target.epoch.toNat + 1 := by
    have le := UInt64.le_iff_toNat_le.mp recent
    rw [getPreviousEpoch_toNat] at le
    omega
  have gossipEpochLow : single.data.target.epoch.toNat ≤ (getCurrentEpoch gossipState).toNat := by
    have := epoch_le_of_slot_le (preset := preset) _ _ (UInt64.le_iff_toNat_le.mp gossipLate)
    have voteStartEpoch : computeEpochAtSlot preset voteStart = single.data.target.epoch :=
      computeEpochAtSlot_computeStartSlotAtEpoch (UInt64.lt_iff_toNat_lt.mpr positive) voteStartOk
    rw [voteStartEpoch] at this
    exact this
  have gossipEpoch : (getCurrentEpoch gossipState).toNat ≤
      single.data.target.epoch.toNat + 1 := by
    have recentHead := pass.recent
    rcases lookaheadState_eq_ok_iff.mp gossipRun with ⟨before, slotsOk'⟩ | ⟨-, rfl⟩
    · have at' := (processSlots_slot slotsOk').2
      have value := (computeStartSlotAtEpoch_ok_iff.mp voteStartOk).2
      rw [getCurrentEpoch_toNat, at', value]
      rw [Nat.mul_div_cancel _ positive]
      omega
    · exact recentHead
  have lookaheadNat : preset.MIN_SEED_LOOKAHEAD.toNat = 1 := by rw [lookahead]; rfl
  have ringNat : preset.ATTESTING_SET_EPOCHS.toNat = 3 := by rw [ring]; rfl
  -- Both chains give the vote's epoch the same committees.
  obtain ⟨committeesKept, countKept⟩ := built.committees_agree_of_dependentRoot anchorSlot
    reached anchorSlot gossipDependent dependent startOk baseFound baseFound' headState
    parentHeld gossipRun parentRun (UInt64.le_iff_toNat_le.mpr (Nat.le_trans
      (UInt64.le_iff_toNat_le.mp startLe) (UInt64.le_iff_toNat_le.mp gossipLate))) stateLate
    activity (by omega) (by omega) (fun _ => by omega) (fun _ => by omega)
  -- The same common state runs to both, and keeps committees, signing context and keys.
  obtain ⟨common, commonOk, toGossip⟩ := built.relation_of_dependentRoot VoteReadsKept
    VoteReadsKept.refl
    VoteReadsKept.trans (fun ok => voteReadsKept_processSlots ok)
    (fun ok => voteReadsKept_processBlock ok)
    anchorSlot gossipDependent startOk baseFound headState gossipRun
    (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp startLe)
      (UInt64.le_iff_toNat_le.mp gossipLate)))
  obtain ⟨common', commonOk', toState⟩ := reached.relation_of_dependentRoot VoteReadsKept
    VoteReadsKept.refl
    VoteReadsKept.trans (fun ok => voteReadsKept_processSlots ok)
    (fun ok => voteReadsKept_processBlock ok)
    anchorSlot dependent startOk baseFound' parentHeld parentRun stateLate
  obtain rfl := Except.ok.inj (commonOk.symm.trans commonOk')
  -- The attester is in the registry of the common state.
  have commonSets : AttestingSetsInRange common := by
    have held := built.reachable.attestingSetsInRange_of_blockState sets baseFound
    rcases lookaheadState_eq_ok_iff.mp commonOk with ⟨-, slotsOk'⟩ | ⟨-, rfl⟩
    · exact held.of_processSlots slotsOk'
    · exact held
  have commonLate : start ≤ common.slot := by
    rcases lookaheadState_eq_ok_iff.mp commonOk with ⟨-, slotsOk'⟩ | ⟨le, rfl⟩
    · exact UInt64.le_of_eq (processSlots_slot slotsOk').2.symm
    · exact le
  have commonEpoch : single.data.target.epoch.toNat ≤ (getCurrentEpoch common).toNat + 1 := by
    have := epoch_le_of_slot_le (preset := preset) _ _ (UInt64.le_iff_toNat_le.mp commonLate)
    have lookValue := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
    rw [toNat_saturatingSub, lookaheadNat] at lookValue
    rw [computeEpochAtSlot, computeEpochAtSlot, UInt64.toNat_div, UInt64.toNat_div, lookValue,
      Nat.mul_div_cancel _ positive] at this
    rw [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div]
    omega
  have apart : RingApart common state single.data.target.epoch :=
    RingApart.of_window lookahead ring commonEpoch stateEpoch
  have committeeAt : getBeaconCommittee state single.data.slot single.committeeIndex =
      .ok committee :=
    (committeesKept single.data.slot single.committeeIndex pass.slotEpoch.symm).trans
      gossipCommittee
  have inCommonRegistry : single.attesterIndex.toNat < common.validators.data.size := by
    have active := mem_getActiveValidatorIndices_of_getBeaconCommittee committeeAt seat
    have setsSame : getAttestingSet state (Nat.le_refl _) single.data.target.epoch =
        getAttestingSet common (Nat.le_refl _) single.data.target.epoch :=
      toState.run.attesting (Nat.le_refl _) _ apart
    have pq : Fork.pq ≤ Fork.pq := Nat.le_refl _
    rw [← pass.slotEpoch] at active
    simp only [getActiveValidatorIndices, pq, ↓reduceDIte] at active
    rw [setsSame] at active
    cases read : getAttestingSet common (Nat.le_refl _) single.data.target.epoch with
    | error e => simp [read] at active
    | ok set =>
      rw [read] at active
      exact commonSets pq _ set read _ active
  obtain ⟨attester, signingRoot, gossipAttester, gossipRoot, verified⟩ := pass.signed
  -- Its record keeps its keys from the common state to both states.
  obtain ⟨old, oldFound⟩ : ∃ old, common.validators.data[single.attesterIndex.toNat]? =
      some old := ⟨_, Array.getElem?_eq_getElem inCommonRegistry⟩
  obtain ⟨there, thereFound, thereKeys⟩ :=
    validators_getElem?_of_validatorKeyFields_prefix toGossip.keys oldFound
  obtain ⟨here, hereFound, hereKeys⟩ :=
    validators_getElem?_of_validatorKeyFields_prefix toState.keys oldFound
  have sameAttester : there = attester := by
    have := getValidator_eq_ok_iff.mp gossipAttester
    rw [thereFound, Option.some.injEq] at this
    exact this
  have sameKey : here.xmssPubkey = attester.xmssPubkey := by
    rw [← sameAttester]
    have := hereKeys.trans thereKeys.symm
    simp only [Validator.keyFields, Prod.mk.injEq] at this
    exact this.2.1
  have found : getValidator state single.attesterIndex = .ok here :=
    getValidator_eq_ok_iff.mpr hereFound
  -- The signing domain is the same in both states.
  have domains : ∀ domainType epoch, getDomain config state domainType (some epoch) =
      getDomain config gossipState domainType (some epoch) := by
    intro domainType epoch
    have forks : state.forkVersions = gossipState.forkVersions :=
      toState.signing.forkVersions.trans toGossip.signing.forkVersions.symm
    have root : state.genesisValidatorsRoot = gossipState.genesisValidatorsRoot :=
      toState.signing.genesisValidatorsRoot.trans toGossip.signing.genesisValidatorsRoot.symm
    simp only [getDomain, forks, root, Option.getD_some]
  obtain ⟨domain, domainOk, signed⟩ : ∃ domain,
      getDomain config state DOMAIN_BEACON_ATTESTER (some single.data.target.epoch) =
        .ok domain ∧ computeSigningRoot single.data domain = .ok signingRoot := by
    have read := gossipRoot
    simp only [signingRootAtEpoch, bind_ok_iff, mapError_ok_iff] at read
    obtain ⟨domain, domainOk, signed⟩ := read
    exact ⟨domain, (domains _ _).trans domainOk, signed⟩
  -- The data passes the block checks.
  have indexSmall : single.data.index < 2 := by
    have gloas : Fork.glamsterdam ≤ .pq := by decide
    exact UInt64.lt_of_le_of_lt ((isValidDataIndex_of_gloas gloas).mp pass.index) (by decide)
  have sameSlotIndex : isAttestationSameSlot state single.data = .ok true →
      single.data.index = 0 := by
    intro same
    by_cases zero : single.data.index = 0
    · exact zero
    obtain ⟨voted, votedFound, atSlot⟩ := reached.reachable.votedSlot_eq_of_sameSlot
      (anchor zero) anchorSlot (anchorRoot zero) (parentHash zero) (afterAnchor zero)
      parentHeld slotsOk window slotRoom delayNat same
    obtain ⟨other, otherFound⟩ : ∃ other, gossip.blocks[single.data.beaconBlockRoot]? =
        some other := ⟨_, Std.TreeMap.getElem?_eq_some_getElem pass.voted.1⟩
    have shared : other = voted := Classical.byContradiction fun different =>
      collides ⟨single.data.beaconBlockRoot, (single.data.beaconBlockRoot, other, voted),
        by simp [Store.findBlockCollision, otherFound, votedFound, different]⟩
    have known : gossip.block single.data.beaconBlockRoot = .ok voted := by
      simp [Store.block, otherFound, shared, pure, Except.pure]
    have outcome := pass.vote
    unfold voteOutcome at outcome
    obtain ⟨ancestry, -, outcome⟩ := bind_ok_iff.mp outcome
    obtain ⟨rfl, payloadOk⟩ := andThenM_eq_ok_accept.mp outcome
    have gloas : Fork.glamsterdam ≤ .pq := by decide
    exact ((attestationPayloadOutcome_eq_accept gloas known).mp payloadOk).1 atSlot
  have includable : singleDataIncludable state single.data = .ok true := by
    refine singleDataIncludable_of_conditions positive window slotRoom ?_ pass.slotEpoch
      (UInt64.lt_iff_toNat_lt.mpr delayNat) delay source ⟨indexSmall, sameSlotIndex⟩
    by_cases current : single.data.target.epoch = getCurrentEpoch state
    · exact .inr current
    left
    apply UInt64.toNat_inj.mp
    have le := UInt64.le_iff_toNat_le.mp recent
    have strict : single.data.target.epoch.toNat < (getCurrentEpoch state).toNat :=
      Nat.lt_of_le_of_ne voteEpoch fun same => current (UInt64.toNat_inj.mp same)
    rw [getPreviousEpoch_toNat] at le ⊢
    omega
  -- So every step of the collector's check succeeds.
  obtain ⟨dataRoot, dataRootOk⟩ : ∃ dataRoot,
      SszType.hashTreeRoot single.data = .ok dataRoot :=
    SszType.hashTreeRoot_total (SszType.AlwaysSized.sized _)
  refine ⟨dataRoot, dataRootOk, ?_⟩
  have checked : getCommitteeCountPerSlotChecked state single.data.target.epoch =
      .ok (getCommitteeCountPerSlot state single.data.target.epoch) := by
    rw [pass.slotEpoch]
    exact getCommitteeCountPerSlotChecked_of_getBeaconCommittee committeeAt
  have inCount : ¬single.committeeIndex ≥
      getCommitteeCountPerSlot state single.data.target.epoch := by
    obtain ⟨count, countOk, below'⟩ := pass.below
    rw [getCommitteeCountPerSlotChecked_ok countOk, ← countKept] at below'
    exact UInt64.not_le.mpr below'
  have contains : (!committee.contains single.attesterIndex) = false := by simpa using seat
  have passes : (!checks.xmssVerify here.xmssPubkey (pqSigningMessage signingRoot)
      single.signature) = false := by
    rw [sameKey, verified]
    rfl
  unfold collectCheck
  simp only [includable, Bool.not_true, checked, inCount, ↓reduceIte, committeeAt,
    Except.mapError, bind, Except.bind, contains, Bool.false_eq_true, domainOk, found, signed,
    passes, dataRootOk, pure, Except.pure]

/-- **The honest block holds the vote of every accepted single of a prefix that fits its limits.**

Or one of those gossip stores and the proposer's store hold different blocks at one root.

Or two singles have different data with one root. -/
theorem Store.ForwardReachableWith.computeBlockAttestations_covers_of_gossip
    {pre suf : List SingleAttestationPq} {gossip : SingleAttestationPq → Store preset .pq}
    {attesterSlashings : List (AttesterSlashing preset .pq)}
    {out : Array (Attestation preset .pq)}
    {parentRoot : Root} {parent state : BeaconState preset .pq} {slot : Slot}
    -- The handlers build the proposer's store from the anchor.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The attesting sets of the anchor state name validators of its registry.
    (sets : AttestingSetsInRange anchorState)
    -- Each set names a validator once.
    (nodup : AttestingSetsNodup anchorState)
    -- The proposer's state is its parent state after the slots up to the block.
    (parentHeld : store.blockStates[parentRoot]? = some parent)
    -- The slots take the parent state to the proposer's state.
    (slotsOk : processSlots config checks parent slot = .ok state)
    -- The proposer chooses the list and its order of priority, and the prefix comes first.
    --
    -- The specification has it leave out singles that would earn their attester no new flag.
    --
    -- This theorem says nothing of those, nor of the singles after the prefix.
    (computed :
      computeBlockAttestations config checks state (pre ++ suf) attesterSlashings = .ok out)
    -- Gossip accepted each single of the prefix at its own store.
    --
    -- That store's head shares the dependent root of the proposer's parent.
    --
    -- And each meets what a block asks of a vote.
    (accepted : ∀ v ∈ pre,
      Store.ForwardReachableWith config checks anchorState anchorBlock (gossip v) ∧
      (∃ (seen : Seen) (statuses : PayloadStatuses) (currentTimeMs subnetId : UInt64),
        validateSingleAttestationPq config checks seen (gossip v) statuses (Nat.le_refl _) v
          currentTimeMs subnetId = .ok .accept) ∧
      (∃ (head : ForkChoiceNode) (dependentRoot : Root), (gossip v).getHead config = .ok head ∧
        (gossip v).getShufflingDependentRoot head.root v.data.target.epoch = .ok dependentRoot ∧
        store.getShufflingDependentRoot parentRoot v.data.target.epoch = .ok dependentRoot) ∧
      getPreviousEpoch state ≤ v.data.target.epoch ∧
      v.data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ state.slot.toNat ∧
      v.data.source = (if v.data.target.epoch = getCurrentEpoch state then
        state.currentJustifiedCheckpoint else state.previousJustifiedCheckpoint))
    -- Anchor facts, for the singles with a nonzero index.
    (anchor : (∃ v ∈ pre, v.data.index ≠ 0) → Invariant anchorState)
    -- The anchor state does not hash to the zero root.
    (anchorRoot : (∃ v ∈ pre, v.data.index ≠ 0) →
      SszType.hashTreeRoot anchorState ≠ .ok (Vector.replicate 32 0))
    -- For such a vote at or after the parent's slot, the parent state does not hash to zero.
    --
    -- If it did, the header's state root could stay unset until a later empty slot filled it.
    (parentHash : (∃ v ∈ pre, v.data.index ≠ 0 ∧ parent.slot ≤ v.data.slot) →
      SszType.hashTreeRoot parent ≠ .ok (Vector.replicate 32 0))
    -- Each vote with a nonzero index is after the anchor state.
    (afterAnchor : ∀ v ∈ pre, v.data.index ≠ 0 → anchorState.slot < v.data.slot)
    -- Preset facts, all true of mainnet and minimal.
    (waits : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    -- The preset facts of `collectCheck_of_gossip_accept`.
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (ring : preset.ATTESTING_SET_EPOCHS = 3)
    -- Activity is fixed at least as far ahead as seeds.
    (activity : preset.MIN_SEED_LOOKAHEAD.toNat ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The ring of mixes is longer than 3.
    (mixes : 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The buffer of block roots covers two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The slot of the state plus the length of the buffer of block roots fits.
    (slotRoom : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- A block holds at most `MAX_ATTESTATION_SIGNATURES_PER_BLOCK` signatures with its slashings.
    --
    -- It holds at most `MAX_ATTESTATIONS_PQ` data and the cap of orbit signatures.
    --
    -- It keeps one signature of each attester for one data.
    --
    -- The premises below are sufficient for the prefix to fit, not necessary.
    --
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The counts of committees fit in 64 bits.
    (room : state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The eligible pairs of the prefix and the slashings fit the signature cap.
    (signatures : (demandPairs config checks state pre).length +
      slashingSignatureCount attesterSlashings ≤ preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat)
    -- Their data fit the cap of attestations.
    (groupLimit : ((demandPairs config checks state pre).map (·.1)).dedup.length ≤
      preset.MAX_ATTESTATIONS_PQ.toNat)
    -- The orbit singles of the prefix, repeats counted, fit the orbit cap.
    (orbitLimit : (pre.filter (isOrbitSingle state)).length ≤
      preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat) :
    -- For every single of the prefix, an attestation of the block has its data.
    (∀ v ∈ pre, ∃ a ∈ out, a.data = v.data ∧
      -- The attestation passes the committee check, and its indexed form is valid.
      checkAttestationCommittees state a = .ok () ∧
      (∃ indexed, getIndexedAttestation state a = .ok indexed ∧
        isValidIndexedAttestation config checks state indexed = .ok true) ∧
      -- The state reads the attester of the single among its signers.
      ∃ signers, getAttestingIndices state a = .ok signers ∧ v.attesterIndex ∈ signers) ∨
    -- Or a gossip store and the proposer's store hold different blocks at one root.
    (∃ v ∈ pre, ∃ root collision,
      Store.findBlockCollision (gossip v) store [root] = some collision) ∨
    -- Or two singles of the list have different data with one root.
    ∃ a ∈ pre ++ suf, ∃ b ∈ pre ++ suf, a.data ≠ b.data ∧ ∃ r : Root,
      SszType.hashTreeRoot a.data = .ok r ∧ SszType.hashTreeRoot b.data = .ok r := by
  by_cases collides : ∃ v ∈ pre, ∃ root collision,
      Store.findBlockCollision (gossip v) store [root] = some collision
  · exact .inr (.inl collides)
  rcases sameDataAtRoot_or_collision config checks state (pre ++ suf) with sameData | data
  swap
  · exact .inr (.inr data)
  refine .inl ?_
  -- Each single of the prefix passes the collector's check.
  have eligible : ∀ v ∈ pre, ∃ root, collectCheck config checks state v = .ok (some root) := by
    intro v member
    obtain ⟨built, ⟨seen, statuses, time, subnet, gossipAccepts⟩,
      ⟨head, dependentRoot, headOk, gossipDependent, dependent⟩, recent, delay, source⟩ :=
      accepted v member
    have index : v.data.index ≠ 0 → ∃ u ∈ pre, u.data.index ≠ 0 := fun nonzero =>
      ⟨v, member, nonzero⟩
    obtain ⟨root, -, checked⟩ := (built.collectCheck_of_gossip_accept reached anchorSlot sets
      headOk gossipAccepts gossipDependent dependent parentHeld slotsOk recent delay source
      (fun nonzero => anchor (index nonzero)) (fun nonzero => anchorRoot (index nonzero))
      (fun nonzero late => parentHash ⟨v, member, nonzero, late⟩) (afterAnchor v member) waits
      lookahead ring activity mixes window slotRoom).resolve_right
        fun found => collides ⟨v, member, found⟩
    exact ⟨root, checked⟩
  have inRange : AttestingSetsInRange state :=
    (reached.reachable.attestingSetsInRange_of_blockState sets parentHeld).of_processSlots slotsOk
  have unrepeated : AttestingSetsNodup state :=
    (reached.reachable.attestingSetsNodup_of_blockState nodup parentHeld).of_processSlots slotsOk
  obtain ⟨groups, collected, covered⟩ := computeBlockAttestations_covers computed within
    unrepeated inRange room signatures groupLimit orbitLimit sameData
  intro v member
  obtain ⟨root, checked⟩ := eligible v member
  exact collected.exists_attestation (covered v member root checked)

end EthLib.Consensus
