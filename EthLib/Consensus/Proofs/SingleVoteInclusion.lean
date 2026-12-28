module

public import EthLib.Consensus.Proofs.HonestBlockAttestations
public import EthLib.Consensus.Proofs.Transition.TargetSlots
public import EthLib.Consensus.Proofs.VoteInclusion
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.ForkChoice.AttestingSetsHold
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.Gossip.CollectorAccepts
import EthLib.Consensus.Proofs.HonestAggregation
import EthLib.Consensus.Proofs.HonestBlockAttestationOrder
import EthLib.Consensus.Proofs.Transition.AttestingSetsSized
import EthLib.Consensus.Proofs.Transition.EpochReads
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.TargetUpgrades
import EthLib.Serialization.Proofs.Ssz.Typed.Root

/-!
# Inclusion of honest votes from Izar, without aggregators

From Izar no aggregator joins votes, so each vote reaches the proposer alone.

The proposer builds its attestations with `compute_block_attestations` (izar/validator.md).

[Gasper, Definition 4.2][gasper] idealizes a proposer that includes all new attestations.

Here the proposer's choice and order of votes are assumptions, and so is room for a vote.

Izar leaves the packing order to the proposer and keeps the block limits.

The fork is PQ, the tag of the complete Izar state.

[gasper]: https://arxiv.org/pdf/2003.03052v3
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## A vote that one state reads as valid passes the collector at a later state -/

/-- From PQ, a valid indexed attestation of one validator holds its signature of the data. -/
private theorem signed_of_valid {state : BeaconState preset .pq}
    {indexed : IndexedAttestation preset .pq} {v : ValidatorIndex} {signature : XMSSSignature}
    -- The indexed attestation is valid.
    (valid : isValidIndexedAttestation config checks state indexed = .ok true)
    -- The validator is the only one, with this signature.
    (alone : indexed.attestingIndices.data.toList = [v])
    -- It carries this one signature.
    (one : (indexed.signature.xmss (Nat.le_refl _)).data = #[signature]) :
    -- The registry holds the validator.
    ∃ validator domain root, getValidator state v = .ok validator ∧
      -- The attester domain at the target epoch is `domain`.
      getDomain config state DOMAIN_BEACON_ATTESTER (some indexed.data.target.epoch) =
        .ok domain ∧
      -- The data has a signing root in that domain.
      computeSigningRoot indexed.data domain = .ok root ∧
      -- The signature verifies under the validator's key.
      checks.xmssVerify validator.xmssPubkey (pqSigningMessage root) signature = true := by
  have pq : Fork.pq ≤ .pq := Nat.le_refl _
  simp only [isValidIndexedAttestation, pq, ↓reduceDIte] at valid
  split at valid
  · simp [pure, Except.pure] at valid
  split at valid
  swap
  · simp [pure, Except.pure] at valid
  simp only [bind_ok_iff, liftAccessor_ok, liftSsz_ok] at valid
  obtain ⟨domain, domainOk, root, rootOk, all⟩ := valid
  -- The one signature is checked under the key of the one validator.
  have zero : 0 < indexed.attestingIndices.data.toList.length := by simp [alone]
  obtain ⟨validator, found, passed⟩ :=
    bind_ok_iff.mp (allM_eq_ok_true_iff.mp all ⟨0, zero⟩ (List.mem_finRange _))
  simp only [Fin.getElem_fin, alone, one, List.getElem_singleton, List.getElem_toArray, pure,
    Except.pure, Except.ok.injEq] at found passed
  exact ⟨validator, domain, root, liftAccessor_ok.mp found, domainOk, rootOk, passed⟩

/-- From PQ, `single` is the network form of the vote `att` of `v`.

It has one committee and one signature, and the committee is one of its slot, as gossip checks. -/
structure IsSingleOf (state : BeaconState preset .pq) (att : Attestation preset .pq)
    (v : ValidatorIndex) (single : SingleAttestationPq) : Prop where
  data : single.data = att.data
  attester : single.attesterIndex = v
  committee : getCommitteeIndices (att.committeeBits (by decide)) = [single.committeeIndex]
  signature : (att.signature.xmss (Nat.le_refl _)).data = #[single.signature]
  below : single.committeeIndex <
    getCommitteeCountPerSlot state (computeEpochAtSlot preset att.data.slot)

/-- **The collector takes a vote that an earlier state of the chain reads as valid.**

The earlier state is in the epoch of the vote.

The block state is in that epoch or the next, and the vote's data passes the block checks. -/
theorem collectCheck_of_isSingleOf {base state : BeaconState preset .pq}
    {att : Attestation preset .pq} {indexed : IndexedAttestation preset .pq}
    {v : ValidatorIndex} {single : SingleAttestationPq}
    -- A chain leads from the earlier state to the block state.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨.pq, base⟩ ⟨.pq, state⟩)
    -- The attesting sets of the state name validators of its registry.
    (sets : AttestingSetsInRange state)
    -- The earlier state reads the vote as valid, with one attester.
    (indexedOk : getIndexedAttestation base att = .ok indexed)
    -- That form is valid there, signature included.
    (valid : isValidIndexedAttestation config checks base indexed = .ok true)
    -- Its one attester is `v`.
    (alone : indexed.attestingIndices.data.toList = [v])
    (isSingle : IsSingleOf base att v single)
    -- The earlier state is in the epoch of the vote, and the block state at most one later.
    (inside : computeEpochAtSlot preset att.data.slot = getCurrentEpoch base)
    -- The block state is at most one epoch later.
    (recent : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch base).toNat + 1)
    -- A block on the state can include the data.
    (includable : singleDataIncludable state att.data = .ok true)
    -- Preset facts, all true of mainnet and minimal.
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (ring : preset.ATTESTING_SET_EPOCHS = 3)
    -- The buffer of mixes leaves room for the seed lookahead.
    (mixes : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat) :
    -- The collector finds the single eligible, at the root of its data.
    ∃ root, collectCheck config checks state single = .ok (some root) := by
  have kept := VoteReadsKept.of_chainSteps steps
  obtain ⟨data, attester, named, signature, below⟩ := isSingle
  have dataEq : indexed.data = att.data ∧ indexed.signature = att.signature := by
    simp only [getIndexedAttestation, indexedAttestationOf, bind_ok_iff] at indexedOk
    obtain ⟨_, -, made⟩ := indexedOk
    split at made
    · cases made; exact ⟨rfl, rfl⟩
    · cases made
  obtain ⟨validator, domain, signingRoot, found, domainOk, rootOk, verified⟩ :=
    signed_of_valid valid alone (by rw [dataEq.2]; exact signature)
  rw [dataEq.1] at domainOk rootOk
  -- The bits of the vote name the voter's seat.
  obtain ⟨signers, read, array⟩ := getAttestingIndices_of_getIndexedAttestation indexedOk
  have member : v ∈ signers := by
    have : signers = [v] := by simpa [array] using alone
    simp [this]
  obtain ⟨index, committee, bits, committeeOk, seat⟩ :=
    exists_mem_getBeaconCommittee_of_getAttestingIndices read member
  have electra : Fork.pectra ≤ .pq := by decide
  simp only [electra, ↓reduceDIte, named, List.mem_singleton] at bits
  subst bits
  -- The epoch steps up to the block write over no set of the vote's epoch.
  have apart : RingApart base state (computeEpochAtSlot preset att.data.slot) :=
    RingApart.of_window lookahead ring (by rw [inside]; omega) (by rw [inside]; omega)
  obtain ⟨committees, count⟩ := kept.run.committees_count
    (epoch := computeEpochAtSlot preset att.data.slot)
    (by rw [inside]; exact Nat.le_add_right _ _)
    (inside ▸ getCurrentEpoch_le_activityFixedEpoch base) (by rw [inside]; omega) fun _ => apart
  have seated := (committees att.data.slot single.committeeIndex rfl).trans committeeOk
  have inRegistry := (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1
  obtain ⟨root, -, checked⟩ := collectCheck_of_pqSignedDuty (config := config)
    (checks := checks) (s := single) sets
    (by rw [data]; exact includable)
    { inRange := by rw [data, count]; exact below
      counted := by
        rw [data]
        exact getCommitteeCountPerSlotChecked_of_getBeaconCommittee seated
      seated := ⟨committee, by rw [data]; exact seated, attester ▸ seat⟩
      signed := by
        refine ⟨domain, signingRoot, ?_, by rw [data]; exact rootOk, ?_⟩
        · rw [data, ← domainOk]
          simp only [getDomain, kept.signing.forkVersions, kept.signing.genesisValidatorsRoot,
            Option.getD_some]
        · rw [attester, getValidatorXmssPubkey_eq_of_keyFields_prefix kept.keys (by decide)
            inRegistry, getValidatorXmssPubkey, getValidator_eq_ok_iff.mp found]
          exact verified
      rooted := SszType.hashTreeRoot_total (SszType.AlwaysSized.sized _) }
  exact ⟨root, checked⟩

/-! ## The source of a vote in the next epoch -/

/-- A run into the next epoch makes the current justified checkpoint the previous one. -/
theorem Run.previousJustified_of_next_epoch {x y : ForkedBeaconState preset}
    (run : Run config checks x y)
    -- In the first two epochs, the two justified checkpoints of the start are equal.
    (early : JustifiedEarly x.state)
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch x.state).toNat + 1) :
    y.state.previousJustifiedCheckpoint = x.state.currentJustifiedCheckpoint := by
  obtain ⟨z, n, pre, ok, rest, -, before, after⟩ :=
    run.cross_split (getCurrentEpoch x.state).toNat (Nat.le_refl _) (by omega)
  have same : getCurrentEpoch z.state = getCurrentEpoch x.state := UInt64.toNat_inj.mp before
  have current := (pre.justification_of_same_epoch same).1
  have still : JustifiedEarly z.state := fun first => by
    rw [pre.previousJustified_of_same_epoch same, current]
    exact early (same ▸ first)
  rw [rest.previousJustified_of_same_epoch (UInt64.toNat_inj.mp (by omega)), ← current]
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  rw [(processUpgrades_justified upgraded).1]
  obtain ⟨_, _, _, -, -, ⟨-, -, moved⟩ | ⟨-, stays, -⟩⟩ := advanceSlot_epochs advancedOk
  · exact moved still
  · -- The step changes the epoch, and the upgrades keep the slot.
    have slot := processUpgrades_slot upgraded
    simp only [getCurrentEpoch] at stays after before
    rw [slot] at after
    dsimp only at after
    rw [stays] at after
    omega

/-! ## What the proposer does -/

/-- A front part of a proposer's list of votes fits the limits of a block, from PQ. -/
structure FitsBlock (config : Config) (checks : SignatureChecks) (state : BeaconState preset .pq)
    (slashings : List (AttesterSlashing preset .pq)) (pre : List SingleAttestationPq) : Prop where
  /-- The cap of signatures counts those of the slashings too. -/
  signatures : (demandPairs config checks state pre).length + slashingSignatureCount slashings ≤
    preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat
  /-- The cap of attestations counts the different data. -/
  data : ((demandPairs config checks state pre).map (·.1)).dedup.length ≤
    preset.MAX_ATTESTATIONS_PQ.toNat
  /-- The cap of orbit signatures counts the votes of orbit members. -/
  orbit : (pre.filter (isOrbitSingle state)).length ≤
    preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat

namespace Models.Network

variable {sources : BlockSources preset .pq} {anchorState : BeaconState preset .pq}
  {anchorBlock : BeaconBlock preset .pq} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {first last : BeaconState preset .pq}

/-- From PQ, an honest proposer builds the attestations of its block with the collector.

It runs the collector on one list of votes, on the state it computes for the block.

Which votes the list holds, and in which order, is up to the proposer.

The run applies the block on that state. -/
structure CollectsVotes
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    (run : Run config checks { fork := .pq, state := first } { fork := .pq, state := last })
    (proposer : ValidatorIndex) (later : Slot) (j : ℕ) (signed : SignedBeaconBlock preset .pq)
    (votes : List SingleAttestationPq) (state : BeaconState preset .pq) : Prop where
  honest : proposer ∈ J
  /-- The proposer sends the block at event `j`, the start of the slot. -/
  proposal : ∃ time, ProposalAt e proposer later time j signed
  /-- The run records the slot of the proposal. -/
  recorded : ProposedSlot e run later proposer
  /-- The proposer's store holds the parent state, which the slots take to `state`. -/
  built : ∃ parent, ((e.world j).state proposer).blockStates[signed.message.parentRoot]? =
    some parent ∧ processSlots config checks parent later = .ok state
  /-- The run applies the block on that state. -/
  onState : ∀ {before after : BeaconState preset .pq} {engine : ExecutionEngine preset .pq}
    {due : upgradeDue config { fork := .pq, state := before } = false}
    {ok : applySignedBlock config checks engine before signed true = .ok after},
    run.Contains (Step.block engine signed due ok) → before = state
  /-- The block holds what the collector gives for the list. -/
  collected : computeBlockAttestations config checks state votes
    signed.message.body.attesterSlashings.data.toList = .ok signed.message.body.attestations.data

/-- From PQ, a later proposer has the vote in a front part of its list that fits its block.

The choice and order of its votes, and that this one fits, are assumptions.

Even a proposer that orders its votes by class can run out of room for this vote.

`votes j` is the one list of the proposal at event `j`, the same for every vote. -/
def PacksSingleVote
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    (run : Run config checks { fork := .pq, state := first } { fork := .pq, state := last })
    (votes : ℕ → List SingleAttestationPq) (committees : BeaconState preset .pq)
    (Δ deadline : ℕ) (v : ValidatorIndex) (att : Attestation preset .pq) : Prop :=
  -- Gossip carries the vote in its network form.
  ∃ single, IsSingleOf committees att v single ∧
    ∃ proposer later j signed state,
      CollectsVotes e run proposer later j signed (votes j) state ∧
      -- The vote has time to reach the proposer.
      deadline + Δ ≤ (e.world j).time ∧
      -- The block is in the epoch of the vote or the next.
      (computeEpochAtSlot preset later).toNat ≤
        (computeEpochAtSlot preset att.data.slot).toNat + 1 ∧
      -- If the vote reached the proposer, it is in a front part of the list that fits.
      (.attestation att ∈ (e.world j).view proposer → ∃ pre suf, votes j = pre ++ suf ∧
        single ∈ pre ∧ FitsBlock config checks state
          signed.message.body.attesterSlashings.data.toList pre)

/-- From PQ, two votes in the list of one proposal have different data with one root.

The collector groups votes by the root of their data, so the two can share a group. -/
def VoteDataCollision
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    (run : Run config checks { fork := .pq, state := first } { fork := .pq, state := last })
    (votes : ℕ → List SingleAttestationPq) : Prop :=
  ∃ proposer later j signed state, CollectsVotes e run proposer later j signed (votes j) state ∧
    ∃ a ∈ votes j, ∃ b ∈ votes j, a.data ≠ b.data ∧
      ∃ r : Root, SszType.hashTreeRoot a.data = .ok r ∧ SszType.hashTreeRoot b.data = .ok r

/-- What the inclusion of votes from PQ asks of the preset and of the chain. -/
structure SingleVoteRoom (anchorState boundary last : BeaconState preset .pq) : Prop where
  /-- The anchor state of the honest stores keeps the transition invariant. -/
  anchor : Invariant anchorState
  /-- A block includes a vote from the next slot on. -/
  delay : preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ 1
  /-- Seeds are fixed one epoch ahead. -/
  lookahead : preset.MIN_SEED_LOOKAHEAD = 1
  /-- The ring of attesting sets holds three epochs. -/
  ring : preset.ATTESTING_SET_EPOCHS = 3
  /-- The buffer of mixes leaves room for the seed lookahead. -/
  mixes : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat
  /-- The buffer of block roots covers two epochs. -/
  roots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat
  /-- The slots of the run leave room for that buffer. -/
  slots : last.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64
  /-- The attesting sets of the boundary state name validators of its registry, each once. -/
  inRange : AttestingSetsInRange boundary
  nodup : AttestingSetsNodup boundary
  /-- The registry is within its limit, and the counts of committees fit in 64 bits. -/
  within : last.RegistryWithinLimit
  committees : last.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
    preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64

variable {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
  genesisTimeMs) J}
  {run : Run config checks { fork := .pq, state := first } { fork := .pq, state := last }}
  {root : Root} {Δ horizon : ℕ} {votes : ℕ → List SingleAttestationPq}

/-! ## Inclusion of one vote -/

/-- A block can include the data of an honest vote on the state its honest proposer computes. -/
private theorem includable_of_vote {v proposer : ValidatorIndex} {slot later : Slot}
    {committee : CommitteeIndex} {deadline n j : ℕ} {att : Attestation preset .pq}
    {indexed : IndexedAttestation preset .pq} {boundary parent state : BeaconState preset .pq}
    {parentRoot : Root}
    -- The network agrees on the boundary of the voting epoch.
    (anchored : AnchoredEpoch e (computeEpochAtSlot preset slot) root boundary)
    (chain : SingleVoteRoom anchorState boundary last)
    (roots : HeldBlockStateRootsNonzero (e := e) horizon)
    -- No two honest stores hold different blocks at one root by then.
    (noCollision : ¬HonestCollision (e := e) horizon)
    -- The vote is honest, at its deadline.
    (honest : v ∈ J) (vote : VoteAt e v slot committee deadline n att indexed)
    (due : IsAttestationDeadline .pq config genesisTimeMs slot deadline)
    -- The proposer computes the state from its parent state, no earlier than the vote.
    (honestProposer : proposer ∈ J) (ordered : (e.world n).time ≤ (e.world j).time)
    -- The proposal is within the horizon.
    (inHorizon : (e.world j).time ≤ horizon)
    -- The proposer's store holds the parent state.
    (parentHeld : ((e.world j).state proposer).blockStates[parentRoot]? = some parent)
    -- The slots take the parent state to `state`.
    (slotsOk : processSlots config checks parent later = .ok state)
    -- If the run goes on into the next epoch, a block there takes the source from the last one.
    --
    -- Epochs 0 and 1 end without justification, so there both checkpoints must already be equal.
    (early : getCurrentEpoch boundary < getCurrentEpoch last → JustifiedEarly boundary)
    -- The boundary state leads to that state, which is after the vote and at most an epoch later.
    (toState : Run config checks { fork := .pq, state := boundary } { fork := .pq, state })
    -- That state is after the vote.
    (past : slot.toNat < state.slot.toNat)
    -- The block state is at most one epoch later.
    (recent : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch boundary).toNat + 1)
    -- The run ends at or after it.
    (room : state.slot.toNat ≤ last.slot.toNat) :
    -- The data passes the block checks.
    singleDataIncludable state att.data = .ok true := by
  obtain ⟨anchor, initial, start⟩ := anchored.start
  obtain ⟨slotEq, target, source, -⟩ := anchored.link_of_vote honest vote rfl due
  have positive := preset.slotsPerEpoch_toNat_pos
  have boundaryEpoch : getCurrentEpoch boundary = computeEpochAtSlot preset slot :=
    computeEpochAtSlot_computeStartSlotAtEpoch (UInt64.lt_iff_toNat_lt.mpr positive)
      anchored.boundary
  have later : (getCurrentEpoch boundary).toNat ≤ (getCurrentEpoch state).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toState.chainSteps)
  have slotRoom := chain.slots
  refine singleDataIncludable_of_conditions positive chain.roots (by omega) ?_ ?_
    (UInt64.lt_iff_toNat_lt.mpr (slotEq ▸ past)) (by rw [slotEq]; have := chain.delay; omega) ?_ ?_
  · -- The target is the previous or the current epoch of the state.
    rw [target]
    dsimp only
    rw [← boundaryEpoch]
    by_cases same : (getCurrentEpoch state).toNat = (getCurrentEpoch boundary).toNat
    · exact .inr (UInt64.toNat_inj.mp same.symm)
    · left
      apply UInt64.toNat_inj.mp
      rw [getPreviousEpoch_toNat]
      omega
  · rw [target, slotEq]
  · -- The run keeps the source, as the current or the previous justified checkpoint.
    rw [target, source]
    dsimp only
    rw [← boundaryEpoch]
    split
    · rename_i same
      exact (toState.justification_of_same_epoch same.symm).1.symm
    · rename_i other
      have differ : (getCurrentEpoch boundary).toNat ≠ (getCurrentEpoch state).toNat :=
        fun same => other (UInt64.toNat_inj.mp same)
      have reaches := epoch_le_of_slot_le (preset := preset) _ _ room
      simp only [getCurrentEpoch] at differ later recent
      exact (toState.previousJustified_of_next_epoch
        (early (UInt64.lt_iff_toNat_lt.mpr (by simp only [getCurrentEpoch]; omega)))
        (by simp only [getCurrentEpoch]; omega)).symm
  · -- The index is that of the voter's head block.
    obtain ⟨head, block, headState, dutyState, -, blockFound, -, -, dataOk⟩ := vote.honestData
    obtain ⟨indexOk, -, dataSlot, dataRoot, -, -⟩ := getAttestationData_eq_ok_iff.mp dataOk
    rw [← dataSlot] at indexOk
    have gloas : Fork.glamsterdam ≤ .pq := by decide
    refine ⟨?_, fun same => ?_⟩
    · simp only [attestationDataIndex, gloas, ↓reduceIte] at indexOk
      split at indexOk
      · rw [← Except.ok.inj indexOk]; decide
      · split at indexOk <;> first | cases indexOk | (rw [← Except.ok.inj indexOk]; decide)
    · -- A vote that reads as same-slot is for a block of its own slot in the proposer's store.
      have reached := e.reachable (fun w hw => (start w hw).symm ▸ Store.Reachable.anchor initial)
        j proposer honestProposer
      have boundaryLe := computeStartSlotAtEpoch_le_of_epoch_le anchored.boundary
        (UInt64.le_refl (computeEpochAtSlot preset slot))
      have afterAnchor : anchorState.slot < att.data.slot := by
        rw [slotEq, ← anchored.anchorSlot]
        exact UInt64.lt_of_lt_of_le anchored.afterAnchor boundaryLe
      obtain ⟨voted, votedFound, atSlot⟩ := reached.votedSlot_eq_of_sameSlot chain.anchor
        (UInt64.le_of_eq anchored.anchorSlot)
        (anchorState_hash_nonzero initial start roots honestProposer inHorizon)
        (fun _ => by
          obtain ⟨parentBlock, known⟩ := reached.known_of_blockState parentHeld
          rw [reached.blockState_root known parentHeld]
          exact fun zero => roots proposer honestProposer j inHorizon _ _ known
            (Except.ok.inj zero))
        afterAnchor parentHeld slotsOk chain.roots (by omega) (slotEq ▸ past) same
      rw [dataRoot] at votedFound
      -- The voter's store holds the same block.
      have agree := (e.blocksAgree_or_collision horizon).resolve_right noCollision v honest
        proposer honestProposer n j (Nat.le_trans ordered inHorizon) inHorizon head.root block
        voted blockFound votedFound
      rw [attestationDataIndex_of_glamsterdam_of_eq gloas (agree ▸ atSlot)] at indexOk
      exact (Except.ok.inj indexOk).symm

/-- Follow one honest vote to a block of the run, from the boundary state of its epoch. -/
private theorem PacksSingleVote.included {v : ValidatorIndex} {slot : Slot}
    {committee : CommitteeIndex} {deadline n : ℕ} {att : Attestation preset .pq}
    {indexed : IndexedAttestation preset .pq} {boundary committees : BeaconState preset .pq}
    -- The network agrees on the boundary of the voting epoch.
    (anchored : AnchoredEpoch e (computeEpochAtSlot preset slot) root boundary)
    (chain : SingleVoteRoom anchorState boundary last)
    -- The horizon reaches the start of the last slot of the run.
    (bound : genesisTimeMs.toNat + last.slot.toNat * config.SLOT_DURATION_MS.toNat ≤ horizon)
    (sync : e.Synchronous Δ) (unforged : UnforgedProposals e)
    (roots : HeldBlockStateRootsNonzero (e := e) horizon)
    -- No two honest stores hold different blocks at one root by then.
    (noCollision : ¬HonestCollision (e := e) horizon)
    -- The vote is honest, at its deadline.
    (honest : v ∈ J) (vote : VoteAt e v slot committee deadline n att indexed)
    (due : IsAttestationDeadline .pq config genesisTimeMs slot deadline)
    -- If the run goes on into the next epoch, a block there takes the source from the last one.
    --
    -- Epochs 0 and 1 end without justification, so there both checkpoints must already be equal.
    (early : getCurrentEpoch boundary < getCurrentEpoch last → JustifiedEarly boundary)
    -- The boundary state leads to the state of each block of the run after the slot of the vote.
    (toBlock : ∀ {state after : BeaconState preset .pq} {engine : ExecutionEngine preset .pq}
      {signed : SignedBeaconBlock preset .pq}
      {due : upgradeDue config { fork := .pq, state } = false}
      {ok : applySignedBlock config checks engine state signed true = .ok after},
      run.Contains (Step.block engine signed due ok) → slot.toNat < state.slot.toNat →
        Nonempty (Run config checks { fork := .pq, state := boundary } { fork := .pq, state }))
    -- The state that counts the committees agrees with the boundary state.
    (count : getCommitteeCountPerSlot committees (computeEpochAtSlot preset slot) =
      getCommitteeCountPerSlot boundary (computeEpochAtSlot preset slot))
    (packed : PacksSingleVote e run votes committees Δ deadline v att) :
    -- A block of the run includes the target vote.
    run.IncludesTargetVote { epoch := computeEpochAtSlot preset slot, root } v ∨
      -- Or two votes of one list have different data with one root.
      VoteDataCollision e run votes := by
  obtain ⟨slotEq, target, -, indexedOk, valid⟩ := anchored.reads_of_vote honest vote rfl due
  obtain ⟨single, isSingle, proposer, later, j, signed, state, collects, arrival,
    recent, inList⟩ := packed
  obtain ⟨honestProposer, ⟨time, proposal⟩, recorded, ⟨parent, parentHeld, slotsOk⟩, onState,
    collected⟩ := collects
  -- The run applies the proposal, on the state that the proposer computed.
  obtain ⟨before, after, engine, dueUpgrade, ok, applied⟩ :=
    proposal.applied_of_header_slot honestProposer unforged recorded
  obtain rfl := onState applied
  have stateSlot := (processSlots_slot slotsOk).2
  -- The delivery puts the proposal strictly after the voting deadline.
  have past : slot.toNat < before.slot.toNat := by
    rw [stateSlot]
    by_contra late
    have earlier := UInt64.le_iff_toNat_le.mpr (Nat.not_lt.mp late)
    obtain ⟨start, offset, startOk, _, deadlineEq⟩ := due
    obtain ⟨laterStart, laterOk, timeEq⟩ := proposal.atStart
    obtain ⟨other, otherOk, _, le⟩ := exists_timeAtSlotMs_of_le earlier startOk
    rw [laterOk, Except.ok.injEq] at otherOk
    subst other
    have := UInt64.le_iff_toNat_le.mp le
    have := proposal.atTime
    have := sync.1
    omega
  obtain ⟨toState⟩ := toBlock applied past
  obtain ⟨-, tail, -⟩ := run.contains_split _ applied
  have toLast := (Run.nil.snoc (Step.block engine signed dueUpgrade ok)).append tail
  have slotLe : before.slot.toNat ≤ last.slot.toNat := slot_le_of_chainSteps toLast.chainSteps
  have sizeLe : before.validators.data.size ≤ last.validators.data.size :=
    registryGrows_of_chainSteps toLast.chainSteps
  have boundaryEpoch : getCurrentEpoch boundary = computeEpochAtSlot preset slot :=
    computeEpochAtSlot_computeStartSlotAtEpoch
      (UInt64.lt_iff_toNat_lt.mpr preset.slotsPerEpoch_toNat_pos) anchored.boundary
  have recent : (getCurrentEpoch before).toNat ≤ (getCurrentEpoch boundary).toNat + 1 := by
    rw [boundaryEpoch, getCurrentEpoch, stateSlot, ← slotEq]
    exact recent
  -- The proposal is at the start of its slot, so within the horizon.
  have inHorizon : (e.world j).time ≤ horizon := by
    obtain ⟨start, startOk, timeEq⟩ := proposal.atStart
    obtain ⟨other, otherOk, value, -⟩ := exists_timeAtSlotMs_of_le (UInt64.le_refl _) startOk
    obtain rfl := Except.ok.inj (startOk.symm.trans otherOk)
    rw [proposal.atTime, timeEq, value, ← stateSlot]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ slotLe) _) bound
  have includable := includable_of_vote anchored chain roots noCollision honest vote due
    honestProposer (by rw [vote.atTime]; omega) inHorizon parentHeld slotsOk early toState past
    recent slotLe
  have sets : AttestingSetsInRange before := toState.attestingSetsInRange chain.inRange
  -- So the collector takes the vote.
  have onBoundary : IsSingleOf boundary att v single :=
    { isSingle with below := by rw [slotEq, ← count, ← slotEq]; exact isSingle.below }
  obtain ⟨dataRoot, checked⟩ := collectCheck_of_isSingleOf toState.chainSteps sets indexedOk valid
    vote.alone onBoundary (by rw [slotEq, boundaryEpoch]) recent includable chain.lookahead
    chain.ring chain.mixes
  obtain ⟨pre, suf, split, member, fits⟩ :=
    inList (vote.mem_view sync honest honestProposer arrival)
  rcases sameDataAtRoot_or_collision config checks before (votes j) with sameData | collision
  swap
  · exact .inr ⟨proposer, later, j, signed, before, ⟨honestProposer, ⟨time, proposal⟩, recorded,
      ⟨parent, parentHeld, slotsOk⟩, onState, collected⟩, collision⟩
  rw [split] at collected sameData
  obtain ⟨groups, grouped, covered⟩ := computeBlockAttestations_covers collected
    (Nat.le_trans sizeLe chain.within) (toState.attestingSetsNodup chain.nodup) sets
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sizeLe)) chain.committees)
    fits.signatures fits.data fits.orbit sameData
  obtain ⟨a, listed, dataEq, -, -, signers, read, inSigners⟩ :=
    grouped.exists_attestation (covered single member dataRoot checked)
  exact .inl ⟨.pq, before, after, engine, signed, dueUpgrade, ok, applied, a, listed,
    by rw [dataEq, isSingle.data, target], signers, read, isSingle.attester ▸ inSigners⟩

/-! ## The votes of a slot, and of an epoch -/

/-- **From PQ, a run includes each honest vote that a later honest proposer packs.**

It does, or two votes of one proposer's list have different data with one root.

That a proposer packs a vote is an assumption, `PacksSingleVote`. -/
theorem AnchoredEpoch.included_of_packed_singles {slot : Slot} {state : BeaconState preset .pq}
    -- The network agrees on the boundary of the voting epoch.
    (anchored : AnchoredEpoch e (computeEpochAtSlot preset slot) root state)
    -- The boundary state leads to the first state of the run.
    (toFirst : Run config checks { fork := .pq, state } { fork := .pq, state := first })
    (run : Run config checks { fork := .pq, state := first } { fork := .pq, state := last })
    -- The preset and the chain leave room.
    (chain : SingleVoteRoom anchorState state last)
    -- If the run goes on into the next epoch, a block there takes the source from the last one.
    --
    -- Epochs 0 and 1 end without justification, so there both checkpoints must already be equal.
    (early : getCurrentEpoch state < getCurrentEpoch last → JustifiedEarly state)
    -- The horizon reaches the start of the last slot of the run.
    (bound : genesisTimeMs.toNat + last.slot.toNat * config.SLOT_DURATION_MS.toNat ≤ horizon)
    -- Messages travel within the delay, and only the proposer can send its block first.
    (sync : e.Synchronous Δ) (unforged : UnforgedProposals e)
    -- Until `horizon` honest stores hold nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) horizon)
    -- No two honest stores hold different blocks at one root by then.
    (noCollision : ¬HonestCollision (e := e) horizon)
    -- The tracked voters are honest.
    {voters : Finset ValidatorIndex} (honest : ∀ v ∈ voters, v ∈ J)
    -- Each votes at the deadline, and a later honest proposer packs its vote.
    (covered : ∀ v ∈ voters, ∃ committee deadline n att indexed,
      VoteAt e v slot committee deadline n att indexed ∧
      IsAttestationDeadline .pq config genesisTimeMs slot deadline ∧
      PacksSingleVote e run votes state Δ deadline v att) :
    -- A block of the run includes each target vote, or two votes of one list collide.
    (∀ v ∈ voters, run.IncludesTargetVote { epoch := computeEpochAtSlot preset slot, root } v) ∨
      VoteDataCollision e run votes := by
  by_cases collision : VoteDataCollision e run votes
  · exact .inr collision
  refine .inl fun v member => ?_
  obtain ⟨committee, deadline, n, att, indexed, vote, due, packed⟩ := covered v member
  refine (packed.included anchored chain bound sync unforged roots noCollision (honest v member)
    vote due early (fun applied _ => ?_) rfl).resolve_right collision
  obtain ⟨pre, -, -⟩ := run.contains_split _ applied
  exact ⟨toFirst.append pre⟩

/-- From PQ, one delay covers the vote of each voter outside the missed set.

An honest proposer of a later block of the run packs each of these votes. -/
structure SingleVoteCoverage
    (e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
      genesisTimeMs) J)
    (run : Run config checks { fork := .pq, state := first } { fork := .pq, state := last })
    (votes : ℕ → List SingleAttestationPq) (root : Root) (voters missed : Finset ValidatorIndex) :
    Prop where
  /-- The network and the chain share the boundary state. -/
  anchored : AnchoredRun e run root
  /-- Only the honest proposer can send its block first. -/
  unforged : UnforgedProposals e
  /-- The same delay applies to all the covered votes. -/
  covered : ∃ Δ, e.Synchronous Δ ∧ ∀ v ∈ voters \ missed, v ∈ J ∧
    ∃ slot committee deadline n att indexed, VoteAt e v slot committee deadline n att indexed ∧
      IsAttestationDeadline .pq config genesisTimeMs slot deadline ∧
      computeEpochAtSlot preset slot = getCurrentEpoch last ∧
      PacksSingleVote e run votes first Δ deadline v att

variable {voters missed : Finset ValidatorIndex}

/-- **From PQ, every voter outside the missed set has its target vote in the run.**

It does, or two votes of one proposer's list have different data with one root. -/
theorem SingleVoteCoverage.included
    -- The epoch covers every voter outside its missed set.
    (coverage : SingleVoteCoverage e run votes root voters missed)
    -- The preset and the chain leave room.
    (chain : SingleVoteRoom anchorState first last) :
    -- The run includes a vote for the anchored target from each of them.
    (∀ v ∈ voters \ missed, run.IncludesTargetVote { epoch := getCurrentEpoch last, root } v) ∨
      VoteDataCollision e run votes := by
  by_cases collision : VoteDataCollision e run votes
  · exact .inr collision
  obtain ⟨Δ, sync, covered⟩ := coverage.covered
  obtain ⟨boundary, anchored, pre, tail, rfl⟩ := coverage.anchored.boundary
  refine .inl fun v member => ?_
  obtain ⟨honest, slot, committee, deadline, n, att, indexed, vote, due, inside, packed⟩ :=
    covered v member
  rw [← inside] at anchored ⊢
  have boundaryEpoch : getCurrentEpoch boundary = getCurrentEpoch first :=
    (computeEpochAtSlot_computeStartSlotAtEpoch
      (UInt64.lt_iff_toNat_lt.mpr preset.slotsPerEpoch_toNat_pos) anchored.boundary).trans
        (inside.trans coverage.anchored.same.symm)
  have kept := runKept_of_chainSteps pre.chainSteps
  -- The first state and the boundary state are in one epoch, so they count the same committees.
  have mixes := chain.mixes
  have count := (kept.committees_count_of_sameEpoch boundaryEpoch
    (epoch := computeEpochAtSlot preset slot)
    (by rw [inside, ← coverage.anchored.same]; exact Nat.le_add_right _ _)
    (by rw [inside, ← coverage.anchored.same]; exact getCurrentEpoch_le_activityFixedEpoch first)
    (by rw [inside, ← coverage.anchored.same, boundaryEpoch]; omega)).2
  -- The anchored epoch bounds the held roots until after its end, so until the end of the run.
  obtain ⟨observed, afterEnd, roots, noCollision, -⟩ := anchored.boundaryObserved
  have lastEpoch : getCurrentEpoch last = getCurrentEpoch boundary :=
    (boundaryEpoch.trans coverage.anchored.same).symm
  have bound : genesisTimeMs.toNat + last.slot.toNat * config.SLOT_DURATION_MS.toNat ≤
      observed := by
    refine Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _) afterEnd
    have positive := preset.slotsPerEpoch_toNat_pos
    have epochs := congrArg UInt64.toNat lastEpoch
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat] at epochs
    have whole := Nat.div_add_mod last.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have start := Nat.div_mul_le_self boundary.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    have inside := Nat.mod_lt last.slot.toNat positive
    rw [epochs, Nat.mul_comm] at whole
    omega
  refine (packed.included anchored
    { chain with
      inRange := pre.attestingSetsInRange chain.inRange
      nodup := pre.attestingSetsNodup chain.nodup }
    bound sync coverage.unforged roots noCollision honest vote due
    -- The run ends in the epoch of the boundary state.
    (fun later => absurd (lastEpoch ▸ later) (UInt64.lt_irrefl _))
    (fun {state _ engine signed dueUpgrade ok} applied past => ?_)
    count.symm).resolve_right collision
  rcases (Run.contains_append pre tail _).mp applied with before | later
  · -- The blocks up to the boundary are not after the slot of the vote.
    obtain ⟨-, rest, -⟩ := pre.contains_split _ before
    have toBoundary := (Run.nil.snoc (Step.block engine signed dueUpgrade ok)).append rest
    have := slot_le_of_chainSteps toBoundary.chainSteps
    have := UInt64.le_iff_toNat_le.mp (computeStartSlotAtEpoch_le_of_epoch_le anchored.boundary
      (UInt64.le_refl (computeEpochAtSlot preset slot)))
    dsimp only at *
    omega
  · obtain ⟨between, -, -⟩ := tail.contains_split _ later
    exact ⟨between⟩

/-- **From PQ, honest votes link consecutive anchored epochs.**

`Run.currentJustified_of_included` takes a premise `included`, and this theorem does not.

The covered voters must still be unslashed core members with two thirds of the core's stake. -/
theorem SingleVoteCoverage.next_source
    -- The first epoch covers every voter outside its missed set.
    (coverage : SingleVoteCoverage e run votes root voters missed)
    -- The preset and the chain leave room.
    (chain : SingleVoteRoom anchorState first last)
    -- No two votes of one list have different data with one root.
    (distinct : ¬VoteDataCollision e run votes)
    -- The epoch ends at its last slot.
    (lastSlot : (last.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- It is past the first two epochs.
    (late : GENESIS_EPOCH + 1 < getCurrentEpoch last)
    -- Its last state reads the root.
    (rootOk : getBlockRoot last (getCurrentEpoch last) = .ok root)
    -- The covered voters are unslashed.
    (unslashed : ∀ v ∈ voters \ missed,
      (last.validators.data[v.toNat]?).map (·.slashed) = some false)
    -- They are in the core of the epoch.
    (core : ∀ v ∈ voters \ missed, v ∈ justificationVoters last (getCurrentEpoch last))
    -- They hold two thirds of the stake of the core.
    (quorum : 2 * stake (fun index => balanceAt last index.toNat)
        (justificationVoters last (getCurrentEpoch last)).toFinset ≤
      3 * stake (fun index => balanceAt last index.toNat) (voters \ missed))
    -- The slot step that ends the epoch starts the next run.
    {nextFirst nextLast : BeaconState preset .pq}
    (advanced : advanceSlotAcross config checks { fork := .pq, state := last } =
      .ok { fork := .pq, state := nextFirst })
    {nextRun : Run config checks { fork := .pq, state := nextFirst }
      { fork := .pq, state := nextLast }}
    {sources' : BlockSources preset .pq} {anchorState' : BeaconState preset .pq}
    {anchorBlock' : BeaconBlock preset .pq} {assignment' : Assignment preset}
    {J' : Set ValidatorIndex} {e' : Execution (honestForkChoice config checks sources'
      anchorState' anchorBlock' assignment' genesisTimeMs) J'} {nextRoot : Root}
    -- The next boundary state lies on that continuation.
    (anchored : AnchoredRun e' nextRun nextRoot)
    -- An honest validator votes in the next epoch.
    {v : ValidatorIndex} (honest : v ∈ J') {slot : Slot} {committee : CommitteeIndex}
    {deadline n : ℕ} {att : Attestation preset .pq} {indexed : IndexedAttestation preset .pq}
    (vote : VoteAt e' v slot committee deadline n att indexed)
    -- Its slot is in that epoch.
    (inside : computeEpochAtSlot preset slot = getCurrentEpoch nextLast)
    (due : IsAttestationDeadline .pq config genesisTimeMs slot deadline) :
    -- Its source is the checkpoint of the first epoch, and its target the next boundary.
    att.data.source = { epoch := getCurrentEpoch last, root } ∧
      att.data.target = { epoch := getCurrentEpoch nextLast, root := nextRoot } := by
  have justified := run.currentJustified_of_included chain.mixes
    (show Fork.altair ≤ .pq by decide) coverage.anchored.same lastSlot late rootOk
    ((coverage.included chain).resolve_right distinct) unslashed (fun _ => core) quorum advanced
  obtain ⟨-, target, source, -⟩ := anchored.link_of_vote chain.mixes honest vote inside due
  exact ⟨source.trans justified, target⟩

/-- **From PQ, honest votes of two epochs in a row finalize the first one.**

`Run.finalized_of_included` takes the premises `included` and `nextIncluded`, and this one does not.

That proposers pack the votes is an assumption, `PacksSingleVote`.

The covered voters must still be unslashed core members with two thirds of the core's stake. -/
theorem SingleVoteCoverage.finalized
    -- The first epoch covers every voter outside its missed set.
    (coverage : SingleVoteCoverage e run votes root voters missed)
    -- The preset and the chain leave room.
    (chain : SingleVoteRoom anchorState first last)
    -- No two votes of one list have different data with one root.
    (distinct : ¬VoteDataCollision e run votes)
    -- The epoch ends at its last slot.
    (lastSlot : (last.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- It is past the first two epochs.
    (late : GENESIS_EPOCH + 1 < getCurrentEpoch last)
    -- Its last state reads the root.
    (rootOk : getBlockRoot last (getCurrentEpoch last) = .ok root)
    -- The covered voters are unslashed.
    (unslashed : ∀ v ∈ voters \ missed,
      (last.validators.data[v.toNat]?).map (·.slashed) = some false)
    -- They are in the core of the epoch.
    (core : ∀ v ∈ voters \ missed, v ∈ justificationVoters last (getCurrentEpoch last))
    -- They hold two thirds of the stake of the core.
    (quorum : 2 * stake (fun index => balanceAt last index.toNat)
        (justificationVoters last (getCurrentEpoch last)).toFinset ≤
      3 * stake (fun index => balanceAt last index.toNat) (voters \ missed))
    -- The slot step that ends the epoch starts the next run.
    {nextFirst nextLast : BeaconState preset .pq}
    (advanced : advanceSlotAcross config checks { fork := .pq, state := last } =
      .ok { fork := .pq, state := nextFirst })
    {nextRun : Run config checks { fork := .pq, state := nextFirst }
      { fork := .pq, state := nextLast }}
    {sources' : BlockSources preset .pq} {anchorState' : BeaconState preset .pq}
    {anchorBlock' : BeaconBlock preset .pq} {assignment' : Assignment preset}
    {J' : Set ValidatorIndex} {e' : Execution (honestForkChoice config checks sources'
      anchorState' anchorBlock' assignment' genesisTimeMs) J'}
    {votes' : ℕ → List SingleAttestationPq} {nextRoot : Root}
    {nextVoters nextMissed : Finset ValidatorIndex}
    -- The next epoch covers its own voters in the same way.
    (nextCoverage : SingleVoteCoverage e' nextRun votes' nextRoot nextVoters nextMissed)
    (nextChain : SingleVoteRoom anchorState' nextFirst nextLast)
    -- No two votes of one list there have different data with one root.
    (nextDistinct : ¬VoteDataCollision e' nextRun votes')
    -- It ends at its last slot.
    (nextLastSlot : (nextLast.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- Its last state reads its root.
    (nextRootOk : getBlockRoot nextLast (getCurrentEpoch nextLast) = .ok nextRoot)
    -- Its covered voters are unslashed.
    (nextUnslashed : ∀ v ∈ nextVoters \ nextMissed,
      (nextLast.validators.data[v.toNat]?).map (·.slashed) = some false)
    -- They are in the core of that epoch.
    (nextCore : ∀ v ∈ nextVoters \ nextMissed,
      v ∈ justificationVoters nextLast (getCurrentEpoch nextLast))
    -- They hold two thirds of the stake of that core.
    (nextQuorum : 2 * stake (fun index => balanceAt nextLast index.toNat)
        (justificationVoters nextLast (getCurrentEpoch nextLast)).toFinset ≤
      3 * stake (fun index => balanceAt nextLast index.toNat) (nextVoters \ nextMissed))
    -- The slot step at its last slot ends the next epoch.
    {after : ForkedBeaconState preset}
    (nextAdvanced : advanceSlotAcross config checks { fork := .pq, state := nextLast } =
      .ok after) :
    -- The first epoch at `root` is finalized after it.
    after.state.finalizedCheckpoint = { epoch := getCurrentEpoch last, root } :=
  run.finalized_of_included chain.mixes (show Fork.altair ≤ .pq by decide) coverage.anchored.same
    lastSlot late rootOk ((coverage.included chain).resolve_right distinct) unslashed
    (fun _ => core) quorum advanced nextRun nextCoverage.anchored.same nextLastSlot nextRootOk
    ((nextCoverage.included nextChain).resolve_right nextDistinct) nextUnslashed (fun _ => nextCore)
    nextQuorum nextAdvanced

end Models.Network

end EthLib.Consensus
