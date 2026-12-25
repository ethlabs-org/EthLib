module

public import EthLib.Consensus.Proofs.Containers.Attestation
public import EthLib.Consensus.Proofs.Containers.Builder
public import EthLib.Consensus.Proofs.Containers.Misc
public import EthLib.Consensus.Proofs.Containers.ProposerPreferences
public import EthLib.Consensus.Proofs.ForkSchedule
public import EthLib.Consensus.Proofs.Gossip.Attestation
public import EthLib.Consensus.Proofs.Gossip.Bid
public import EthLib.Consensus.Proofs.Gossip.Decode
public import EthLib.Consensus.Proofs.Gossip.Message
public import EthLib.Consensus.Proofs.Gossip.Operations
public import EthLib.Consensus.Proofs.Gossip.Payload
public import EthLib.Consensus.Proofs.Gossip.ProposerPreferences
public import EthLib.Consensus.Proofs.Time
public import EthLib.Consensus.ReqResp.Validity

/-!
# `Consensus.Proofs.Gossip.IzarSwitch`

The gossip rules just before, during and after the switch from Heze to Izar.

Let `F` be `IZAR_FORK_EPOCH` and `S` its first slot.

In Lean the fork of Heze is `.hegota`, and that of Izar is `.pq`.

- The topics that each fork lists, and the ones that Izar removes.
- The topics that a node follows around `F`.
- The times at which a message of each side passes the checks of the clock.
- What an Izar topic says of a message from before `F`.
- What two nodes on different sides of `F` make of each other's status.
- What a message seen on a Heze topic does to a later message on an Izar topic.

Each theorem holds for a store of one fork.

Before Izar, EthLib reads the committee of a vote in the state of the voted block.

The networking text of Heze reads it in the head state, so the two can give other verdicts.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.Gossip.IzarSwitch

open EthLib.Base EthLib.Base.Uint64
open EthLib.Consensus
open EthLib.Networking.Gossip
open EthLib.Networking.Gossip.ValidationResult
open EthLib.Serialization.Ssz
open EthLib.Consensus.Proofs.Gossip.Topics

variable {preset : Preset} {fork : Fork} {config : Config}

/-! ## The topics of each fork -/

/-- The topics that Izar lists: one attestation subnet, the column subnets and seven others. -/
theorem mem_gossipTopics_izar_iff {topic : GossipTopic} :
    topic ∈ config.gossipTopics .pq ↔
      topic ∈ [.beaconBlock, .beaconAttestation 0, .proposerSlashing, .attesterSlashing,
          .executionPayloadBid, .executionPayload, .payloadAttestationMessage,
          .proposerPreferences] ∨
        topic ∈ subnetTopics config.DATA_COLUMN_SIDECAR_SUBNET_COUNT .dataColumnSidecar := by
  cases topic <;> simp [Config.gossipTopics, GossipTopic.gloasTopics, subnetTopics]

/-- The topics that Heze lists. -/
theorem mem_gossipTopics_heze_iff {topic : GossipTopic} :
    -- Heze lists a topic exactly when one of the following holds.
    topic ∈ config.gossipTopics .hegota ↔
      -- It is one of the topics in this list.
      topic ∈ [.beaconBlock, .proposerSlashing, .attesterSlashing, .executionPayloadBid,
          .executionPayload, .payloadAttestationMessage, .proposerPreferences,
          .beaconAggregateAndProof, .voluntaryExit, .blsToExecutionChange,
          .syncCommitteeContributionAndProof, .lightClientFinalityUpdate,
          .lightClientOptimisticUpdate] ∨
        -- It is an attestation subnet topic.
        topic ∈ subnetTopics config.ATTESTATION_SUBNET_COUNT .beaconAttestation ∨
        -- It is a sync committee subnet topic.
        topic ∈ subnetTopics SYNC_COMMITTEE_SUBNET_COUNT .syncCommittee ∨
        -- It is a data column subnet topic.
        topic ∈ subnetTopics config.DATA_COLUMN_SIDECAR_SUBNET_COUNT .dataColumnSidecar := by
  have blobs : config.blobSidecarSubnetCount .hegota = 0 := by
    simp (config := { decide := true }) [Config.blobSidecarSubnetCount]
  cases topic <;>
    simp (config := { decide := true }) [Config.gossipTopics, GossipTopic.gloasTopics, blobs,
      subnetTopics]

/-- Every topic of Izar is a topic of Heze too, so Izar adds no name. -/
theorem gossipTopics_izar_subset_heze (subnets : 0 < config.ATTESTATION_SUBNET_COUNT)
    {topic : GossipTopic} (listed : topic ∈ config.gossipTopics .pq) :
    topic ∈ config.gossipTopics .hegota := by
  have positive := UInt64.lt_iff_toNat_lt.mp subnets
  rw [mem_gossipTopics_izar_iff] at listed
  rw [mem_gossipTopics_heze_iff]
  cases topic <;> simp_all [subnetTopics]
  exact ⟨0, positive, rfl⟩

/-- **The topics that end with Heze.**

They are the aggregates, the exits, the credential changes and the sync committee topics.

They are also the light client topics and every attestation subnet but subnet 0. -/
theorem removed_at_izar_iff {topic : GossipTopic} :
    -- Heze lists a topic and Izar does not exactly when one of the following holds.
    topic ∈ config.gossipTopics .hegota ∧ topic ∉ config.gossipTopics .pq ↔
      -- It is one of the topics in this list.
      topic ∈ [.beaconAggregateAndProof, .voluntaryExit, .blsToExecutionChange,
          .syncCommitteeContributionAndProof, .lightClientFinalityUpdate,
          .lightClientOptimisticUpdate] ∨
        -- It is a sync committee subnet topic.
        topic ∈ subnetTopics SYNC_COMMITTEE_SUBNET_COUNT .syncCommittee ∨
        -- It is an attestation subnet topic other than subnet 0.
        (topic ∈ subnetTopics config.ATTESTATION_SUBNET_COUNT .beaconAttestation ∧
          topic ≠ .beaconAttestation 0) := by
  rw [mem_gossipTopics_izar_iff, mem_gossipTopics_heze_iff]
  cases topic <;> simp [subnetTopics]

section Digest

variable {genesisValidatorsRoot : Root} {epoch : Epoch} {digest : ForkDigest}
  {data payload : ByteArray} {found : Fork} {topic decoded : GossipTopic}

/-- **A message on a topic with an Izar digest decodes at Izar.**

The digest is that of an epoch from `F` on.

The digests of the configuration must tell its forks apart, which is a finite check. -/
theorem decode_izarDigest (identify : digestsIdentify config genesisValidatorsRoot = true)
    (computed : computeForkDigest config genesisValidatorsRoot epoch = .ok digest)
    (izar : config.IZAR_FORK_EPOCH ≤ epoch)
    (h : decodeGossipAtTopic preset config genesisValidatorsRoot (topicString digest topic.name)
      data = .ok (found, decoded, payload)) :
    found = .pq ∧ decoded = topic := by
  obtain ⟨at_, same⟩ := Decode.decodeGossipAtTopic_fork_of_digest identify computed h
  exact ⟨at_.trans ((Config.forkAtEpoch_eq_pq_iff epoch).mpr izar), same⟩

/-- **A message on a topic with a Heze digest decodes at Heze**, also after `F`. -/
theorem decode_hezeDigest (identify : digestsIdentify config genesisValidatorsRoot = true)
    (computed : computeForkDigest config genesisValidatorsRoot epoch = .ok digest)
    (heze : config.HEZE_FORK_EPOCH ≤ epoch) (before : epoch < config.IZAR_FORK_EPOCH)
    (h : decodeGossipAtTopic preset config genesisValidatorsRoot (topicString digest topic.name)
      data = .ok (found, decoded, payload)) :
    found = .hegota ∧ decoded = topic := by
  obtain ⟨at_, same⟩ := Decode.decodeGossipAtTopic_fork_of_digest identify computed h
  exact ⟨at_.trans ((Config.consensusForkAtEpoch_eq_hegota_iff epoch).mpr ⟨heze, before⟩), same⟩

/-- **Under an Izar digest, the name of a removed topic is refused as unknown.**

Clients must reject a message with an unknown topic. -/
theorem decode_removedTopic (identify : digestsIdentify config genesisValidatorsRoot = true)
    (computed : computeForkDigest config genesisValidatorsRoot epoch = .ok digest)
    (izar : config.IZAR_FORK_EPOCH ≤ epoch) (scheduled : epoch ≠ FAR_FUTURE_EPOCH)
    (removed : topic ∉ config.gossipTopics .pq) :
    decodeGossipAtTopic preset config genesisValidatorsRoot (topicString digest topic.name) data =
      .error (.bounds (.topicNotAtFork topic.name .pq)) := by
  have at_ := (Config.forkAtEpoch_eq_pq_iff epoch).mpr izar
  obtain ⟨start, first⟩ := Option.isSome_iff_exists.mp (firstEpochOfDigest_isSome computed)
  have recovers := firstEpochOfDigest_recovers identify computed
  rw [first, Option.map_some, Option.some.injEq, at_] at recovers
  have named : forkOfScheduledDigest config genesisValidatorsRoot digest (allowPq := true) =
      .ok .pq := by
    simp [forkOfScheduledDigest, first, firstEpochOfDigest_ne_farFuture computed scheduled first,
      recovers, pure, Except.pure]
  refine Decode.decodeGossipAtTopic_topicNotAtFork (parseTopic_topicString_name digest topic) named
    fun other same => ?_
  rw [ofName?_name, Option.some.injEq] at same
  exact same ▸ removed

/-- **No topic string belongs to both sides of the switch.** -/
theorem topicString_ne_across {old new : Epoch} {oldDigest newDigest : ForkDigest}
    {oldTopic newTopic : GossipTopic}
    (identify : digestsIdentify config genesisValidatorsRoot = true)
    (oldOf : computeForkDigest config genesisValidatorsRoot old = .ok oldDigest)
    (newOf : computeForkDigest config genesisValidatorsRoot new = .ok newDigest)
    (before : old < config.IZAR_FORK_EPOCH) (izar : config.IZAR_FORK_EPOCH ≤ new) :
    topicString oldDigest oldTopic.name ≠ topicString newDigest newTopic.name := by
  intro same
  have parsed := parseTopic_topicString_name oldDigest oldTopic
  rw [same, parseTopic_topicString_name, Except.ok.injEq, Prod.mk.injEq] at parsed
  have left := firstEpochOfDigest_recovers identify oldOf
  rw [← parsed.1, firstEpochOfDigest_recovers identify newOf, Option.some.injEq] at left
  have := (Config.forkAtEpoch_eq_pq_iff old).mp
    (left.symm.trans ((Config.forkAtEpoch_eq_pq_iff new).mpr izar))
  exact absurd before (UInt64.not_lt.mpr this)

end Digest

/-! ## The messages of each fork -/

/-- **The sizes of the messages that change at Izar**, in bytes.

Each is a vote, a payload vote, the preferences of a proposer or a proposer slashing. -/
theorem messageDesc_fixedSize_switch :
    -- The fixed size of the message of a topic at a fork.
    let size (fork : Fork) (topic : GossipTopic) := (topic.messageDesc preset fork).fixedSize
    -- A vote is 240 bytes at Heze and 2408 at Izar.
    size .hegota (.beaconAttestation 0) = some 240 ∧ size .pq (.beaconAttestation 0) = some 2408 ∧
      -- A payload vote is 146 bytes at Heze and 2314 at Izar.
      size .hegota .payloadAttestationMessage = some 146 ∧
      size .pq .payloadAttestationMessage = some 2314 ∧
      -- The preferences of a proposer are 172 bytes at Heze and 2340 at Izar.
      size .hegota .proposerPreferences = some 172 ∧
      size .pq .proposerPreferences = some 2340 ∧
      -- A proposer slashing is 416 bytes at Heze and 4752 at Izar.
      size .hegota .proposerSlashing = some 416 ∧ size .pq .proposerSlashing = some 4752 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- Bytes that decode at a type of one fixed size decode at no type of another fixed size. -/
theorem deserialize_ne_ok_of_fixedSize {α β : Type} [SszType α] [LawfulSszProjection α] [SszType β]
    [LawfulSszProjection β] {left right : Nat} (leftSize : (SszType.desc α).fixedSize = some left)
    (rightSize : (SszType.desc β).fixedSize = some right) (differ : left ≠ right)
    {data : ByteArray} {a : α} (read : SszType.deserialize α data = .ok a) (b : β) :
    SszType.deserialize β data ≠ .ok b := by
  intro other
  have leftWrote := SszType.serialize_ok_iff.mp (SszType.serialize_deserialize read)
  have rightWrote := SszType.serialize_ok_iff.mp (SszType.serialize_deserialize other)
  exact differ
    ((serialize_size_of_wellFormed LawfulSszProjection.wellFormed (LawfulSszProjection.fits a)
      leftSize leftWrote).symm.trans
      (serialize_size_of_wellFormed LawfulSszProjection.wellFormed (LawfulSszProjection.fits b)
        rightSize rightWrote))

/-- **A Heze message of a kept topic does not decode as an Izar message.**

So a Heze vote, payload vote, preference or proposer slashing on an Izar topic is rejected.

These four topics are the ones whose messages have one fixed size on each side. -/
theorem heze_message_not_izar {data : ByteArray} :
    -- Bytes that decode as a Heze vote do not decode as an Izar vote.
    (∀ a, SszType.deserialize SingleAttestation data = .ok a →
        ∀ b, SszType.deserialize SingleAttestationPq data ≠ .ok b) ∧
      -- The same holds for a payload vote.
      (∀ a, SszType.deserialize (PayloadAttestationMessage .hegota) data = .ok a →
        ∀ b, SszType.deserialize (PayloadAttestationMessage .pq) data ≠ .ok b) ∧
      -- The same holds for the signed preferences of a proposer.
      (∀ a, SszType.deserialize (SignedProposerPreferences .hegota) data = .ok a →
        ∀ b, SszType.deserialize (SignedProposerPreferences .pq) data ≠ .ok b) ∧
      -- The same holds for a proposer slashing.
      (∀ a, SszType.deserialize (ProposerSlashing .hegota) data = .ok a →
        ∀ b, SszType.deserialize (ProposerSlashing .pq) data ≠ .ok b) :=
  ⟨fun _ read => deserialize_ne_ok_of_fixedSize (left := 240) (right := 2408) rfl rfl (by decide)
      read,
    fun _ read => deserialize_ne_ok_of_fixedSize (left := 146) (right := 2314) rfl rfl (by decide)
      read,
    fun _ read => deserialize_ne_ok_of_fixedSize (left := 172) (right := 2340) rfl rfl (by decide)
      read,
    fun _ read => deserialize_ne_ok_of_fixedSize (left := 416) (right := 4752) rfl rfl (by decide)
      read⟩

/-! ## The topics that a node follows -/

/-- Whether a node follows the topics of Heze in an epoch: from Heze until two epochs after `F`. -/
def FollowsHezeTopics (config : Config) (epoch : Epoch) : Prop :=
  config.HEZE_FORK_EPOCH ≤ epoch ∧ epoch.toNat < config.IZAR_FORK_EPOCH.toNat + 2

/-- Whether a node that joins a given count of epochs ahead of `F` follows the topics of Izar.

The specification says "in advance of the fork" and gives no count for most topics. -/
def FollowsIzarTopics (config : Config) (ahead : Nat) (epoch : Epoch) : Prop :=
  config.IZAR_FORK_EPOCH.toNat ≤ epoch.toNat + ahead

/-- **From Heze on, a node always follows the topics of the fork of its epoch.** -/
theorem follows_current {ahead : Nat} {epoch : Epoch} (heze : config.HEZE_FORK_EPOCH ≤ epoch) :
    (config.consensusForkAtEpoch epoch = .hegota ∧ FollowsHezeTopics config epoch) ∨
      (config.consensusForkAtEpoch epoch = .pq ∧ FollowsIzarTopics config ahead epoch) := by
  rw [Config.consensusForkAtEpoch_eq_hegota_iff, Config.forkAtEpoch_eq_pq_iff]
  unfold FollowsHezeTopics FollowsIzarTopics
  rw [UInt64.le_iff_toNat_le] at heze
  simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  omega

/-- **The old and the new topics overlap from the joining epoch until `F + 2`.** -/
theorem follows_both_iff {ahead : Nat} {epoch : Epoch} (heze : config.HEZE_FORK_EPOCH ≤ epoch) :
    FollowsHezeTopics config epoch ∧ FollowsIzarTopics config ahead epoch ↔
      config.IZAR_FORK_EPOCH.toNat ≤ epoch.toNat + ahead ∧
        epoch.toNat < config.IZAR_FORK_EPOCH.toNat + 2 := by
  unfold FollowsHezeTopics FollowsIzarTopics
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨heze, h.2⟩, h.1⟩⟩

/-! ## The clock -/

/-- The start of a slot in milliseconds, as a natural number, which never overflows. -/
def slotStartMs (config : Config) (genesisTimeMs : UInt64) (slot : Nat) : Nat :=
  genesisTimeMs.toNat + slot * config.SLOT_DURATION_MS.toNat

/-- The start of an epoch in milliseconds, as a natural number. -/
def epochStartMs (preset : Preset) (config : Config) (genesisTimeMs : UInt64) (epoch : Nat) :
    Nat :=
  slotStartMs config genesisTimeMs (epoch * preset.SLOTS_PER_EPOCH.toNat)

/-- The start of the first slot of Izar, in milliseconds. -/
def switchMs (preset : Preset) (config : Config) (genesisTimeMs : UInt64) : Nat :=
  epochStartMs preset config genesisTimeMs config.IZAR_FORK_EPOCH.toNat

theorem slotStartMs_mono {genesisTimeMs : UInt64} {a b : Nat} (le : a ≤ b) :
    slotStartMs config genesisTimeMs a ≤ slotStartMs config genesisTimeMs b :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

theorem epochStartMs_mono {genesisTimeMs : UInt64} {a b : Nat} (le : a ≤ b) :
    epochStartMs preset config genesisTimeMs a ≤ epochStartMs preset config genesisTimeMs b :=
  slotStartMs_mono (Nat.mul_le_mul_right _ le)

/-! ## The status of a peer -/

/-- The epoch of a clock is before `F` exactly while the clock is before `S`. -/
theorem epochAtTime_lt_switch_iff {genesisTimeMs timeMs : UInt64} {slot : Slot}
    (epochs : 0 < preset.SLOTS_PER_EPOCH)
    (slotOf : computeSlotAtTimeMs config genesisTimeMs timeMs = .ok slot) :
    computeEpochAtSlot preset slot < config.IZAR_FORK_EPOCH ↔
      timeMs.toNat < switchMs preset config genesisTimeMs := by
  unfold computeSlotAtTimeMs at slotOf
  obtain ⟨elapsed, elapsedOf, divided⟩ := bind_ok_iff.mp slotOf
  obtain ⟨-, elapsedNat⟩ := subChecked_ok_iff.mp elapsedOf
  obtain ⟨nonzero, quotient⟩ := divChecked_ok_iff.mp divided
  have started := (subChecked_ok_iff.mp elapsedOf).1
  have positive : 0 < config.SLOT_DURATION_MS.toNat :=
    Nat.pos_of_ne_zero fun zero => nonzero (UInt64.toNat_inj.mp zero)
  have perEpoch : 0 < preset.SLOTS_PER_EPOCH.toNat := UInt64.lt_iff_toNat_lt.mp epochs
  unfold computeEpochAtSlot switchMs epochStartMs slotStartMs
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_div, Nat.div_lt_iff_lt_mul perEpoch, quotient,
    Nat.div_lt_iff_lt_mul positive]
  omega

/-- **R10: a peer whose clock is on the other side of `F` is on another fork, by its status.**

One node is in an epoch before `F` and the other in one from `F` on, in either order.

So both should disconnect, however close their clocks are.

It rests on `digestsIdentify`, a finite check that the digests of a schedule tell its forks apart.

Compiled code passed that check for mainnet with `F` at 600,000 and for minimal with `F` at 2.

No theorem states it for those schedules. -/
theorem status_across_switch {genesisValidatorsRoot : Root} {localEpoch peerEpoch : Epoch}
    {localDigest : ForkDigest} {peer : Status fork}
    (identify : digestsIdentify config genesisValidatorsRoot = true)
    (localOf : computeForkDigest config genesisValidatorsRoot localEpoch = .ok localDigest)
    (peerOf : computeForkDigest config genesisValidatorsRoot peerEpoch = .ok peer.forkDigest)
    (across : ¬ (localEpoch < config.IZAR_FORK_EPOCH ↔ peerEpoch < config.IZAR_FORK_EPOCH)) :
    peer.isOnOtherFork config genesisValidatorsRoot localEpoch = .ok true := by
  have differ : peer.forkDigest ≠ localDigest := by
    intro same
    have left := firstEpochOfDigest_recovers identify peerOf
    rw [same, firstEpochOfDigest_recovers identify localOf, Option.some.injEq] at left
    refine across ?_
    rw [← UInt64.not_le, ← UInt64.not_le, ← Config.forkAtEpoch_eq_pq_iff,
      ← Config.forkAtEpoch_eq_pq_iff, left]
  simp [Status.isOnOtherFork, localOf, bind, Except.bind, pure, Except.pure, differ]

/-- **R10 by the clocks: one clock before `S` and one from `S` on are enough.**

The clocks can be one millisecond apart. -/
theorem status_across_switch_clocks {genesisValidatorsRoot : Root}
    {genesisTimeMs localTimeMs peerTimeMs : UInt64} {localSlot peerSlot : Slot}
    -- An epoch has at least one slot.
    {localDigest : ForkDigest} {peer : Status fork} (epochs : 0 < preset.SLOTS_PER_EPOCH)
    -- The digests of the schedule tell its forks apart.
    (identify : digestsIdentify config genesisValidatorsRoot = true)
    -- The local clock is in `localSlot`.
    (localAt : computeSlotAtTimeMs config genesisTimeMs localTimeMs = .ok localSlot)
    -- The clock of the peer is in `peerSlot`.
    (peerAt : computeSlotAtTimeMs config genesisTimeMs peerTimeMs = .ok peerSlot)
    -- The local digest is that of the epoch of the local slot.
    (localOf : computeForkDigest config genesisValidatorsRoot
      (computeEpochAtSlot preset localSlot) = .ok localDigest)
    -- The digest in the status of the peer is that of the epoch of its slot.
    (peerOf : computeForkDigest config genesisValidatorsRoot
      (computeEpochAtSlot preset peerSlot) = .ok peer.forkDigest)
    -- One clock is before `S` and the other is not.
    (across : ¬ (localTimeMs.toNat < switchMs preset config genesisTimeMs ↔
      peerTimeMs.toNat < switchMs preset config genesisTimeMs)) :
    -- The check of the status finds the peer on another fork.
    peer.isOnOtherFork config genesisValidatorsRoot (computeEpochAtSlot preset localSlot) =
      .ok true :=
  status_across_switch identify localOf peerOf (by
    rwa [epochAtTime_lt_switch_iff epochs localAt, epochAtTime_lt_switch_iff epochs peerAt])

/-- **R10 on one side: a peer in an epoch with the same digests passes the check.**

No fork and no change of the blob limits lies between the two epochs. -/
theorem status_same_side {genesisValidatorsRoot : Root} {localEpoch peerEpoch : Epoch}
    {peer : Status fork}
    (peerOf : computeForkDigest config genesisValidatorsRoot peerEpoch = .ok peer.forkDigest)
    (sameSide : ∀ start ∈ config.digestEpochs, start ≤ localEpoch ↔ start ≤ peerEpoch) :
    peer.isOnOtherFork config genesisValidatorsRoot localEpoch = .ok false := by
  simp [Status.isOnOtherFork, computeForkDigest_eq_of_sameSide sameSide, peerOf, bind,
    Except.bind, pure, Except.pure]

/-! ## The clock of a store -/

variable {store : Store preset fork} {currentTimeMs : UInt64}

/-- A slot is not from the future exactly when it starts at most the disparity after the clock. -/
theorem isFutureSlot_eq_false_iff {slot : Slot} {future : Bool}
    (clock : store.isFutureSlot config slot currentTimeMs = .ok future) :
    future = false ↔ slotStartMs config store.genesisTimeMs slot.toNat ≤
      currentTimeMs.toNat + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat := by
  unfold Store.isFutureSlot isFutureSlotAt at clock
  rw [mapError_ok_iff, bind_ok_iff] at clock
  obtain ⟨latest, latestOf, clock⟩ := clock
  obtain ⟨-, value⟩ := addChecked_ok_iff.mp latestOf
  unfold slotStartMs
  split at clock
  · rename_i early
    rw [UInt64.lt_iff_toNat_lt] at early
    cases clock
    simp only [reduceCtorEq, false_iff]
    have := Nat.zero_le (slot.toNat * config.SLOT_DURATION_MS.toNat)
    omega
  · rename_i late
    rw [UInt64.lt_iff_toNat_lt] at late
    obtain ⟨current, currentOf, rest⟩ := bind_ok_iff.mp clock
    cases rest
    unfold computeSlotAtTimeMs at currentOf
    obtain ⟨elapsed, elapsedOf, divided⟩ := bind_ok_iff.mp currentOf
    obtain ⟨-, elapsedNat⟩ := subChecked_ok_iff.mp elapsedOf
    obtain ⟨nonzero, quotient⟩ := divChecked_ok_iff.mp divided
    have positive : 0 < config.SLOT_DURATION_MS.toNat :=
      Nat.pos_of_ne_zero fun zero => nonzero (UInt64.toNat_inj.mp zero)
    rw [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, Nat.not_lt, quotient,
      Nat.le_div_iff_mul_le positive]
    omega

/-- The clock is in a range of slots exactly from the start of its first slot to its end.

The disparity widens the range at both ends. -/
theorem isWithinSlotRange_iff {slot : Slot} {range : UInt64} {within : Bool}
    -- The check of the range gives `within`.
    (clock : store.isWithinSlotRange config slot range currentTimeMs = .ok within) :
    -- The clock is in the range exactly when both bounds below hold.
    within = true ↔
      -- The first slot starts at most the disparity after the clock.
      slotStartMs config store.genesisTimeMs slot.toNat ≤
          currentTimeMs.toNat + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat ∧
        -- The clock is at most the disparity after the end of the last slot of the range.
        currentTimeMs.toNat ≤
          slotStartMs config store.genesisTimeMs (slot.toNat + range.toNat + 1) +
            config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat := by
  unfold Store.isWithinSlotRange at clock
  obtain ⟨future, futureOf, clock⟩ := bind_ok_iff.mp clock
  have start := isFutureSlot_eq_false_iff futureOf
  cases future with
  | true =>
    simp only [reduceCtorEq, false_iff] at start
    cases clock
    simp [start]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff, mapError_ok_iff] at clock
    obtain ⟨after, ⟨sum, sumOf, afterOf⟩, stop, stopOf, latest, latestOf, rest⟩ := clock
    cases rest
    have sumNat := (addChecked_ok_iff.mp sumOf).2
    have afterNat := (addChecked_ok_iff.mp afterOf).2
    have latestNat := (addChecked_ok_iff.mp latestOf).2
    unfold computeTimeAtSlotMs at stopOf
    obtain ⟨offset, offsetOf, stopOf⟩ := bind_ok_iff.mp stopOf
    have offsetNat := (mulChecked_ok_iff.mp offsetOf).2
    have stopNat := (addChecked_ok_iff.mp stopOf).2
    simp only [UInt64.toNat_one] at afterNat
    rw [and_iff_right (start.mp rfl)]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, Nat.not_lt]
    rw [latestNat, stopNat, offsetNat, afterNat, sumNat]
    rfl

/-- The clock is in a slot exactly from its start to its end, widened by the disparity. -/
theorem isCurrentSlot_iff {slot : Slot} {current : Bool}
    (clock : store.isCurrentSlot config slot currentTimeMs = .ok current) :
    current = true ↔
      slotStartMs config store.genesisTimeMs slot.toNat ≤
          currentTimeMs.toNat + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat ∧
        currentTimeMs.toNat ≤ slotStartMs config store.genesisTimeMs (slot.toNat + 1) +
          config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat :=
  isWithinSlotRange_iff clock

/-- The clock is in an epoch exactly from its start to its end, widened by the disparity. -/
theorem isWithinEpoch_iff {epoch : Epoch} {within : Bool}
    (clock : store.isWithinEpoch config epoch currentTimeMs = .ok within) :
    within = true ↔
      epochStartMs preset config store.genesisTimeMs epoch.toNat ≤
          currentTimeMs.toNat + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat ∧
        currentTimeMs.toNat ≤ epochStartMs preset config store.genesisTimeMs (epoch.toNat + 1) +
          config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat := by
  unfold Store.isWithinEpoch at clock
  simp only [bind_ok_iff, mapError_ok_iff] at clock
  obtain ⟨start, startOf, range, rangeOf, clock⟩ := clock
  have startNat := (mulChecked_ok_iff.mp startOf).2
  obtain ⟨positive, rangeNat⟩ := subChecked_ok_iff.mp rangeOf
  rw [UInt64.toNat_one] at positive rangeNat
  rw [isWithinSlotRange_iff clock, startNat, rangeNat]
  unfold epochStartMs
  rw [Nat.add_mul, Nat.one_mul, show epoch.toNat * preset.SLOTS_PER_EPOCH.toNat +
    (preset.SLOTS_PER_EPOCH.toNat - 1) + 1 =
      epoch.toNat * preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat by omega]

/-- **A vote for an epoch passes the clock from the start of that epoch to the end of the next.**

The disparity widens the window at both ends. -/
theorem isCurrentOrPreviousEpoch_iff {epoch : Epoch} {recent : Bool}
    (clock : store.isCurrentOrPreviousEpoch config epoch currentTimeMs = .ok recent) :
    recent = true ↔
      epochStartMs preset config store.genesisTimeMs epoch.toNat ≤
          currentTimeMs.toNat + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat ∧
        currentTimeMs.toNat ≤ epochStartMs preset config store.genesisTimeMs (epoch.toNat + 2) +
          config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat := by
  unfold Store.isCurrentOrPreviousEpoch at clock
  simp only [bind_ok_iff, mapError_ok_iff] at clock
  obtain ⟨current, currentOf, next, nextOf, previous, previousOf, rest⟩ := clock
  cases rest
  have nextNat := (addChecked_ok_iff.mp nextOf).2
  rw [UInt64.toNat_one] at nextNat
  rw [Bool.or_eq_true, isWithinEpoch_iff currentOf, isWithinEpoch_iff previousOf, nextNat]
  have first := epochStartMs_mono (preset := preset) (config := config)
    (genesisTimeMs := store.genesisTimeMs) (Nat.le_succ epoch.toNat)
  have second := epochStartMs_mono (preset := preset) (config := config)
    (genesisTimeMs := store.genesisTimeMs) (Nat.le_succ (epoch.toNat + 1))
  simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd] at first second ⊢
  omega

/-- **The windows of two slots in a row overlap exactly around the start of the second.**

At the switch the first slot is the last one of Heze, and the second is `S`.

So a payload vote of each side passes the clock only within the disparity of the switch. -/
theorem isCurrentSlot_both_iff {slot next : Slot} {first second : Bool}
    -- The second slot follows the first.
    (following : next.toNat = slot.toNat + 1)
    -- The check of the first slot gives `first`.
    (firstOf : store.isCurrentSlot config slot currentTimeMs = .ok first)
    -- The check of the second slot gives `second`.
    (secondOf : store.isCurrentSlot config next currentTimeMs = .ok second) :
    -- The clock is in both slots exactly when both bounds below hold.
    first = true ∧ second = true ↔
      -- The second slot starts at most the disparity after the clock.
      slotStartMs config store.genesisTimeMs next.toNat ≤
          currentTimeMs.toNat + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat ∧
        -- The clock is at most the disparity after the start of the second slot.
        currentTimeMs.toNat ≤ slotStartMs config store.genesisTimeMs next.toNat +
          config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat := by
  rw [isCurrentSlot_iff firstOf, isCurrentSlot_iff secondOf, following]
  have low := slotStartMs_mono (config := config) (genesisTimeMs := store.genesisTimeMs)
    (Nat.le_succ slot.toNat)
  have high := slotStartMs_mono (config := config) (genesisTimeMs := store.genesisTimeMs)
    (Nat.le_succ (slot.toNat + 1))
  simp only [Nat.succ_eq_add_one] at low high
  omega

/-- **The windows of two slots in a row leave no gap between them.** -/
theorem isCurrentSlot_no_gap {slot next : Slot} {first second : Bool}
    (following : next.toNat = slot.toNat + 1)
    (firstOf : store.isCurrentSlot config slot currentTimeMs = .ok first)
    (secondOf : store.isCurrentSlot config next currentTimeMs = .ok second)
    (started : slotStartMs config store.genesisTimeMs slot.toNat ≤ currentTimeMs.toNat)
    (ends : currentTimeMs.toNat ≤ slotStartMs config store.genesisTimeMs (next.toNat + 1)) :
    first = true ∨ second = true := by
  rw [isCurrentSlot_iff firstOf, isCurrentSlot_iff secondOf, ← following]
  omega

/-- An epoch is not from the future exactly when it starts at most the disparity after the clock. -/
theorem isFutureEpoch_eq_false_iff {epoch : Epoch} {future : Bool}
    (epochs : 0 < preset.SLOTS_PER_EPOCH)
    (clock : store.isFutureEpoch config epoch currentTimeMs = .ok future) :
    future = false ↔ epochStartMs preset config store.genesisTimeMs epoch.toNat ≤
      currentTimeMs.toNat + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat := by
  unfold Store.isFutureEpoch at clock
  obtain ⟨latest, latestOf, clock⟩ := bind_ok_iff.mp clock
  obtain ⟨-, value⟩ := addChecked_ok_iff.mp (mapError_ok_iff.mp latestOf)
  unfold epochStartMs slotStartMs
  split at clock
  · rename_i early
    rw [UInt64.lt_iff_toNat_lt] at early
    cases clock
    simp only [reduceCtorEq, false_iff]
    have := Nat.zero_le
      (epoch.toNat * preset.SLOTS_PER_EPOCH.toNat * config.SLOT_DURATION_MS.toNat)
    omega
  · rename_i late
    rw [UInt64.lt_iff_toNat_lt] at late
    obtain ⟨current, currentOf, rest⟩ := bind_ok_iff.mp clock
    cases rest
    unfold computeSlotAtTimeMs at currentOf
    obtain ⟨elapsed, elapsedOf, divided⟩ := bind_ok_iff.mp (mapError_ok_iff.mp currentOf)
    obtain ⟨-, elapsedNat⟩ := subChecked_ok_iff.mp elapsedOf
    obtain ⟨nonzero, quotient⟩ := divChecked_ok_iff.mp divided
    have positive : 0 < config.SLOT_DURATION_MS.toNat :=
      Nat.pos_of_ne_zero fun zero => nonzero (UInt64.toNat_inj.mp zero)
    have slots := UInt64.lt_iff_toNat_lt.mp epochs
    rw [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, Nat.not_lt, computeEpochAtSlot,
      UInt64.toNat_div, quotient, Nat.le_div_iff_mul_le slots, Nat.le_div_iff_mul_le positive]
    omega

/-! ## Votes -/

section Votes

variable {checks : SignatureChecks} {seen : Seen} {statuses : PayloadStatuses}
  {subnetId : UInt64}

/-- A vote whose clock checks pass is inside the window of its slot and of its epoch. -/
theorem voteTime_window {slot : Slot} {futureReason epochReason : String}
    -- The fork is Deneb or later.
    (deneb : .dencun ≤ fork)
    -- The clock checks of the vote accept it.
    (passed : voteTimeOutcome config store slot currentTimeMs futureReason epochReason =
      .ok accept) :
    -- The slot starts at most the disparity after the clock.
    slotStartMs config store.genesisTimeMs slot.toNat ≤
        currentTimeMs.toNat + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat ∧
      -- The clock is at most the disparity after the end of the epoch after that of the slot.
      currentTimeMs.toNat ≤ epochStartMs preset config store.genesisTimeMs
          ((computeEpochAtSlot preset slot).toNat + 2) +
        config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat := by
  unfold voteTimeOutcome at passed
  simp only [deneb, ↓reduceIte, bind_ok_iff] at passed
  obtain ⟨future, futureOf, passed⟩ := passed
  obtain ⟨notFuture, passed⟩ := andThenM_eq_ok_accept.mp passed
  obtain ⟨recent, recentOf, passed⟩ := bind_ok_iff.mp passed
  have isRecent : recent = true := by
    simpa [pure, Except.pure] using passed
  exact ⟨(isFutureSlot_eq_false_iff futureOf).mp (by simpa using notFuture),
    ((isCurrentOrPreviousEpoch_iff recentOf).mp isRecent).2⟩

/-- What an accepted Izar vote says of its data, before any state is read. -/
theorem izarVote_accept {pq : .pq ≤ fork} {vote : SingleAttestationPq}
    -- The store accepts the Izar vote.
    (accepted : validateSingleAttestationPq config checks seen store statuses pq vote currentTimeMs
      subnetId = .ok accept) :
    -- No vote of this validator for the target epoch was seen.
    (vote.data.target.epoch, vote.attesterIndex) ∉ seen.attestationValidatorEpochs ∧
      -- The clock checks of the vote accept it.
      voteTimeOutcome config store vote.data.slot currentTimeMs
        "attestation slot is from a future slot"
        "attestation epoch is not current or previous epoch" = .ok accept ∧
      -- The target epoch is the epoch of the slot.
      vote.data.target.epoch = computeEpochAtSlot preset vote.data.slot ∧
      -- The target epoch is `F` or later.
      config.IZAR_FORK_EPOCH ≤ vote.data.target.epoch := by
  unfold validateSingleAttestationPq at accepted
  obtain ⟨fresh, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨time, timeOf, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨timeAccept, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  subst timeAccept
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨same, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨izar, -⟩ := andThenM_eq_ok_accept.mp accepted
  exact ⟨by simpa using fresh, timeOf, by simpa using same, by simpa using izar⟩

/-- What an accepted Heze vote says of its data and of the voted block. -/
theorem hezeVote_accept {electra : .pectra ≤ fork} {vote : SingleAttestation}
    -- The store accepts the Heze vote.
    (accepted : validateSingleAttestation config checks seen store statuses electra vote
      currentTimeMs subnetId = .ok accept) :
    -- No vote of this validator for the target epoch was seen.
    (vote.data.target.epoch, vote.attesterIndex) ∉ seen.attestationValidatorEpochs ∧
      -- The index in the data is valid at the fork.
      isValidDataIndex fork vote.data.index = true ∧
      -- The store holds the voted block and its state.
      vote.data.beaconBlockRoot ∈ store.blocks ∧ vote.data.beaconBlockRoot ∈ store.blockStates ∧
      -- The clock checks of the vote accept it.
      voteTimeOutcome config store vote.data.slot currentTimeMs
        "attestation slot is from a future slot"
        "attestation epoch is not current or previous epoch" = .ok accept ∧
      -- The target epoch is the epoch of the slot.
      vote.data.target.epoch = computeEpochAtSlot preset vote.data.slot := by
  unfold validateSingleAttestation at accepted
  obtain ⟨fresh, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨index, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨voted, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  -- The head state gives the committee count and the subnet before the clock is read.
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨time, timeOf, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨timeAccept, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  subst timeAccept
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨same, -⟩ := andThenM_eq_ok_accept.mp accepted
  have known := votedBlockOutcome_eq_accept.mp voted
  exact ⟨by simpa using fresh, by simpa [dataIndexOutcome] using index, known.1, known.2, timeOf,
    by simpa using same⟩

/-- **ATT-7: no Izar vote with a target before `F` is accepted**, whatever the store and clock. -/
theorem izarVote_before_switch_not_accepted {pq : .pq ≤ fork} {vote : SingleAttestationPq}
    (before : vote.data.target.epoch < config.IZAR_FORK_EPOCH) :
    validateSingleAttestationPq config checks seen store statuses pq vote currentTimeMs subnetId ≠
      .ok accept := fun accepted =>
  absurd before (UInt64.not_lt.mpr (izarVote_accept accepted).2.2.2)

/-- **R6: no Izar vote is accepted before `S`, less the disparity.** -/
theorem izarVote_not_early {pq : .pq ≤ fork} {vote : SingleAttestationPq}
    (accepted : validateSingleAttestationPq config checks seen store statuses pq vote currentTimeMs
      subnetId = .ok accept) :
    switchMs preset config store.genesisTimeMs ≤
      currentTimeMs.toNat + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat := by
  obtain ⟨-, time, same, izar⟩ := izarVote_accept accepted
  refine Nat.le_trans (slotStartMs_mono ?_)
    (voteTime_window (Nat.le_trans (by decide) pq) time).1
  rw [same, UInt64.le_iff_toNat_le, computeEpochAtSlot, UInt64.toNat_div] at izar
  exact Nat.le_trans (Nat.mul_le_mul_right _ izar) (Nat.div_mul_le_self _ _)

/-- **No Heze vote for an epoch before `F` is accepted after the start of `F + 1`.**

The disparity is added to that time.

The Heze topics are followed until `F + 2`, so they outlive every such vote. -/
theorem hezeVote_not_late {electra : .pectra ≤ fork} {vote : SingleAttestation}
    (before : vote.data.target.epoch < config.IZAR_FORK_EPOCH)
    (accepted : validateSingleAttestation config checks seen store statuses electra vote
      currentTimeMs subnetId = .ok accept) :
    currentTimeMs.toNat ≤ epochStartMs preset config store.genesisTimeMs
        (config.IZAR_FORK_EPOCH.toNat + 1) + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat := by
  obtain ⟨-, -, -, -, time, same⟩ := hezeVote_accept accepted
  refine Nat.le_trans (voteTime_window (Nat.le_trans (by decide) electra) time).2
    (Nat.add_le_add_right (epochStartMs_mono ?_) _)
  rw [same, UInt64.lt_iff_toNat_lt] at before
  omega

/-- **An accepted Heze vote for an epoch before `F` is ignored when resent as an Izar vote.**

The Izar vote carries the same data and the same attester, whatever its signature.

The Izar store has the same genesis, and still holds the voted block and the state after it.

The messages seen can differ, so this holds before and after the Heze vote is recorded. -/
theorem izarVote_of_accepted_hezeVote {izarStore : Store preset .pq}
    {hezeStore : Store preset .hegota} {hezeSeen izarSeen : Seen} {hezeSubnet : UInt64}
    {old : SingleAttestation} {new : SingleAttestationPq}
    -- The Heze store accepts the Heze vote.
    (accepted : validateSingleAttestation config checks hezeSeen hezeStore statuses (by decide) old
      currentTimeMs hezeSubnet = .ok accept)
    -- The target epoch of the Heze vote is before `F`.
    (before : old.data.target.epoch < config.IZAR_FORK_EPOCH)
    -- The Izar vote carries the same data.
    (sameData : new.data = old.data)
    -- The two stores have the same genesis time.
    (genesis : izarStore.genesisTimeMs = hezeStore.genesisTimeMs)
    -- The Izar store holds the voted block.
    (known : old.data.beaconBlockRoot ∈ izarStore.blocks)
    -- The Izar store holds the state after the voted block.
    (valid : old.data.beaconBlockRoot ∈ izarStore.blockStates) :
    -- The Izar store ignores the Izar vote.
    ∃ reason, validateSingleAttestationPq config checks izarSeen izarStore statuses (by decide) new
      currentTimeMs subnetId = .ok (.ignore reason) := by
  obtain ⟨-, index, -, -, time, same⟩ := hezeVote_accept accepted
  by_cases fresh : (new.data.target.epoch, new.attesterIndex) ∈
      izarSeen.attestationValidatorEpochs
  · exact ⟨_, validateSingleAttestationPq_of_seen fresh⟩
  · refine ⟨_, validateSingleAttestationPq_of_pre_upgrade_target fresh ?_ ?_ ?_ ?_ ?_ ?_⟩
    · rw [sameData]; exact index
    · rw [sameData]; exact known
    · rw [sameData]; exact valid
    · rw [sameData, ← time]
      unfold voteTimeOutcome Store.isCurrentOrPreviousEpoch Store.isWithinEpoch
        Store.isWithinSlotRange Store.isFutureSlot
      simp only [genesis]
      rfl
    · rw [sameData]; exact same
    · rw [sameData]; exact before

/-- **WIN-3: an accepted Heze vote silences the Izar vote of its validator for that epoch.**

Both sides of the switch share the messages seen.

So a node that takes a Heze vote for an epoch from `F` on then ignores the Izar vote for it.

Only the validator can cause that, since the Heze vote carries its own BLS signature. -/
theorem izarVote_silenced_by_hezeVote {pq : .pq ≤ fork} {setup : Cryptography.Kzg.TrustedSetup}
    {hezeStore : Store preset .hegota} {blockHashOf : BlockHashOf preset .hegota}
    {hezeSeen after : Seen} {hezeSubnet hezeTimeMs : UInt64} {old : SingleAttestation}
    {new : SingleAttestationPq}
    -- The Heze store accepts the Heze vote, and the messages seen become `after`.
    (accepted : validateGossipMessage config checks setup blockHashOf hezeSeen hezeStore statuses
      hezeTimeMs (.singleAttestation (by decide) old hezeSubnet) = .ok (accept, after))
    -- The Izar vote has the same target epoch.
    (sameTarget : new.data.target.epoch = old.data.target.epoch)
    -- The Izar vote has the same attester.
    (sameAttester : new.attesterIndex = old.attesterIndex) :
    -- With the messages seen `after`, any store ignores the Izar vote as already seen.
    validateSingleAttestationPq config checks after store statuses pq new currentTimeMs subnetId =
      .ok (.ignore "already seen attestation for this epoch and validator") := by
  have validated := validateGossipMessage_outcome accepted
  have recorded := validateGossipMessage_of_accept validated
    (after := hezeSeen.recordAttestation old.data.target.epoch old.attesterIndex) rfl
  rw [accepted, Except.ok.injEq, Prod.mk.injEq] at recorded
  rw [recorded.2]
  exact validateSingleAttestationPq_of_seen (by
    simp [Seen.recordAttestation, sameTarget, sameAttester])

/-- A recorded vote for an epoch before `F` leaves the keys of the votes from `F` on as they were.

So late Heze votes for the last Heze epochs silence no Izar vote. -/
theorem recordAttestation_before_switch {old new : Epoch} {attester other : ValidatorIndex}
    (before : old < config.IZAR_FORK_EPOCH) (izar : config.IZAR_FORK_EPOCH ≤ new) :
    (new, other) ∈ (seen.recordAttestation old attester).attestationValidatorEpochs ↔
      (new, other) ∈ seen.attestationValidatorEpochs := by
  have differ : new ≠ old := fun same => absurd before (UInt64.not_lt.mpr (same ▸ izar))
  simp [Seen.recordAttestation, differ]

/-- **An aggregate is on no Izar topic, and a Heze one for an epoch before `F` ends at `F + 1`.** -/
theorem hezeAggregate_not_late {signed : SignedAggregateAndProof preset fork}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The target epoch of the aggregate is before `F`.
    (before : signed.message.aggregate.data.target.epoch < config.IZAR_FORK_EPOCH)
    -- The store accepts the aggregate.
    (accepted : validateAggregateAndProof config checks seen store statuses signed currentTimeMs =
      .ok accept) :
    -- Izar lists no aggregate topic.
    .beaconAggregateAndProof ∉ config.gossipTopics .pq ∧
      -- The clock is at most the disparity after the start of epoch `F + 1`.
      currentTimeMs.toNat ≤ epochStartMs preset config store.genesisTimeMs
        (config.IZAR_FORK_EPOCH.toNat + 1) + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat := by
  refine ⟨by simp [mem_gossipTopics_izar_iff, subnetTopics], ?_⟩
  unfold validateAggregateAndProof at accepted
  simp only [electra, ↓reduceDIte] at accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  split at accepted
  · unfold validateAggregateInCommittee at accepted
    obtain ⟨root, -, accepted⟩ := bind_ok_iff.mp accepted
    obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
    obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
    obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
    obtain ⟨_, -, accepted⟩ := bind_ok_iff.mp accepted
    obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
    obtain ⟨time, timeOf, accepted⟩ := bind_ok_iff.mp accepted
    obtain ⟨timeAccept, accepted⟩ := andThenM_eq_ok_accept.mp accepted
    subst timeAccept
    obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
    obtain ⟨same, -⟩ := andThenM_eq_ok_accept.mp accepted
    have same : signed.message.aggregate.data.target.epoch =
        computeEpochAtSlot preset signed.message.aggregate.data.slot := by simpa using same
    refine Nat.le_trans (voteTime_window (Nat.le_trans (by decide) electra) timeOf).2
      (Nat.add_le_add_right (epochStartMs_mono ?_) _)
    rw [same, UInt64.lt_iff_toNat_lt] at before
    omega
  · cases accepted

/-- **The BLS form of a vote is rejected on an Izar topic**, without any other check. -/
theorem blsVote_rejected_at_izar {setup : Cryptography.Kzg.TrustedSetup}
    {blockHashOf : BlockHashOf preset fork} {electra : .pectra ≤ fork} {vote : SingleAttestation}
    (izar : .izar ≤ fork) :
    (GossipMessage.singleAttestation electra vote subnetId).validate config checks setup blockHashOf
        seen store statuses currentTimeMs =
      .ok (.reject "single attestation must carry an XMSS signature from Izar") := by
  simp [GossipMessage.validate, izar, pure, Except.pure]

end Votes

/-! ## Payload votes -/

section PayloadVotes

variable {checks : SignatureChecks} {seen : Seen} {gloas : .glamsterdam ≤ fork}
  {message : PayloadAttestationMessage fork}

/-- An accepted payload vote is at the epoch floor of its fork or later, and in the current slot. -/
theorem payloadVote_accept
    (accepted : validatePayloadAttestationMessage config checks seen store gloas message
      currentTimeMs = .ok accept) :
    payloadAttestationEpochFloor config fork ≤ computeEpochAtSlot preset message.data.slot ∧
      store.isCurrentSlot config message.data.slot currentTimeMs = .ok true := by
  unfold validatePayloadAttestationMessage at accepted
  obtain ⟨floor, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨current, currentOf, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨isCurrent, -⟩ := andThenM_eq_ok_accept.mp accepted
  exact ⟨by simpa using floor, by simpa using (ignoreUnless_eq_accept.mp isCurrent) ▸ currentOf⟩

/-- **PTC-1: an Izar payload vote for a slot before `S` is rejected, at any time.**

A vote on a block for the same slot is only ignored (`izarVote_of_accepted_hezeVote`). -/
theorem izarPayloadVote_before_switch_rejected (pq : .pq ≤ fork)
    (before : computeEpochAtSlot preset message.data.slot < config.IZAR_FORK_EPOCH) :
    validatePayloadAttestationMessage config checks seen store gloas message currentTimeMs =
      .ok (.reject "payload attestation's slot is pre-izar") := by
  have izar : Fork.izar ≤ fork := Nat.le_trans (by decide) pq
  rw [validatePayloadAttestationMessage_of_before_floor
    (by simpa [payloadAttestationEpochFloor, izar] using before)]
  simp [payloadAttestationEpochReason, izar]

/-- **R6: no Izar payload vote is accepted before `S`, less the disparity.** -/
theorem izarPayloadVote_not_early (pq : .pq ≤ fork)
    (accepted : validatePayloadAttestationMessage config checks seen store gloas message
      currentTimeMs = .ok accept) :
    switchMs preset config store.genesisTimeMs ≤
      currentTimeMs.toNat + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat := by
  obtain ⟨floor, current⟩ := payloadVote_accept accepted
  have izar : Fork.izar ≤ fork := Nat.le_trans (by decide) pq
  rw [payloadAttestationEpochFloor, ite_eq_left izar, UInt64.le_iff_toNat_le, computeEpochAtSlot,
    UInt64.toNat_div] at floor
  exact Nat.le_trans (slotStartMs_mono (Nat.le_trans (Nat.mul_le_mul_right _ floor)
    (Nat.div_mul_le_self _ _))) ((isCurrentSlot_iff current).mp rfl).1

/-- **No payload vote for a slot before `S` is accepted after `S`, plus the disparity.** -/
theorem hezePayloadVote_not_late (epochs : 0 < preset.SLOTS_PER_EPOCH)
    (before : computeEpochAtSlot preset message.data.slot < config.IZAR_FORK_EPOCH)
    (accepted : validatePayloadAttestationMessage config checks seen store gloas message
      currentTimeMs = .ok accept) :
    currentTimeMs.toNat ≤ switchMs preset config store.genesisTimeMs +
      config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat := by
  refine Nat.le_trans ((isCurrentSlot_iff (payloadVote_accept accepted).2).mp rfl).2
    (Nat.add_le_add_right (slotStartMs_mono ?_) _)
  rw [UInt64.lt_iff_toNat_lt, computeEpochAtSlot, UInt64.toNat_div,
    Nat.div_lt_iff_lt_mul (UInt64.lt_iff_toNat_lt.mp epochs)] at before
  exact before

end PayloadVotes

/-! ## Preferences and bids -/

/-- From `S` on, each slot before `S` is past, when the clock disparity is below a slot. -/
theorem isPastSlot_of_before_switch {fork : Fork} {store : Store preset fork} {slot : Slot}
    {currentTimeMs : UInt64} {past : Bool}
    (computed : store.isPastSlot config slot currentTimeMs = .ok past)
    (small : config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat < config.SLOT_DURATION_MS.toNat)
    (reached : switchMs preset config store.genesisTimeMs ≤ currentTimeMs.toNat)
    (before : slot.toNat < config.IZAR_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat) :
    past = true := by
  have next : slotStartMs config store.genesisTimeMs slot.toNat + config.SLOT_DURATION_MS.toNat ≤
      switchMs preset config store.genesisTimeMs := by
    unfold switchMs epochStartMs slotStartMs
    have := Nat.mul_le_mul_right config.SLOT_DURATION_MS.toNat (Nat.succ_le_of_lt before)
    rw [Nat.succ_mul] at this
    omega
  unfold Store.isPastSlot at computed
  obtain ⟨future, futureOf, computed⟩ := bind_ok_iff.mp computed
  have now : future = false := (isFutureSlot_eq_false_iff futureOf).mpr (by omega)
  subst now
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff, mapError_ok_iff] at computed
  obtain ⟨start, startOf, latest, latestOf, computed⟩ := computed
  cases computed
  have latestNat := (addChecked_ok_iff.mp latestOf).2
  unfold computeTimeAtSlotMs at startOf
  obtain ⟨offset, offsetOf, startOf⟩ := bind_ok_iff.mp startOf
  have offsetNat := (mulChecked_ok_iff.mp offsetOf).2
  have startNat := (addChecked_ok_iff.mp startOf).2
  unfold slotStartMs at next
  rw [decide_eq_true_iff, UInt64.lt_iff_toNat_lt, latestNat, startNat, offsetNat]
  omega

section Preferences

variable {checks : SignatureChecks} {seen : Seen} {gloas : .glamsterdam ≤ fork}

/-- **PREF-2: no preferences for `F` are accepted on an Izar topic**, unless `F` is genesis. -/
theorem izarPreferences_for_switch_not_accepted (pq : .pq ≤ fork)
    {signed : SignedProposerPreferences fork} (late : config.IZAR_FORK_EPOCH ≠ GENESIS_EPOCH)
    (atSwitch : computeEpochAtSlot preset signed.message.proposalSlot = config.IZAR_FORK_EPOCH) :
    validateProposerPreferences config checks seen store gloas signed currentTimeMs ≠
      .ok accept := by
  intro accepted
  unfold validateProposerPreferences at accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨other, -⟩ := andThenM_eq_ok_accept.mp accepted
  have izar : Fork.izar ≤ fork := Nat.le_trans (by decide) pq
  simp [proposalAtUpgrade, preferencesUpgradeEpoch, izar, atSwitch, late] at other

/-- **PREF-2: the first preferences for `F` are ignored on an Izar topic**, at any time. -/
theorem izarPreferences_for_switch_ignored (pq : .pq ≤ fork)
    -- `F` is not the genesis epoch.
    {signed : SignedProposerPreferences fork} (late : config.IZAR_FORK_EPOCH ≠ GENESIS_EPOCH)
    -- Gloas starts no later than Izar.
    (ordered : config.GLOAS_FORK_EPOCH ≤ config.IZAR_FORK_EPOCH)
    -- The preferences are for a slot of `F`.
    (atSwitch : computeEpochAtSlot preset signed.message.proposalSlot = config.IZAR_FORK_EPOCH)
    -- The node holds no preferences for that slot and dependent root.
    (fresh : seen.proposerPreferencesFor
      (signed.message.proposalSlot, signed.message.dependentRoot) = none) :
    -- The store ignores the preferences.
    validateProposerPreferences config checks seen store gloas signed currentTimeMs =
      .ok (.ignore "proposal epoch is the upgrade epoch") := by
  have izar : Fork.izar ≤ fork := Nat.le_trans (by decide) pq
  simp [validateProposerPreferences, fresh, atSwitch, ordered, proposalAtUpgrade,
    preferencesUpgradeEpoch, izar, late, pure, Except.pure]

/-- **R8: the Heze topic has no rule about preferences for `F`.**

The check that the Izar topic adds passes there for every epoch. -/
theorem hezePreferences_no_switch_rule (epoch : Epoch) :
    proposalAtUpgrade config .hegota epoch = false := by
  simp (config := { decide := true }) [proposalAtUpgrade, preferencesUpgradeEpoch]

/-- Whether the messages seen hold no preferences for a slot of `F`. -/
def NoSwitchPreferences (preset : Preset) (config : Config) (seen : Seen) : Prop :=
  ∀ slot root preferences, seen.proposerPreferencesFor (slot, root) = some preferences →
    computeEpochAtSlot preset slot ≠ config.IZAR_FORK_EPOCH

/-- A node that has seen no message holds no preferences for `F`. -/
theorem noSwitchPreferences_empty : NoSwitchPreferences preset config {} := by
  intro _ _ _ held
  simp [Seen.proposerPreferencesFor] at held

/-- **Only a Heze topic can give a node preferences for `F`.**

Every message on an Izar topic, whatever its verdict, keeps the node without them. -/
theorem noSwitchPreferences_izar {pqStore : Store preset .pq}
    {setup : Cryptography.Kzg.TrustedSetup} {blockHashOf : BlockHashOf preset .pq}
    {statuses : PayloadStatuses} {message : GossipMessage preset .pq} {outcome : ValidationResult}
    -- `F` is not the genesis epoch.
    {after : Seen} (late : config.IZAR_FORK_EPOCH ≠ GENESIS_EPOCH)
    -- The messages seen hold no preferences for a slot of `F`.
    (without : NoSwitchPreferences preset config seen)
    -- The Izar store gives a verdict on the message, and the messages seen become `after`.
    (validated : validateGossipMessage config checks setup blockHashOf seen pqStore statuses
      currentTimeMs message = .ok (outcome, after)) :
    -- The messages seen `after` still hold no preferences for a slot of `F`.
    NoSwitchPreferences preset config after := by
  have verdict := validateGossipMessage_outcome validated
  cases accepted : outcome.isAccept with
  | false =>
    rw [validateGossipMessage_of_not_accept verdict accepted, Except.ok.injEq,
      Prod.mk.injEq] at validated
    exact validated.2 ▸ without
  | true =>
    obtain rfl : outcome = accept := by cases outcome <;> simp_all [isAccept]
    obtain ⟨recorded, recordedOf⟩ := GossipMessage.recordSeen_of_accept verdict
    rw [validateGossipMessage_of_accept verdict recordedOf, Except.ok.injEq,
      Prod.mk.injEq] at validated
    obtain rfl := validated.2
    -- Only valid preferences add a key, and the Izar topic accepts none for `F`.
    cases message with
    | proposerPreferences gloas signed =>
      cases recordedOf
      intro slot root preferences held
      by_cases same : (slot, root) = (signed.message.proposalSlot, signed.message.dependentRoot)
      · intro atSwitch
        rw [(Prod.mk.inj same).1] at atSwitch
        exact izarPreferences_for_switch_not_accepted (gloas := gloas) (Nat.le_refl _) late atSwitch
          verdict
      · refine without slot root preferences ?_
        simpa [Seen.proposerPreferencesFor, Seen.recordProposerPreferences, List.lookup_cons,
          beq_false_of_ne same] using held
    | beaconAttestation early => exact absurd early (by decide)
    | aggregateAndProof signed =>
      obtain ⟨root, -, rest⟩ := bind_ok_iff.mp recordedOf
      cases rest
      exact without
    | dataColumnSidecar fulu sidecar subnet =>
      cases recordedOf
      intro slot root preferences held
      refine without slot root preferences ?_
      unfold Seen.recordColumnSidecar at held
      split at held <;> exact held
    | _ => cases recordedOf; exact without

/-- **BID-5: a bid is accepted only if the node holds preferences for its slot.** -/
theorem bid_accept_holds_preferences {signed : SignedExecutionPayloadBid preset fork}
    (accepted : validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs =
      .ok accept) :
    ∃ root preferences,
      seen.proposerPreferencesFor (signed.message.slot, root) = some preferences := by
  unfold validateExecutionPayloadBid at accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨timely, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨due, -, accepted⟩ := bind_ok_iff.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
  split at accepted
  · cases accepted
  · obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
    split at accepted
    · cases accepted
    · obtain ⟨lookahead, -, accepted⟩ := bind_ok_iff.mp accepted
      obtain ⟨-, accepted⟩ := andThenM_eq_ok_accept.mp accepted
      obtain ⟨root, -, accepted⟩ := bind_ok_iff.mp accepted
      split at accepted
      · cases accepted
      · rename_i preferences held
        exact ⟨root, preferences, held⟩

/-- **R8: without preferences from the Heze topic, no bid for `F` is accepted.** -/
theorem bid_for_switch_not_accepted {signed : SignedExecutionPayloadBid preset fork}
    (without : NoSwitchPreferences preset config seen)
    (atSwitch : computeEpochAtSlot preset signed.message.slot = config.IZAR_FORK_EPOCH) :
    validateExecutionPayloadBid config checks seen store gloas signed currentTimeMs ≠
      .ok accept := fun accepted =>
  have ⟨root, preferences, held⟩ := bid_accept_holds_preferences accepted
  without _ root preferences held atSwitch

end Preferences

/-! ## Attester slashings -/

/-- **ASL: the pause of attester slashings on the Izar topic, in clock time.**

It runs from the disable epoch until `S`, and the disparity moves both ends earlier. -/
theorem attesterSlashingsOpen_eq_false_iff {opened : Bool} (izar : .izar ≤ fork)
    -- An epoch has at least one slot.
    (epochs : 0 < preset.SLOTS_PER_EPOCH)
    -- The check of the clock gives `opened`.
    (clock : attesterSlashingsOpen config store currentTimeMs = .ok opened) :
    -- Attester slashings are paused exactly when both bounds below hold.
    opened = false ↔
      -- The disable epoch starts at most the disparity after the clock.
      epochStartMs preset config store.genesisTimeMs
            config.ATTESTER_SLASHINGS_DISABLED_EPOCH.toNat ≤
          currentTimeMs.toNat + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat ∧
        -- The clock plus the disparity is before `S`.
        currentTimeMs.toNat + config.MAXIMUM_GOSSIP_CLOCK_DISPARITY.toNat <
          switchMs preset config store.genesisTimeMs := by
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) izar
  simp only [attesterSlashingsOpen, fulu, izar, ↓reduceIte, and_true] at clock
  obtain ⟨early, earlyOf, clock⟩ := bind_ok_iff.mp clock
  have start := isFutureEpoch_eq_false_iff epochs earlyOf
  cases early with
  | true =>
    cases clock
    simp only [reduceCtorEq, false_iff] at start
    simp [start]
  | false =>
    obtain ⟨before, beforeOf, opens⟩ := bind_ok_iff.mp clock
    cases opens
    have stop := isFutureEpoch_eq_false_iff epochs beforeOf
    rw [and_iff_right (start.mp rfl), ← Nat.not_le, switchMs, ← stop]
    simp

/-- **ASL: a disable epoch at `F` or later gives no pause**, as on the minimal configuration.

So an attester slashing just before `S` goes on to the other checks of the Izar topic. -/
theorem attesterSlashings_never_paused {opened : Bool} (izar : .izar ≤ fork)
    (epochs : 0 < preset.SLOTS_PER_EPOCH)
    (none : config.IZAR_FORK_EPOCH ≤ config.ATTESTER_SLASHINGS_DISABLED_EPOCH)
    (clock : attesterSlashingsOpen config store currentTimeMs = .ok opened) : opened = true := by
  rw [← Bool.not_eq_false, attesterSlashingsOpen_eq_false_iff izar epochs clock, switchMs]
  have := epochStartMs_mono (preset := preset) (config := config)
    (genesisTimeMs := store.genesisTimeMs) (UInt64.le_iff_toNat_le.mp none)
  omega

/-! ## Verdicts -/

/-- **Each message gets exactly one of four results.**

They are accept, ignore, reject, and an error where a step of the rules has no value. -/
theorem verdict_exactly_one {checks : SignatureChecks} {seen : Seen}
    {statuses : PayloadStatuses} {setup : Cryptography.Kzg.TrustedSetup}
    {blockHashOf : BlockHashOf preset fork} (message : GossipMessage preset fork) :
    -- The verdict on the message, and the four results that it can be.
    let verdict := message.validate config checks setup blockHashOf seen store statuses
      currentTimeMs
    let accepts := verdict = .ok accept
    let ignores := ∃ reason, verdict = .ok (.ignore reason)
    let rejects := ∃ reason, verdict = .ok (.reject reason)
    let fails := ∃ error, verdict = .error error
    -- The verdict is one of the four, and accept excludes ignore and reject.
    (accepts ∨ ignores ∨ rejects ∨ fails) ∧ ¬(accepts ∧ ignores) ∧ ¬(accepts ∧ rejects) ∧
      -- Each other pair of results also excludes each other.
      ¬(accepts ∧ fails) ∧ ¬(ignores ∧ rejects) ∧ ¬(ignores ∧ fails) ∧ ¬(rejects ∧ fails) := by
  intro verdict
  rcases verdict with error | _ | _ | _ <;> simp

/-- **An Izar vote gets an error only when one of the reads of its checks fails.**

The reads are the clock, the head state, its advance and the committee.

They are also the attester, the signing root and the ancestors with the payload. -/
theorem izarVote_verdict_of_reads {checks : SignatureChecks} {seen : Seen}
    -- An Izar vote on a store from Izar on.
    {statuses : PayloadStatuses} {subnetId : UInt64} {pq : .pq ≤ fork} {vote : SingleAttestationPq}
    {head state : BeaconState preset fork} {next : Epoch} {time ancestry : ValidationResult}
    {committee : Array ValidatorIndex} {attester : Validator} {signingRoot : Root}
    -- The head state is read.
    (headOf : gossipHeadState config store = .ok head)
    -- The epoch after the target epoch does not overflow.
    (nextOf : addChecked vote.data.target.epoch 1 = .ok next)
    -- The head state advances to the target epoch.
    (advanced : gossipStateAtEpoch config checks head vote.data.target.epoch = .ok state)
    -- The clock checks of the vote give a result.
    (clock : voteTimeOutcome config store vote.data.slot currentTimeMs
      "attestation slot is from a future slot"
      "attestation epoch is not current or previous epoch" = .ok time)
    -- The committee of the vote is read.
    (committeeOf : getBeaconCommittee state vote.data.slot vote.committeeIndex = .ok committee)
    -- The attester is read.
    (found : getValidator state vote.attesterIndex = .ok attester)
    -- The signing root of the data is computed.
    (rootOf : signingRootAtEpoch config state DOMAIN_BEACON_ATTESTER vote.data.target.epoch
      vote.data = .ok signingRoot)
    -- The check of the ancestors with the payload gives a result.
    (ancestryOf : voteOutcome store statuses vote.data = .ok ancestry) :
    -- The store gives the vote a verdict, with no error.
    ∃ verdict, validateSingleAttestationPq config checks seen store statuses pq vote currentTimeMs
      subnetId = .ok verdict :=
  ⟨_, validateSingleAttestationPq_eq headOf nextOf advanced clock committeeOf found rootOf rfl
    ancestryOf⟩

end EthLib.Consensus.Proofs.Gossip.IzarSwitch
