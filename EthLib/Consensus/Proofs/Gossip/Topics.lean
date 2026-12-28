module

public import EthLib.Consensus.Gossip.Topics
public import EthLib.Consensus.Proofs.ShufflePermutation
public import EthLib.Networking.Proofs.Gossip.Subnet
public import EthLib.Networking.Proofs.Gossip.Topic

/-!
# `Consensus.Proofs.Gossip.Topics`

Properties of the gossip topics and of the subnets of messages.

- Each topic name parses back to its topic, so no two topics share a name.
- No topic name holds `/`, so the topic string of each topic parses back to it.
- Every subnet of a topic of a fork is below the number of subnets of its kind.
- Each subnet that a message is sent on is below that number.
- A node subscribes to as many attestation subnets as the configuration says.
- From Gloas until Izar, the topics are those of Fulu, then the four topics that Gloas adds.
-/

@[expose] public section

namespace EthLib.Consensus.Proofs.Gossip.Topics

open EthLib.Base
open EthLib.Consensus
open EthLib.Networking.Gossip
open EthLib.Networking.Proofs.Gossip.Topic

/-- The name of a subnet topic holds a decimal digit, from its subnet ID. -/
theorem exists_digit_subnetTopicName (base : String) (subnet : SubnetID) :
    ∃ c ∈ (subnetTopicName base subnet).toList, c.isDigit = true := by
  obtain ⟨c, member⟩ :=
    List.exists_mem_of_ne_nil _ (Nat.toDigits_ne_nil (b := 10) (n := subnet.toNat))
  refine ⟨c, ?_, Nat.isDigit_of_mem_toDigits (by decide) (by decide) member⟩
  simp [subnetTopicName, member]

/-- No name of a topic with no subnet holds a decimal digit. -/
theorem no_digit_globalTopics : ∀ topic ∈ GossipTopic.globalTopics, ∀ c ∈ topic.name.toList,
    c.isDigit = false :=
  -- Instance search would decide the inner bound by checking every character, not the list.
  @of_decide_eq_true _ (@List.decidableBAll _ _ (fun _ => List.decidableBAll _ _) _) rfl

/-- The name of a subnet topic is not the name of a topic with no subnet. -/
theorem find?_global_subnetTopicName {t : GossipTopic} {base : String} {subnet : SubnetID}
    (named : t.name = subnetTopicName base subnet) :
    GossipTopic.globalTopics.find? (·.name == t.name) = none := by
  rw [List.find?_eq_none]
  intro topic member same
  obtain ⟨c, inside, digit⟩ := exists_digit_subnetTopicName base subnet
  rw [← named, ← (beq_iff_eq.mp same)] at inside
  simp [no_digit_globalTopics topic member c inside] at digit

/--
A base name reads no subnet in the names of another base name.

Neither base, followed by `_`, may start the other.
-/
theorem parseSubnetTopicName_other {base other : String} (subnet : SubnetID)
    (differ : (base ++ "_").toList.isPrefixOf (other ++ "_").toList = false ∧
      (other ++ "_").toList.isPrefixOf (base ++ "_").toList = false) :
    parseSubnetTopicName base (subnetTopicName other subnet) = none := by
  have shape : (subnetTopicName other subnet).toList =
      (other ++ "_").toList ++ Nat.toDigits 10 subnet.toNat := by
    simp [subnetTopicName]
  -- Two prefixes of one list are comparable, and the two base names are not.
  have notPrefix : ¬ ((base ++ "_").toList <+: (other ++ "_").toList ++
      Nat.toDigits 10 subnet.toNat) := by
    intro prefixed
    rcases List.prefix_or_prefix_of_prefix prefixed (List.prefix_append _ _) with left | right
    · rw [← List.isPrefixOf_iff_prefix, differ.1] at left
      cases left
    · rw [← List.isPrefixOf_iff_prefix, differ.2] at right
      cases right
  have fails : ((base ++ "_").toList.isPrefixOf
      ((other ++ "_").toList ++ Nat.toDigits 10 subnet.toNat)) = false := by
    rwa [Bool.eq_false_iff, ne_eq, List.isPrefixOf_iff_prefix]
  simp only [parseSubnetTopicName, isPrefixOf?_eq_ite, shape, fails]
  rfl

/-- The name of every topic parses back to the topic. -/
theorem ofName?_name (topic : GossipTopic) : GossipTopic.ofName? topic.name = some topic := by
  cases topic <;>
    first
    | rfl
    | (rename_i subnet
       rw [GossipTopic.ofName?, find?_global_subnetTopicName rfl]
       simp (disch := decide) only [GossipTopic.name, GossipTopic.subnetBases,
         List.findSome?_cons, parseSubnetTopicName_subnetTopicName, Option.map_some,
         parseSubnetTopicName_other, Option.map_none])

/-- Two topics with one name are one topic. -/
theorem name_injective : Function.Injective GossipTopic.name := fun a b same => by
  have := ofName?_name a
  rw [same, ofName?_name b] at this
  exact (Option.some.inj this).symm

/-- No topic name contains `/`, so the topic string of a name parses back to it. -/
theorem slash_not_mem_name (topic : GossipTopic) : '/' ∉ topic.name.toList := by
  cases topic <;>
    first
    | decide
    | exact slash_not_mem_subnetTopicName (by decide) _

/-- The topic string of a topic, with some digest, parses back to that digest and that topic. -/
theorem parseTopic_topicString_name (digest : ForkDigest) (topic : GossipTopic) :
    parseTopic (topicString digest topic.name) = .ok (digest, topic.name) :=
  parseTopic_topicString digest (slash_not_mem_name topic)

/-- Every attestation subnet topic of a fork is below the number of attestation subnets. -/
theorem gossipTopics_beaconAttestation {config : Config} {fork : Fork} {subnet : SubnetID}
    (member : .beaconAttestation subnet ∈ config.gossipTopics fork) :
    if .pq ≤ fork then subnet = 0 else subnet < config.ATTESTATION_SUBNET_COUNT := by
  unfold Config.gossipTopics at member
  by_cases pq : .pq ≤ fork
  · simp [pq, subnetTopics, GossipTopic.gloasTopics] at member ⊢
    exact member
  · simp only [pq, ↓reduceIte] at member ⊢
    by_cases izar : .izar ≤ fork
    · simp only [izar, ↓reduceIte, subnetTopics, List.mem_append, List.mem_cons, List.mem_map,
        List.mem_range, List.mem_nil_iff, reduceCtorEq, or_false, false_or,
        GossipTopic.gloasTopics] at member
      rcases member with ⟨a, lt, same⟩ | ⟨_, _, impossible⟩
      · cases same
        exact Base.Uint64.toUInt64_lt_of_lt lt
      · exact impossible.elim
    simp only [izar, ↓reduceIte] at member
    -- Only the attestation subnets hold an attestation topic.
    simp only [subnetTopics, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
      List.mem_nil_iff, reduceCtorEq, or_false, false_or] at member
    rcases member with ((((⟨a, lt, same⟩ | other) | other) | other) | other) | other
    · cases same
      exact Base.Uint64.toUInt64_lt_of_lt lt
    all_goals simp [GossipTopic.gloasTopics] at other

/-- A fork lists an attestation subnet topic exactly when the fork has the subnet.

Before PQ, the subnet is below the subnet count, and from PQ it is the one subnet 0. -/
theorem beaconAttestation_mem_gossipTopics_iff {config : Config} {fork : Fork}
    {subnet : SubnetID} :
    .beaconAttestation subnet ∈ config.gossipTopics fork ↔
      if .pq ≤ fork then subnet = 0 else subnet < config.ATTESTATION_SUBNET_COUNT := by
  refine ⟨gossipTopics_beaconAttestation, fun below => ?_⟩
  by_cases pq : .pq ≤ fork
  · rw [ite_eq_left pq] at below
    simp [Config.gossipTopics, pq, below]
  rw [ite_eq_right pq] at below
  -- Every fork before PQ lists the attestation subnets in order, starting at zero.
  have member : .beaconAttestation subnet ∈
      subnetTopics config.ATTESTATION_SUBNET_COUNT .beaconAttestation :=
    List.mem_map.mpr ⟨subnet.toNat, List.mem_range.mpr (UInt64.lt_iff_toNat_lt.mp below),
      by simp⟩
  by_cases izar : .izar ≤ fork <;> simp [Config.gossipTopics, pq, izar, member]

/-- **Izar drops the aggregate, exit and light client topics that Heze lists.**

It keeps the attestation subnets, which PQ narrows to one.

So from Izar the topics are no longer those of Fulu and Gloas (`gossipTopics_gloas`). -/
theorem gossipTopics_izar_mainnet :
    .beaconAggregateAndProof ∈ Config.mainnet.gossipTopics .hegota ∧
      .beaconAggregateAndProof ∉ Config.mainnet.gossipTopics .izar ∧
      .voluntaryExit ∉ Config.mainnet.gossipTopics .izar ∧
      .beaconAttestation 63 ∈ Config.mainnet.gossipTopics .izar ∧
      .lightClientFinalityUpdate ∈ Config.mainnet.gossipTopics .hegota ∧
      .lightClientFinalityUpdate ∉ Config.mainnet.gossipTopics .izar ∧
      .lightClientOptimisticUpdate ∉ Config.mainnet.gossipTopics .pq ∧
      .beaconAttestation 63 ∉ Config.mainnet.gossipTopics .pq := by
  decide

/-- From Gloas until Izar, the topics are those of Fulu, then the four topics that Gloas adds. -/
theorem gossipTopics_gloas {config : Config} {fork : Fork} (gloas : .glamsterdam ≤ fork)
    (before : fork < .izar) :
    config.gossipTopics fork = config.gossipTopics .fusaka ++ GossipTopic.gloasTopics := by
  have altair : Fork.altair ≤ fork := Nat.le_trans (by decide) gloas
  have shapella : Fork.shapella ≤ fork := Nat.le_trans (by decide) gloas
  have fusaka : Fork.fusaka ≤ fork := Nat.le_trans (by decide) gloas
  have blobs : config.blobSidecarSubnetCount fork = config.blobSidecarSubnetCount .fusaka := by
    simp (config := { decide := true }) [Config.blobSidecarSubnetCount, fusaka]
  have notPq : ¬ .pq ≤ fork := Nat.not_le.mpr (Nat.lt_trans before (by decide))
  have notIzar : ¬ .izar ≤ fork := Nat.not_le.mpr before
  simp only [Config.gossipTopics, notPq, notIzar, altair, shapella, fusaka, gloas, blobs,
    ↓reduceIte, List.append_assoc]
  simp (config := { decide := true }) [List.append_assoc]

/-- An attestation is sent on a subnet below the number of attestation subnets. -/
theorem computeSubnetForAttestation_lt {preset : Preset} {config : Config} {fork : Fork}
    {committeesPerSlot : UInt64} {slot : Slot} {committeeIndex : CommitteeIndex}
    {subnet : SubnetID}
    (computed : computeSubnetForAttestation preset config fork committeesPerSlot slot
      committeeIndex = .ok subnet) :
    if .pq ≤ fork then subnet = 0
    else subnet < config.ATTESTATION_SUBNET_COUNT := by
  unfold computeSubnetForAttestation at computed
  by_cases pq : .pq ≤ fork
  · simp only [pq, ↓reduceIte, ATTESTATION_SUBNET_COUNT_IZAR,
      show (1 : UInt64) ≠ 0 by decide, bind, Except.bind, Except.mapError,
      pure, Except.pure] at computed ⊢
    repeat' split at computed
    all_goals try (cases computed; done)
    simpa using (Except.ok.inj computed).symm
  · simp only [pq, ↓reduceIte] at computed ⊢
    by_cases zero : config.ATTESTATION_SUBNET_COUNT = 0
    · simp [zero, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at computed
    · simp only [zero, ite_false, bind, Except.bind, Except.mapError, pure, Except.pure] at computed
      repeat' split at computed
      all_goals try (cases computed; done)
      cases computed
      exact UInt64.mod_lt _ (UInt64.pos_iff_ne_zero.mpr zero)

/-- **The fork of the topic decides the subnet of a vote, not the fork at its slot.**

Mainnet has 64 attestation subnets before Izar, and one from Izar.

With `IZAR_FORK_EPOCH = 1`, slot 32 is the first slot of Izar.

A vote of committee 5 at that slot has subnet 5 on a Heze topic, and subnet 0 on an Izar topic. -/
theorem computeSubnetForAttestation_topicFork :
    let config := { Config.mainnet with IZAR_FORK_EPOCH := 1 }
    config.consensusForkAtEpoch (computeEpochAtSlot Preset.mainnet 32) = .pq ∧
      (computeSubnetForAttestation Preset.mainnet config .hegota 64 32 5).toOption = some 5 ∧
      (computeSubnetForAttestation Preset.mainnet config .pq 64 32 5).toOption = some 0 := by
  decide

/-- A blob sidecar is sent on a subnet below the number of blob subnets of its fork. -/
theorem computeSubnetForBlobSidecar_lt {config : Config} {fork : Fork} {blobIndex : BlobIndex}
    {subnet : SubnetID}
    (computed : computeSubnetForBlobSidecar config fork blobIndex = .ok subnet) :
    subnet < config.blobSidecarSubnetCount fork := by
  unfold computeSubnetForBlobSidecar at computed
  by_cases zero : config.blobSidecarSubnetCount fork = 0
  · simp [zero, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at computed
  · simp only [zero, ite_false, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at computed
    subst computed
    exact UInt64.mod_lt _ (UInt64.pos_iff_ne_zero.mpr zero)

/-- A data column sidecar is sent on a subnet below the number of column subnets. -/
theorem computeSubnetForDataColumnSidecar_lt {config : Config} {columnIndex : UInt64}
    {subnet : SubnetID}
    (computed : computeSubnetForDataColumnSidecar config columnIndex = .ok subnet) :
    subnet < config.DATA_COLUMN_SIDECAR_SUBNET_COUNT := by
  unfold computeSubnetForDataColumnSidecar at computed
  by_cases zero : config.DATA_COLUMN_SIDECAR_SUBNET_COUNT = 0
  · simp [zero, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at computed
  · simp only [zero, ite_false, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at computed
    subst computed
    exact UInt64.mod_lt _ (UInt64.pos_iff_ne_zero.mpr zero)

/-- The shuffle of the preset places every index below a count of at most `2^40` below it.

The preset must have at most 256 rounds.

Each bucket of 256 positions has a four-byte number, and each round a one-byte number.

The Phase 0 beacon chain specification encodes them so, §Helpers, Misc. -/
theorem computeShuffledIndex_bounded (preset : Preset)
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256) :
    ∀ i n (seed : Bytes32), i < n → n.toNat ≤ 2 ^ 40 → ∃ p,
      computeShuffledIndex preset i n seed = .ok p ∧ p < n := by
  intro i n seed lt fits
  refine ⟨_, computeShuffledIndex_eq lt (.inr fits) rounds, ?_⟩
  have bound := Shuffle.shuffledIndex_lt (rounds := preset.SHUFFLE_ROUND_COUNT.toNat)
    (seed := seed) (UInt64.lt_iff_toNat_lt.mp lt)
  exact Base.Uint64.toUInt64_lt_of_lt bound

/-- A node gets the subnets per node, each below the number of attestation subnets.

From PQ there is one attestation subnet, and `SUBNETS_PER_NODE_IZAR` subnets per node. -/
theorem computeSubscribedSubnets_ok {preset : Preset} {config : Config}
    {nodeId : NodeID} {epoch : Epoch}
    -- The count of attestation subnets is positive.
    (count : (if .pq ≤ config.consensusForkAtEpoch epoch then 1
      else config.ATTESTATION_SUBNET_COUNT) ≠ 0)
    -- The count of epochs in a subscription period is positive.
    (epochs : config.EPOCHS_PER_SUBNET_SUBSCRIPTION ≠ 0)
    -- The prefix has at most 40 bits: `ceil(log2 n)` for the `n` subnets, plus the extra bits.
    (bits : Serialization.Ssz.depthFor
      (if .pq ≤ config.consensusForkAtEpoch epoch then 1
        else config.ATTESTATION_SUBNET_COUNT).toNat +
      config.ATTESTATION_SUBNET_EXTRA_BITS.toNat ≤ 40)
    -- The epoch plus one subscription period is at most 2^64.
    (period : epoch.toNat + config.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat ≤ 2 ^ 64)
    -- The count of subnets per node is at most 2^63.
    (perNode : (if .pq ≤ config.consensusForkAtEpoch epoch then config.SUBNETS_PER_NODE_IZAR
      else config.SUBNETS_PER_NODE).toNat ≤ 2 ^ 63)
    -- The shuffle has at most 256 rounds.
    --
    -- Each round number is one byte: Phase 0 beacon chain specification, §Helpers, Misc.
    (rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256) :
    -- The computation succeeds with a list `subnets`.
    ∃ subnets, computeSubscribedSubnets preset config nodeId epoch = .ok subnets ∧
      -- The list holds one subnet for each of the subnets per node.
      subnets.length = (if .pq ≤ config.consensusForkAtEpoch epoch then config.SUBNETS_PER_NODE_IZAR
        else config.SUBNETS_PER_NODE).toNat ∧
      -- Each subnet is less than the count of attestation subnets.
      ∀ subnet ∈ subnets,
        if .pq ≤ config.consensusForkAtEpoch epoch then subnet = 0
        else subnet < config.ATTESTATION_SUBNET_COUNT := by
  let base := config.toSubnetParameters
  let params := if .pq ≤ config.consensusForkAtEpoch epoch then
      { base with
        ATTESTATION_SUBNET_COUNT := ATTESTATION_SUBNET_COUNT_IZAR
        SUBNETS_PER_NODE := config.SUBNETS_PER_NODE_IZAR }
    else base
  have countEq : params.ATTESTATION_SUBNET_COUNT =
      (if .pq ≤ config.consensusForkAtEpoch epoch then 1 else config.ATTESTATION_SUBNET_COUNT) := by
    dsimp [params]; split <;> rfl
  have extras : params.ATTESTATION_SUBNET_EXTRA_BITS = config.ATTESTATION_SUBNET_EXTRA_BITS := by
    dsimp [params]; split <;> rfl
  have epochsEq :
      params.EPOCHS_PER_SUBNET_SUBSCRIPTION = config.EPOCHS_PER_SUBNET_SUBSCRIPTION := by
    dsimp [params]; split <;> rfl
  have perNodeEq : params.SUBNETS_PER_NODE =
      (if .pq ≤ config.consensusForkAtEpoch epoch then config.SUBNETS_PER_NODE_IZAR
        else config.SUBNETS_PER_NODE) := by
    dsimp [params]; split <;> rfl
  obtain ⟨subnets, chosen⟩ := Networking.Proofs.Gossip.Subnet.computeSubscribedSubnets_exists
    (config := params) (nodeId := nodeId) (epoch := epoch)
    (countEq ▸ count) (epochsEq ▸ epochs) (by rw [countEq, extras]; omega) (epochsEq ▸ period)
    (fun i n seed lt fits => computeShuffledIndex_bounded preset rounds i n seed lt
      (Nat.le_trans fits (Nat.pow_le_pow_right (by decide) (by rwa [countEq, extras]))))
    (perNodeEq ▸ perNode)
  obtain ⟨len, bounded⟩ := Networking.Proofs.Gossip.Subnet.computeSubscribedSubnets_ok chosen
  refine ⟨subnets, chosen, perNodeEq ▸ len, fun subnet mem => ?_⟩
  have bound := bounded subnet mem
  rw [countEq] at bound
  split <;> rename_i pq <;> simp only [pq, ↓reduceIte] at bound
  · have small := UInt64.lt_iff_toNat_lt.mp bound
    change subnet.toNat < 1 at small
    exact UInt64.toNat_inj.mp (show subnet.toNat = 0 by omega)
  · exact bound

/-- From PQ one subscription gives the one subnet, once, not once for each of two.

On mainnet before PQ a node has two subscriptions, and from PQ `SUBNETS_PER_NODE_IZAR` is 1.

Here PQ starts at epoch 0, and the epoch leaves room for one subscription period. -/
theorem computeSubscribedSubnets_mainnet_pq {nodeId : NodeID} {epoch : Epoch}
    (period : epoch.toNat + Config.mainnet.EPOCHS_PER_SUBNET_SUBSCRIPTION.toNat ≤ 2 ^ 64) :
    Config.mainnet.SUBNETS_PER_NODE = 2 ∧
    computeSubscribedSubnets Preset.mainnet { Config.mainnet with IZAR_FORK_EPOCH := 0 } nodeId
      epoch = .ok [0] := by
  refine ⟨rfl, ?_⟩
  let config : Config := { Config.mainnet with IZAR_FORK_EPOCH := 0 }
  have pq : .pq ≤ config.consensusForkAtEpoch epoch := by
    simp [Config.consensusForkAtEpoch, config]; decide
  have extra : config.ATTESTATION_SUBNET_EXTRA_BITS.toNat = 0 := rfl
  have one : config.SUBNETS_PER_NODE_IZAR.toNat = 1 := rfl
  have depth : Serialization.Ssz.depthFor (UInt64.toNat 1) = 0 :=
    Nat.le_zero.mp (Serialization.Ssz.depthFor_le_of_le_two_pow
      (by rw [show UInt64.toNat 1 = 1 from rfl]))
  obtain ⟨subnets, ok, length, zero⟩ := computeSubscribedSubnets_ok (preset := Preset.mainnet)
    (config := config) (nodeId := nodeId) (epoch := epoch)
    (by simp only [pq, ↓reduceIte]; decide)
    (by show Config.mainnet.EPOCHS_PER_SUBNET_SUBSCRIPTION ≠ 0; decide)
    (by simp only [pq, ↓reduceIte, extra, depth]; decide) period
    (by simp only [pq, ↓reduceIte, one]; decide) (by decide)
  simp only [pq, ↓reduceIte] at length zero
  rw [one] at length
  match subnets, length, zero with
  | [subnet], _, zero => rw [ok, zero subnet (List.mem_singleton_self _)]
  | [], length, _ => simp at length
  | _ :: _ :: _, length, _ => simp at length

/-- A topic with a subnet is named by its base name and the subnet. -/
theorem name_of_mem_subnetBases {base : String}
    {topic : Networking.Gossip.SubnetID → GossipTopic}
    (member : (base, topic) ∈ GossipTopic.subnetBases) (subnet : Networking.Gossip.SubnetID) :
    (topic subnet).name = Networking.Gossip.subnetTopicName base subnet := by
  simp only [GossipTopic.subnetBases, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
    or_false] at member
  rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- The name of a base and a subnet reads back as the topic of that subnet. -/
theorem ofName?_of_mem_subnetBases {base : String}
    {topic : Networking.Gossip.SubnetID → GossipTopic}
    (member : (base, topic) ∈ GossipTopic.subnetBases) (subnet : Networking.Gossip.SubnetID) :
    GossipTopic.ofName? (Networking.Gossip.subnetTopicName base subnet) = some (topic subnet) := by
  rw [← name_of_mem_subnetBases member, ofName?_name]

end EthLib.Consensus.Proofs.Gossip.Topics
