module

public import EthLib.Consensus.Containers.Bid
public import EthLib.Consensus.DataAvailability.Blob
public import EthLib.Consensus.DataAvailability.Column
public import EthLib.Consensus.Containers.Block
public import EthLib.Consensus.Containers.PayloadAttestation
public import EthLib.Consensus.Containers.ProposerPreferences
public import EthLib.Consensus.Gossip.Topics
public import EthLib.Consensus.LightClient.Containers
public import EthLib.Networking.ReqResp.Bounds

/-!
# `Consensus.Gossip.Bounds`

The SSZ type of the message of each gossip topic, and the bound on the length of its payload.

The fork is that of the fork digest of the topic.

A topic that the configuration does not list at the fork has no type.

- Blocks, aggregates, attester slashings and light client updates take their type at the fork.
- An attestation subnet carries an `Attestation` before Electra, a `SingleAttestation` from it.
- Data column sidecars, bids and payload envelopes take their type at the fork.
- Every other topic carries one type at every fork that has it.

A gossip payload has no smallest length, so only a largest length bounds it.

From Gloas, the networking specification sets a size limit on the data column sidecar topics.

It follows from the largest blob limit, which caps a column far below the limits of its types.

The types of the other topics bound their messages, since every list of a message has a limit.

The bound is the largest size of the type, or the size limit of the topic if that is lower.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

/-- The SSZ type of the message of a topic, whatever the fork lists. -/
def GossipTopic.messageDesc (preset : Preset) (fork : Fork) : GossipTopic → Desc
  | .beaconBlock => SszType.desc (SignedBeaconBlock preset fork)
  | .beaconAggregateAndProof => SszType.desc (SignedAggregateAndProof preset fork)
  -- From PQ a subnet vote carries one XMSS signature (pq/beacon-chain.md, `SingleAttestation`).
  | .beaconAttestation _ =>
    if .pq ≤ fork then SszType.desc SingleAttestationPq
    else if .pectra ≤ fork then SszType.desc SingleAttestation
    else SszType.desc (Attestation preset fork)
  | .voluntaryExit => SszType.desc SignedVoluntaryExit
  | .proposerSlashing => SszType.desc (ProposerSlashing fork)
  | .attesterSlashing => SszType.desc (AttesterSlashing preset fork)
  | .syncCommitteeContributionAndProof => SszType.desc (SignedContributionAndProof preset)
  | .syncCommittee _ => SszType.desc SyncCommitteeMessage
  | .lightClientFinalityUpdate => SszType.desc (LightClientFinalityUpdate preset fork)
  | .lightClientOptimisticUpdate => SszType.desc (LightClientOptimisticUpdate preset fork)
  | .blsToExecutionChange => SszType.desc SignedBLSToExecutionChange
  | .blobSidecar _ => SszType.desc (BlobSidecar preset)
  | .dataColumnSidecar _ => SszType.desc (DataColumnSidecar preset fork)
  | .executionPayloadBid => SszType.desc (SignedExecutionPayloadBid preset fork)
  | .executionPayload => SszType.desc (SignedExecutionPayloadEnvelope preset fork)
  | .payloadAttestationMessage => SszType.desc (PayloadAttestationMessage fork)
  | .proposerPreferences => SszType.desc (SignedProposerPreferences fork)

/-- The SSZ type of the message of a topic at a fork, if the fork lists the topic. -/
def topicDesc (preset : Preset) (config : Config) (fork : Fork) (topic : GossipTopic) :
    Option Desc :=
  if topic ∈ config.gossipTopics fork then some (topic.messageDesc preset fork) else none

/-- The size limit that the networking specification sets on the message of a topic at a fork.

Only data column sidecars have one, from Gloas, as spec [43baf66f3] keeps.

The limit follows from the largest blob limit of the configuration.

[43baf66f3]: https://github.com/ethlabs-org/consensus-specs/blob/43baf66f35721c603706efe226dca56092f65ce4/specs/gloas/p2p-interface.md#new-compute_max_data_column_sidecar_size
-/
def GossipTopic.sizeLimit (preset : Preset) (config : Config) (fork : Fork) :
    GossipTopic → Option UInt64
  | .dataColumnSidecar _ =>
    if .glamsterdam ≤ fork then some (computeMaxDataColumnSidecarSize preset config) else none
  | _ => none

/-- The bound on the payload length of a topic at a fork, if the fork lists the topic.

It is the largest payload length of the type, held to the size limit of the topic if it has one. -/
def topicBound (preset : Preset) (config : Config) (fork : Fork) (topic : GossipTopic) :
    Option UInt64 :=
  (topicDesc preset config fork topic).map fun shape =>
    match topic.sizeLimit preset config fork with
    | some limit => min (Networking.ReqResp.payloadBounds config.MAX_PAYLOAD_SIZE shape).2 limit
    | none => (Networking.ReqResp.payloadBounds config.MAX_PAYLOAD_SIZE shape).2

end EthLib.Consensus
