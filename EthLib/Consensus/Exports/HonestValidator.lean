module

public import EthLib.Consensus.Exports.Transition
public import EthLib.Consensus.HonestValidator

/-!
# `Exports.HonestValidator`

C-ABI exports of the duties of an honest validator.

They take a state as SSZ bytes, and accept forks up to Heze; the export that signs accepts PQ too.

One export finds the committee assignment of a validator, and one whether it proposes.

Two find its sync committee assignment and its sync committee subnets, from Altair.

Two find the slot of its payload timeliness committee and the slots it will propose, from Gloas.

One export signs the object of a duty, named as the duty.

Before Izar it signs with a BLS secret key of 32 big-endian bytes.

From Izar it signs with leanXMSS, with the 32-byte seed of a key, at a leaf index.

The configuration of a name holds, with the replacements that a `dict` gives.

The exports take the tuple of their arguments as typed Python values.

An input that does not decode, an unknown name or an unknown duty has code 0.
-/

public section

namespace EthLib.Consensus.Exports

open Lean Base Serialization.Ssz Cryptography.Bls
open EthLib.Exports (ExportError Result PyValue UnreadArgument pyExport rejectArgument
  toResult)

/-- A failed duty reaches Python with its code and its printed error. -/
instance : ExportError ValidatorDutyError where
  code := ValidatorDutyError.code
  message := toString

/-- The proof that a fork has sync committees, Altair to Izar, or code 0. -/
def altairOf (fork : Fork) : Result (PLift (.altair ≤ fork ∧ fork < .izar)) :=
  if altair : .altair ≤ fork ∧ fork < .izar then return ⟨altair⟩
  else rejectArgument none s!"no sync committee at {fork.name}"

/-- The proof that a fork is at least Gloas, or code 0. -/
def gloasOf (fork : Fork) : Result (PLift (.glamsterdam ≤ fork)) :=
  if gloas : .glamsterdam ≤ fork then return ⟨gloas⟩
  else rejectArgument none s!"no payload timeliness committee at {fork.name}"

/-- The committee assignment of a validator in an epoch, if it has one. -/
def getCommitteeAssignmentOf
    (args : String × String × ByteArray × Option PyValue × UInt64 × UInt64) :
    Result (Option (List UInt64 × UInt64 × UInt64)) := do
  let (name, fork, state, replacements, epoch, validatorIndex) := args
  let (preset, fork) ← transitionPresetAndFork name.toUTF8 fork.toUTF8
  let _ ← configWithValue name replacements
  let state ← decodeInput (BeaconState preset fork) state
  let assignment ← toResult none (getCommitteeAssignment state epoch validatorIndex)
  return assignment.map fun assigned =>
    (assigned.committee.toList, assigned.committeeIndex, assigned.slot)

/-- The committee assignment of a validator in an epoch, if it has one.

The preset, the configuration and the fork are named by `str`.

It is `None` without an assignment, or the tuple of the committee, its index and its slot. -/
@[export eth_consensus_get_committee_assignment]
def getCommitteeAssignmentExport (args : PyValue) : Result PyValue :=
  pyExport getCommitteeAssignmentOf args

/-- Whether a validator proposes the block of the slot of a state. -/
def isProposerOf (args : String × String × ByteArray × Option PyValue × UInt64) : Result Bool := do
  let (name, fork, state, replacements, validatorIndex) := args
  let (preset, fork) ← transitionPresetAndFork name.toUTF8 fork.toUTF8
  let _ ← configWithValue name replacements
  let state ← decodeInput (BeaconState preset fork) state
  toResult none (isProposer state validatorIndex)

/-- Whether a validator proposes the block of the slot of a state.

The preset, the configuration and the fork are named by `str`. -/
@[export eth_consensus_is_proposer]
def isProposerExport (args : PyValue) : Result PyValue := pyExport isProposerOf args

/-- From Altair: whether a validator serves on the sync committee of the period of an epoch. -/
def isAssignedToSyncCommitteeOf
    (args : String × String × ByteArray × Option PyValue × UInt64 × UInt64) :
    Result Bool := do
  let (name, fork, state, replacements, epoch, validatorIndex) := args
  let (preset, fork) ← transitionPresetAndFork name.toUTF8 fork.toUTF8
  let _ ← configWithValue name replacements
  let ⟨altair⟩ ← altairOf fork
  let state ← decodeInput (BeaconState preset fork) state
  toResult none (isAssignedToSyncCommittee state altair epoch validatorIndex)

/-- From Altair: whether a validator serves on the sync committee of the period of an epoch.

The preset, the configuration and the fork are named by `str`. -/
@[export eth_consensus_is_assigned_to_sync_committee]
def isAssignedToSyncCommitteeExport (args : PyValue) : Result PyValue :=
  pyExport isAssignedToSyncCommitteeOf args

/-- From Altair: the sync committee subnets of a validator for its messages of a slot, as a list.
-/
def computeSubnetsForSyncCommitteeOf
    (args : String × String × ByteArray × Option PyValue × UInt64 × UInt64) :
    Result (List UInt64) := do
  let (name, fork, state, replacements, slot, validatorIndex) := args
  let (preset, fork) ← transitionPresetAndFork name.toUTF8 fork.toUTF8
  let _ ← configWithValue name replacements
  let ⟨altair⟩ ← altairOf fork
  let state ← decodeInput (BeaconState preset fork) state
  toResult none (computeSubnetsForSyncCommittee state altair.1 slot validatorIndex)

/-- From Altair: the sync committee subnets of a validator for its messages of a slot, as a list.

The preset, the configuration and the fork are named by `str`. -/
@[export eth_consensus_compute_subnets_for_sync_committee]
def computeSubnetsForSyncCommitteeExport (args : PyValue) : Result PyValue :=
  pyExport computeSubnetsForSyncCommitteeOf args

/-- Before Izar: the BLS signature of the object of a duty, by a 32-byte big-endian secret key. -/
def blsDutySignatureOf {preset : Preset} {fork : Fork} (config : Config)
    (state : BeaconState preset fork) (duty : String) (object secretKey : ByteArray) :
    Result ByteArray := do
  let key ← toResult none ((Signatures.SecretKey.fromBytes secretKey).mapError fun _ =>
    UnreadArgument.mk "the secret key is not a nonzero scalar below the group order")
  let signature ← match duty with
    | "randao" => do
      toResult none
        (getEpochSignature config state (← decodeInput (BeaconBlock preset fork) object) key)
    | "block" => do
      toResult none
        (getBlockSignature config state (← decodeInput (BeaconBlock preset fork) object) key)
    | "attestation" => do
      toResult none
        (getAttestationSignature config state (← decodeInput AttestationData object) key)
    | "slot" => do
      toResult none (getSlotSignature config state (← decodeInput UInt64 object) key)
    | "aggregate_and_proof" => do
      toResult none (getAggregateAndProofSignature config state
        (← decodeInput (AggregateAndProof preset fork) object) key)
    | "sync_committee_message" => do
      let ⟨_⟩ ← altairOf fork
      let message ← toResult none (getSyncCommitteeMessage config state
        (← decodeInput Root object) 0 key)
      pure message.signature
    | "sync_committee_selection_proof" => do
      let ⟨_⟩ ← altairOf fork
      let data ← decodeInput SyncAggregatorSelectionData object
      toResult none
        (getSyncCommitteeSelectionProof config state data.slot data.subcommitteeIndex key)
    | "contribution_and_proof" => do
      let ⟨_⟩ ← altairOf fork
      toResult none (getContributionAndProofSignature config state
        (← decodeInput (ContributionAndProof preset) object) key)
    | "payload_attestation_message" => do
      let ⟨_⟩ ← gloasOf fork
      toResult none (getPayloadAttestationMessageSignature config state
        (← decodeInput (PayloadAttestationMessage fork) object) key)
    | "proposer_preferences" => do
      toResult none (getProposerPreferencesSignature config state
        (← decodeInput ProposerPreferences object) key)
    | other => rejectArgument none s!"unknown duty {other}"
  return bytesOfVector signature

/-- From Izar: the leanXMSS signature of a duty's object, by the key of a 32-byte seed at a leaf.

The key's leaves are every leaf, or the range that `keyLeaves` gives for a pruned key. -/
def xmssDutySignatureOf {preset : Preset} {fork : Fork} (config : Config)
    (state : BeaconState preset fork) (izar : .izar ≤ fork) (duty : String)
    (object seed : ByteArray)
    (leafIndex : Option UInt64) (keyLeaves : Option (UInt64 × UInt64)) : Result ByteArray := do
  let privkey ← toResult none ((exactBytes 32 seed id).mapError fun size =>
    UnreadArgument.mk s!"the XMSS seed has {size} bytes, not 32")
  let some leafIndex := leafIndex | rejectArgument none "from Izar a duty signs at a leaf index"
  -- The specification's key covers every leaf; a pruned key covers its range.
  let leaves ← match keyLeaves with
    | none => pure Cryptography.Xmss.SingleTree.KeyLeaves.all
    | some (first, last) =>
      if first.toNat < 2 ^ 32 ∧ last.toNat < 2 ^ 32 then
        if ordered : first.toUInt32 ≤ last.toUInt32 then
          pure ⟨first.toUInt32, last.toUInt32, ordered⟩
        else rejectArgument none s!"the key leaves {first} to {last} are out of order"
      else rejectArgument none s!"the key leaves {first} to {last} pass 2^32 - 1"
  let signature ← match duty with
    | "block" => do
      toResult none (getBlockXmssSignature config state izar
        (← decodeInput (BeaconBlock preset fork) object) leaves privkey leafIndex)
    | "attestation" => do
      toResult none (getAttestationXmssSignature config state izar
        (← decodeInput AttestationData object) leaves privkey leafIndex)
    | "payload_attestation_message" => do
      toResult none (getPayloadAttestationMessageXmssSignature config state izar
        (← decodeInput (PayloadAttestationMessage fork) object) leaves privkey leafIndex)
    | "proposer_preferences" => do
      toResult none (getProposerPreferencesXmssSignature config state
        (← decodeInput ProposerPreferences object) leaves privkey leafIndex)
    -- Izar removes aggregation and sync committees, and its RANDAO reveal is a VRF proof.
    | other => rejectArgument none s!"no duty {other} signs with leanXMSS at {fork.name}"
  return bytesOfVector signature

/-- The signature of the object of a duty: BLS before PQ, leanXMSS from Izar. -/
def getValidatorSignatureOf
    (args : String × String × ByteArray × Option PyValue × String × ByteArray × ByteArray ×
      Option UInt64 × Option (UInt64 × UInt64)) :
    Result ByteArray := do
  let (name, fork, state, replacements, duty, object, secretKey, leafIndex, keyLeaves) := args
  let preset ← presetOf (← nameOf name.toUTF8)
  let fork ← consensusForkUpTo .pq fork.toUTF8
  let config ← configWithValue name replacements
  let state ← decodeInput (BeaconState preset fork) state
  if izar : .izar ≤ fork then
    xmssDutySignatureOf config state izar duty object secretKey leafIndex keyLeaves
  else
    -- A BLS signature has no leaf.
    if leafIndex.isSome || keyLeaves.isSome then
      rejectArgument none s!"a leaf index and key leaves sign only from Izar, not at {fork.name}"
    blsDutySignatureOf config state duty object secretKey

/-- The signature of the object of a duty.

The preset, the configuration, the fork and the duty are named by `str`.

Before Izar the key is a BLS secret key of 32 big-endian bytes.

Before Izar the leaf index and the key leaves are `None`.

From Izar the key is the 32-byte seed of a leanXMSS key, and the leaf index is required.

The key leaves are `None` for the specification's key over every leaf.

Otherwise they are the first and the last leaf of a pruned key, such as a consensus test key.

Signing with the specification's key builds its whole tree, which hashes `2^32` one-time keys.

With `None`, each call builds that whole tree again, which is impractical for any duty.

A caller passes a pruned range instead, such as the leaves 0 to 1,023 of the test keys.

A pruned range derives another public key than the specification's key of the same seed.

The signer records no leaf, and the range check is not a check of spent leaves.

The same seed, range and leaf index can sign a second message, and verification does not prevent it.

That exposes the leaf, so leaf management is the caller's responsibility:

- reserve each leaf atomically and durably before releasing a signature;
- keep that reservation across all duties, concurrent calls, restarts and migrations;
- rotate the key once its leaves are exhausted.

The validator guide gives this rule in `get_next_xmss_leaf_index` and "Protection best practices".

EthLib adds two pieces of advice, which are not in the guide:

- leave leaf 0 to the proof of possession of a registered key;
- never share a key between a validator and a builder.

The object comes as SSZ bytes, by duty:

- `randao` and `block`: a block.
- `attestation`: attestation data.
- `slot`: a slot.
- `aggregate_and_proof`: an aggregate and proof.
- `sync_committee_message`: a block root.
- `sync_committee_selection_proof`: sync aggregator selection data.
- `contribution_and_proof`: a contribution and proof.
- `payload_attestation_message`: a payload attestation message, whose data is signed.
- `proposer_preferences`: the preferences of a proposer.

The three duties of the sync committee need Altair; before it they have code 0.

The payload attestation message needs Gloas; before it, it has code 0.

From Izar the duties other than four have code 0.

The four are `block`, `attestation`, `payload_attestation_message` and `proposer_preferences`.

The preferences of a proposer take a state of any fork.

Their domain reads only the root of the genesis validators of the state.

So a state of the epoch before Gloas can sign them for the first epoch of Gloas. -/
@[export eth_consensus_get_validator_signature]
def getValidatorSignatureExport (args : PyValue) : Result PyValue :=
  pyExport getValidatorSignatureOf args

/-- From Gloas: the slot of an epoch whose payload timeliness committee holds a validator. -/
def getPtcAssignmentOf
    (args : String × String × ByteArray × Option PyValue × UInt64 × UInt64) :
    Result (Option UInt64) := do
  let (name, fork, state, replacements, epoch, validatorIndex) := args
  let (preset, fork) ← transitionPresetAndFork name.toUTF8 fork.toUTF8
  let config ← configWithValue name replacements
  let ⟨gloas⟩ ← gloasOf fork
  let state ← decodeInput (BeaconState preset fork) state
  toResult none (getPtcAssignment config state gloas epoch validatorIndex)

/-- From Gloas: the slot of an epoch whose payload timeliness committee holds a validator.

The preset, the configuration and the fork are named by `str`.

It is `None` without an assignment, or the slot. -/
@[export eth_consensus_get_ptc_assignment]
def getPtcAssignmentExport (args : PyValue) : Result PyValue := pyExport getPtcAssignmentOf args

/-- From Gloas: the slots after the slot of a state that a validator proposes, as a list. -/
def getUpcomingProposalSlotsOf
    (args : String × String × ByteArray × Option PyValue × UInt64) :
    Result (List UInt64) := do
  let (name, fork, state, replacements, validatorIndex) := args
  let (preset, fork) ← transitionPresetAndFork name.toUTF8 fork.toUTF8
  let _ ← configWithValue name replacements
  let ⟨gloas⟩ ← gloasOf fork
  let state ← decodeInput (BeaconState preset fork) state
  toResult none (getUpcomingProposalSlots state gloas validatorIndex)

/-- From Gloas: the slots after the slot of a state that a validator proposes, as a list.

The preset, the configuration and the fork are named by `str`. -/
@[export eth_consensus_get_upcoming_proposal_slots]
def getUpcomingProposalSlotsExport (args : PyValue) : Result PyValue :=
  pyExport getUpcomingProposalSlotsOf args

end EthLib.Consensus.Exports
