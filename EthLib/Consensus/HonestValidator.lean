module

public import EthLib.Consensus.Containers.Attestation
public import EthLib.Consensus.Containers.SyncCommittee
public import EthLib.Consensus.Gossip.ProposerPreferences
public import EthLib.Consensus.Gossip.SyncCommittee
public import EthLib.Consensus.Mutators
public import EthLib.Consensus.PayloadTimeliness
public import EthLib.Cryptography.Bls.Signatures

/-!
# `Consensus.HonestValidator`

The duties of an honest validator.

They are what it computes to propose, attest, aggregate and serve on a sync committee.

A validator finds its committee for an epoch, and whether it proposes a block.

From Altair, it finds whether it serves on a sync committee, and on which subnets.

From Gloas, it finds the slot of its payload timeliness committee, and the slots it will propose.

Before Izar each message it sends carries its BLS signature of the message's signing root.

From Izar four messages carry its leanXMSS signature instead, made with `xmssSign`.

They are the block, the attestation, the payload attestation message and the preferences.

The validator chooses the leaf of each signature.

The root joins the root of the message with a domain of a kind of message, a fork and a chain.

Each kind of message has its own domain type, so two kinds are signed under different domains.

Each duty signs one object at one epoch:

- The RANDAO reveal signs the epoch of the block, at that epoch.
- A block is signed at the epoch of its slot.
- Attestation data is signed at its target epoch.
- A selection proof signs a slot, at the epoch of the slot.
- An aggregate and proof is signed at the epoch of the aggregate's slot.
- A sync committee message signs a block root, at the current epoch.
- A sync selection proof signs selection data, at the epoch of its slot.
- A contribution and proof is signed at the epoch of its slot.
- From Gloas, the data of a payload attestation message is signed at the epoch of its slot.
- From Gloas, the preferences of a proposer are signed at the fork version of their slot's epoch.

The later forks, up to Heze, change none of these duties and only add others.

Gloas adds the payload timeliness duties and the preferences of proposers.

Izar signs the same objects under the same domains with leanXMSS.

It appends four zero bytes to the signing root.

The steps that read the network or the execution layer are not specified here.

The choice of a head is one of them.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls Serialization.Ssz

variable {preset : Preset} {fork : Base.Fork}

/-- Why a duty of a validator has no result. -/
inductive ValidatorDutyError where
  /-- A state accessor fails. -/
  | accessor (error : AccessorError)
  /-- A root cannot be computed. -/
  | ssz (error : Err)
  /-- The BLS signature fails. -/
  | bls (error : BlsError)
  /-- A 64-bit operation has no result. -/
  | arith (error : ArithError)
  /-- An assignment is asked for an epoch after the last one whose committees are known. -/
  | epochTooFar (epoch lastEpoch : Epoch)
  /-- A sync committee is asked for a period other than the current or the next. -/
  | periodOutOfRange (period currentPeriod : UInt64)
  /-- A step of the fork choice fails. -/
  | forkChoice (error : ForkChoiceError)
  /-- A validator holds no seat in the committee or the subcommittee of its message. -/
  | notInCommittee (validatorIndex : ValidatorIndex)
  /-- No message matches the one to aggregate.

  The error gives the slot and the block root of the message to aggregate.

  A message at that slot and root may still differ from it in another field. -/
  | noMessages (slot : Slot) (beaconBlockRoot : Root)
  /-- The bits of a committee exceed the limit of an attestation. -/
  | tooManyBits (count limit : Nat)
  /-- The bits of an attestation do not have one bit for each member of its committee. -/
  | bitsLength (count expected : Nat)
  /-- A committee or a subcommittee index is not below the number of them. -/
  | indexOutOfRange (index limit : UInt64)
  /-- From Gloas, a vote on a block of an earlier slot is given no empty or full payload status.

  The error gives the slot of the vote, then the slot of the head block. -/
  | pendingPayloadStatus (slot headSlot : Slot)
  /-- The aggregate signature is the point at infinity, so the aggregate is not broadcast. -/
  | aggregateAtInfinity
  /-- From Izar the message needs a leanXMSS signature, which a BLS key does not make. -/
  | noXmssSigner
  /-- From Izar the leanXMSS signer gives no signature. -/
  | xmss (error : XmssSignError)

/-- The code of an error at the C boundary, one for each constructor.

The code 15 is retired, and no constructor takes it again. -/
def ValidatorDutyError.code : ValidatorDutyError → UInt32
  | .accessor _ => 1
  | .ssz _ => 2
  | .bls _ => 3
  | .arith _ => 4
  | .epochTooFar .. => 5
  | .periodOutOfRange .. => 6
  | .forkChoice _ => 7
  | .notInCommittee _ => 8
  | .noMessages .. => 9
  | .tooManyBits .. => 10
  | .bitsLength .. => 11
  | .indexOutOfRange .. => 12
  | .pendingPayloadStatus .. => 13
  | .aggregateAtInfinity => 14
  | .noXmssSigner => 15
  | .xmss _ => 16

/-- The message of an error, with the values that its check compared. -/
instance : ToString ValidatorDutyError where
  toString
    | .accessor error => s!"a state accessor fails: {reprStr error}"
    | .ssz error => s!"a root cannot be computed: {reprStr error}"
    | .bls error => s!"BLS: {error.message}"
    | .arith error => s!"arithmetic: {reprStr error}"
    | .epochTooFar epoch lastEpoch =>
      s!"epoch {epoch} is after {lastEpoch}, the last epoch whose committees are known"
    | .periodOutOfRange period currentPeriod =>
      s!"sync committee period {period} is neither the current period {currentPeriod} " ++
        "nor the next"
    | .forkChoice error => s!"fork choice: {error}"
    | .notInCommittee index => s!"validator {index} has no seat in the committee of its message"
    | .noMessages slot root =>
      s!"no message matches the one to aggregate, at slot {slot} for block " ++
        hexString root.toList
    | .tooManyBits count limit => s!"{count} committee bits exceed the limit {limit}"
    | .bitsLength count expected =>
      s!"{count} aggregation bits, expected one for each of {expected} members"
    | .indexOutOfRange index limit => s!"index {index} is not below {limit}"
    | .pendingPayloadStatus slot headSlot =>
      s!"the head block at slot {headSlot}, not the slot {slot} of the vote, " ++
        "has a pending payload status"
    | .aggregateAtInfinity => "the aggregate signature is the point at infinity"
    | .noXmssSigner => "no XMSS signer: from Izar the message needs a leanXMSS signature"
    | .xmss error => s!"XMSS: {reprStr error}"

/-! ## Assignments -/

/-- The committee of a validator in an epoch, with the index and the slot of the committee. -/
structure CommitteeAssignment where
  /-- The validators of the committee, in order. -/
  committee : Array ValidatorIndex
  /-- The index of the committee in its slot. -/
  committeeIndex : CommitteeIndex
  /-- The slot of the committee. -/
  slot : Slot
  deriving DecidableEq, Repr

/-- The first committee of some slots and indices that holds a validator.

It comes with its index and its slot.

The committees are cut from the given active validators and shuffle.

Each committee is cut with the given count of committees per slot.

A caller computes the shuffle and the count once, for all the committees of an epoch. -/
def findCommitteeOf (preset : Preset) (validatorIndex : ValidatorIndex) (perSlot : UInt64)
    (active : Array ValidatorIndex) (shuffled : Array UInt64) :
    List (Slot × CommitteeIndex) → Except ValidatorDutyError (Option CommitteeAssignment)
  -- No listed committee holds the validator.
  | [] => return none
  | (slot, index) :: rest => do
    -- The committee of the index at the slot, cut from the shuffle with the count per slot.
    let committee ← (beaconCommitteeOf preset slot index perSlot active shuffled).mapError .accessor
    -- The first committee that holds the validator gives the answer, with its index and slot.
    if validatorIndex ∈ committee then return some { committee, committeeIndex := index, slot }
    -- Otherwise the search goes on with the rest.
    findCommitteeOf preset validatorIndex perSlot active shuffled rest

/-- The slots of an epoch, each with the indices of its committees, in order. -/
def committeePositions (state : BeaconState preset fork) (epoch : Epoch) :
    Except ValidatorDutyError (List (Slot × CommitteeIndex)) := do
  -- The `SLOTS_PER_EPOCH` slots of the epoch `e`, from slot `e * SLOTS_PER_EPOCH`.
  let slots ← (epochSlots preset epoch).mapError .arith
  -- The count `c` of committees per slot in `e`.
  let perSlot ← (getCommitteeCountPerSlotChecked state epoch).mapError .accessor
  -- Each slot with each index `i`, for `0 ≤ i < c`, slot by slot.
  return slots.flatMap fun slot =>
    (List.range perSlot.toNat).map fun index => (slot, index.toUInt64)

/-- The committee of a validator in an epoch, with the index and the slot of the committee.

A validator that is not active in the epoch has no committee.

It fails for an epoch after the next one.

It also fails when a committee it reads, up to the one with the validator, has no value.

It fails too when the next epoch, the first slot or that slot plus an epoch overflows 64 bits.

The committees share one shuffle of the active validators, computed at most once per call. -/
def getCommitteeAssignment (state : BeaconState preset fork) (epoch : Epoch)
    (validatorIndex : ValidatorIndex) :
    Except ValidatorDutyError (Option CommitteeAssignment) := do
  -- Let `e` be the epoch asked, and `n = c + 1` for the current epoch `c`.
  let nextEpoch ← (addChecked (getCurrentEpoch state) 1).mapError .arith
  -- `e ≤ n`, since the committees of later epochs are not known yet.
  if epoch ≤ nextEpoch then
    match ← committeePositions state epoch with
    -- Only an epoch with no slot lists no committee, and no preset has such an epoch.
    --
    -- There a failing shuffle would turn the empty answer into an error, so it is not read.
    | [] => return none
    -- The listed slots are all in the epoch, so their committees come from its shuffle.
    | positions@(_ :: _) =>
      match attesterShuffle state epoch with
      -- The first committee of `e` that holds the validator, slot by slot and index by index.
      | .ok (active, shuffled) =>
        findCommitteeOf preset validatorIndex (getCommitteeCountPerSlot state epoch) active
          shuffled positions
      -- Without that shuffle each committee is computed alone, since an empty one reads none.
      | .error _ =>
        positions.findSomeM? fun position => do
          let committee ← (getBeaconCommittee state position.1 position.2).mapError .accessor
          return if validatorIndex ∈ committee then
              some { committee, committeeIndex := position.2, slot := position.1 }
            else none
  -- An epoch after `n` is an error.
  else throw (.epochTooFar epoch nextEpoch)

/-- Whether a validator proposes the block of the slot of a state. -/
def isProposer (state : BeaconState preset fork) (validatorIndex : ValidatorIndex) :
    Except ValidatorDutyError Bool := do
  -- The proposer of the slot of the state is the validator.
  return (← (getBeaconProposerIndex state).mapError .accessor) == validatorIndex

/-- From Gloas: the first of some slots whose payload timeliness committee holds a validator. -/
def findPtcSlot (config : Config) (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (validatorIndex : ValidatorIndex) : List Slot → Except ValidatorDutyError (Option Slot)
  -- No listed slot has a committee that holds the validator.
  | [] => return none
  | slot :: rest => do
    -- The payload timeliness committee of the slot.
    let committee ← (getPtc config state gloas slot).mapError .accessor
    -- The first slot whose committee holds the validator gives the answer.
    if validatorIndex ∈ committee.toList then return some slot
    -- Otherwise the search goes on with the rest.
    findPtcSlot config state gloas validatorIndex rest

/-- From Gloas: the slot of an epoch whose payload timeliness committee holds a validator.

A validator in no committee of the epoch has no slot.

It fails for an epoch more than the lookahead of seeds after the current one.

It also fails when the committee of a slot has no value.

It fails too when that last epoch, the first slot or that slot plus an epoch overflows 64 bits. -/
def getPtcAssignment (config : Config) (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (epoch : Epoch) (validatorIndex : ValidatorIndex) :
    Except ValidatorDutyError (Option Slot) := do
  -- Let `e` be the epoch asked, and `c` the current epoch.
  --
  -- `e ≤ c + MIN_SEED_LOOKAHEAD`, and a later epoch is an error.
  let maxEpoch ← (addChecked (getCurrentEpoch state) preset.MIN_SEED_LOOKAHEAD).mapError .arith
  unless epoch ≤ maxEpoch do throw (.epochTooFar epoch maxEpoch)
  -- The first slot of `e` whose committee holds the validator, slot by slot.
  findPtcSlot config state gloas validatorIndex (← (epochSlots preset epoch).mapError .arith)

/-- From Gloas: the slots after the slot of a state that a validator proposes, in order.

The state keeps the proposers from the start of its epoch, for the lookahead of seeds.

It fails when the first slot of the epoch, or a slot of the lookahead, overflows 64 bits. -/
def getUpcomingProposalSlots (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (validatorIndex : ValidatorIndex) : Except ValidatorDutyError (List Slot) := do
  -- The first slot `x_0 = c * SLOTS_PER_EPOCH` of the current epoch `c`.
  let startSlot ← (computeStartSlotAtEpoch preset (getCurrentEpoch state)).mapError .arith
  -- The proposers of the slots from `x_0` on, one for each slot.
  let lookahead := state.proposerLookahead (Nat.le_trans (by decide) gloas)
  -- Each offset of the lookahead gives a slot, which must be a 64-bit slot.
  let slots ← (List.finRange lookahead.size).mapM fun offset =>
    if startSlot.toNat + offset.val < 2 ^ 64 then
      .ok (startSlot + offset.val.toUInt64, lookahead[offset])
    else .error (.arith .overflow)
  -- The slots `x` with `s < x`, for the slot `s` of the state, whose proposer is the validator.
  return (slots.filter fun (slot, proposer) => state.slot < slot ∧ proposer = validatorIndex).map
    (·.1)

/-- From Altair to Heze: whether a validator serves on the sync committee of the period of an epoch.

It fails for a period other than the current one or the next. -/
def isAssignedToSyncCommittee (state : BeaconState preset fork)
    (altair : .altair ≤ fork ∧ fork < .izar)
    (epoch : Epoch) (validatorIndex : ValidatorIndex) : Except ValidatorDutyError Bool := do
  -- The period `p = floor(e / EPOCHS_PER_SYNC_COMMITTEE_PERIOD)` of the epoch `e`.
  let period := computeSyncCommitteePeriod preset epoch
  -- The period `q` of the current epoch.
  let currentPeriod := computeSyncCommitteePeriod preset (getCurrentEpoch state)
  -- `p` is `q` or `q + 1`, since the state holds only those two committees.
  let nextPeriod ← (addChecked currentPeriod 1).mapError .arith
  unless period = currentPeriod ∨ period = nextPeriod do
    throw (.periodOutOfRange period currentPeriod)
  -- The key of the validator.
  let pubkey := (← (getValidator state validatorIndex).mapError .accessor).pubkey
  -- In period `q` the key is in the current committee.
  if period = currentPeriod then
    return (state.currentSyncCommittee altair).value.pubkeys.contains pubkey
  -- In period `q + 1` the key is in the next committee.
  else
    return (state.nextSyncCommittee altair).value.pubkeys.contains pubkey

/-- From Altair: the sync committee subnets of a validator for its messages of a slot.

It fails when the state does not hold the committee that signs in that slot.

The subnets come once each, in increasing order. -/
def computeSubnetsForSyncCommittee (state : BeaconState preset fork) (altair : .altair ≤ fork)
    (slot : Slot) (validatorIndex : ValidatorIndex) : Except ValidatorDutyError (List UInt64) := do
  -- The committee assigned to the slot `s + 1` signs in the slot `s`.
  let nextSlot ← (addChecked slot 1).mapError .arith
  -- Let `p` be the period of `s + 1`.
  let period := computeSyncCommitteePeriodAtSlot preset nextSlot
  -- EthLib's choice: the committee of `p`, which the state must hold, else an error.
  let some syncCommittee := syncCommitteeOfPeriod state altair period
    | throw (.periodOutOfRange period (computeSyncCommitteePeriod preset (getCurrentEpoch state)))
  -- The key of the validator.
  let targetPubkey := (← (getValidator state validatorIndex).mapError .accessor).pubkey
  -- Let `m = floor(SYNC_COMMITTEE_SIZE / SYNC_COMMITTEE_SUBNET_COUNT)`, the size of a subcommittee.
  --
  -- Each seat `j` of the key gives the subnet `floor(j / m)`.
  --
  -- The subnets form a set, given here once each, in increasing order.
  return (syncSubnetsOfPubkey syncCommittee targetPubkey).mergeSort (· ≤ ·)

/-! ## The data of a payload attestation -/

/-- From Gloas: whether a member of the payload committee votes that the payload is present.

`seenMs` is when the member first saw an envelope for the block of its vote, none if it saw none.

Times are in milliseconds since the Unix epoch.

When an envelope was seen, a deadline past 64 bits is an error.

[EIP-7732 §Honest validator and builder changes][eip-7732] gives the rule.

[eip-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#honest-validator-and-builder-changes -/
def isPayloadPresent (config : Config) (genesisTimeMs : UInt64) (slot : Slot)
    (seenMs : Option UInt64) : Except ArithError Bool := do
  -- Without an envelope, the payload is not present.
  let some seen := seenMs | return false
  -- The deadline is `x + d`, for the start `x` of the slot and the payload deadline `d` into it.
  let start ← computeTimeAtSlotMs config genesisTimeMs slot
  let deadline ← addChecked start (← getPayloadDueMs config)
  -- The envelope came before the deadline: one seen exactly at the deadline is late.
  --
  -- Seeing it is not executing its payload, so the vote says nothing of its validity.
  return seen < deadline

/-- From Gloas: the data that a member of the payload committee signs, for a block of its slot.

`envelopesSeenMs` gives, by block root, when the member first saw an envelope for that block.

The caller says whether the blob data of the block is available.

It fails as `isPayloadPresent` does. -/
def getPayloadAttestationData (config : Config) (genesisTimeMs : UInt64)
    (envelopesSeenMs : Std.TreeMap Root UInt64) (beaconBlockRoot : Root) (slot : Slot)
    (blobDataAvailable : Bool) : Except ArithError PayloadAttestationData := do
  -- The payload is present when an envelope for this very block came before the deadline.
  let payloadPresent ← isPayloadPresent config genesisTimeMs slot envelopesSeenMs[beaconBlockRoot]?
  -- The data names the block and its slot, with the two votes.
  return { beaconBlockRoot, slot, payloadPresent, blobDataAvailable }

/-! ## Signatures -/

/-- The aggregate of some signatures, or none when it is the point at infinity.

Valid signatures of one message add up to it when the keys of their signers do.

Fast aggregate verification rejects keys that add up to the point at infinity.

It fails on an empty list, and on a signature that does not decode. -/
def blsAggregateSignatures (signatures : Array BLSSignature) :
    Except BlsError (Option BLSSignature) := do
  -- The BLS aggregate of the signatures.
  let signature ← Signatures.aggregate signatures
  -- The encoding of the point at infinity gives none.
  return if signature = Signatures.G2_POINT_AT_INFINITY then none else some signature

/-- The signature of an object by a secret key, under a domain type at an epoch. -/
def signAtEpoch {α : Type} [SszType α] (config : Config) (state : BeaconState preset fork)
    (domainType : DomainType) (epoch : Epoch) (object : α) (key : Signatures.SecretKey) :
    Except ValidatorDutyError BLSSignature := do
  -- The domain of the type at the epoch, from the state.
  let domain ← (getDomain config state domainType (some epoch)).mapError .accessor
  -- The BLS signature of the signing root of the object under that domain.
  let signingRoot ← (computeSigningRoot object domain).mapError .ssz
  (Signatures.sign key (bytesOfVector signingRoot)).mapError .bls

/-- The RANDAO reveal of a block: the signature of the epoch of its slot. -/
def getEpochSignature (config : Config) (state : BeaconState preset fork)
    (block : BeaconBlock preset fork) (key : Signatures.SecretKey) :
    Except ValidatorDutyError BLSSignature :=
  -- The epoch `e` of the slot of the block.
  let epoch := computeEpochAtSlot preset block.slot
  -- The signature of `e` under the RANDAO domain at `e`.
  signAtEpoch config state DOMAIN_RANDAO epoch epoch key

/-- Before Izar: the signature of a block by its proposer, in the epoch of its slot.

From Izar the block carries a leanXMSS signature, which a BLS key does not make: `noXmssSigner`.

`getBlockXmssSignature` makes it.

`verifyBlockSignature` checks that signature. -/
def getBlockSignature (config : Config) (state : BeaconState preset fork)
    (block : BeaconBlock preset fork) (key : Signatures.SecretKey) :
    Except ValidatorDutyError BLSSignature :=
  -- From Izar a BLS key cannot sign the block.
  if .izar ≤ fork then throw .noXmssSigner else
  -- The signature of the block under the proposer domain at the epoch of its slot.
  signAtEpoch config state DOMAIN_BEACON_PROPOSER (computeEpochAtSlot preset block.slot) block key

/-- Before Izar: the signature of attestation data, in its target epoch.

From Izar the attestation carries a leanXMSS signature, which a BLS key does not make.

So from Izar it fails with `noXmssSigner`; `getAttestationXmssSignature` signs the data from Izar.

`isValidIndexedAttestation` checks that signature. -/
def getAttestationSignature (config : Config) (state : BeaconState preset fork)
    (attestationData : AttestationData) (key : Signatures.SecretKey) :
    Except ValidatorDutyError BLSSignature :=
  -- From Izar a BLS key cannot sign the data.
  if .izar ≤ fork then throw .noXmssSigner else
  -- The signature of the data under the attester domain at its target epoch.
  signAtEpoch config state DOMAIN_BEACON_ATTESTER attestationData.target.epoch attestationData key

/-- The selection proof of a slot: the signature of the slot, in its epoch.

It decides whether the validator aggregates for its committee in that slot. -/
def getSlotSignature (config : Config) (state : BeaconState preset fork) (slot : Slot)
    (key : Signatures.SecretKey) : Except ValidatorDutyError BLSSignature :=
  -- The signature of the slot under the selection proof domain at the epoch of the slot.
  signAtEpoch config state DOMAIN_SELECTION_PROOF (computeEpochAtSlot preset slot) slot key

/-- An aggregate with the index of its aggregator and its selection proof. -/
def getAggregateAndProof (config : Config) (state : BeaconState preset fork)
    (aggregatorIndex : ValidatorIndex) (aggregate : Attestation preset fork)
    (key : Signatures.SecretKey) : Except ValidatorDutyError (AggregateAndProof preset fork) := do
  -- The aggregate and its aggregator, with the selection proof of the slot of the aggregate.
  return {
    aggregatorIndex, aggregate,
    selectionProof := ← getSlotSignature config state aggregate.data.slot key }

/-- The signature of an aggregate and proof, in the epoch of the aggregate's slot. -/
def getAggregateAndProofSignature (config : Config) (state : BeaconState preset fork)
    (aggregateAndProof : AggregateAndProof preset fork) (key : Signatures.SecretKey) :
    Except ValidatorDutyError BLSSignature :=
  -- The signature under the aggregate and proof domain at the epoch of the aggregate's slot.
  signAtEpoch config state DOMAIN_AGGREGATE_AND_PROOF
    (computeEpochAtSlot preset aggregateAndProof.aggregate.data.slot) aggregateAndProof key

/-- From Altair: the message of a sync committee member for a block root, at the slot of the state.
-/
def getSyncCommitteeMessage (config : Config) (state : BeaconState preset fork) (blockRoot : Root)
    (validatorIndex : ValidatorIndex) (key : Signatures.SecretKey) :
    Except ValidatorDutyError SyncCommitteeMessage := do
  -- The signature of the root under the sync committee domain at the current epoch.
  let signature ←
    signAtEpoch config state DOMAIN_SYNC_COMMITTEE (getCurrentEpoch state) blockRoot key
  -- The message names the slot of the state, the root and the validator.
  return { slot := state.slot, beaconBlockRoot := blockRoot, validatorIndex, signature }

/-- From Altair: the selection proof of a subcommittee at a slot, in the epoch of the slot. -/
def getSyncCommitteeSelectionProof (config : Config) (state : BeaconState preset fork)
    (slot : Slot) (subcommitteeIndex : UInt64) (key : Signatures.SecretKey) :
    Except ValidatorDutyError BLSSignature :=
  -- The signature of the slot and the subcommittee index, under the sync selection proof domain.
  signAtEpoch config state DOMAIN_SYNC_COMMITTEE_SELECTION_PROOF (computeEpochAtSlot preset slot)
    ({ slot, subcommitteeIndex } : SyncAggregatorSelectionData) key

/-- From Altair: a contribution with the index of its aggregator and its selection proof. -/
def getContributionAndProof (config : Config) (state : BeaconState preset fork)
    (aggregatorIndex : ValidatorIndex) (contribution : SyncCommitteeContribution preset)
    (key : Signatures.SecretKey) : Except ValidatorDutyError (ContributionAndProof preset) := do
  -- The selection proof of the slot and the subcommittee of the contribution.
  let selectionProof ← getSyncCommitteeSelectionProof config state contribution.slot
    contribution.subcommitteeIndex key
  -- The contribution and its aggregator, with that proof.
  return { aggregatorIndex, contribution, selectionProof }

/-- From Altair: the signature of a contribution and proof, in the epoch of its slot. -/
def getContributionAndProofSignature (config : Config) (state : BeaconState preset fork)
    (contributionAndProof : ContributionAndProof preset) (key : Signatures.SecretKey) :
    Except ValidatorDutyError BLSSignature :=
  -- The signature under the contribution and proof domain at the epoch of the slot.
  signAtEpoch config state DOMAIN_CONTRIBUTION_AND_PROOF
    (computeEpochAtSlot preset contributionAndProof.contribution.slot) contributionAndProof key

/-- From Gloas to Heze: the BLS signature of the data of a payload attestation message.

It signs at the epoch of the message's slot.

The message names its validator, but the signature covers only the data.

From Izar the message carries a leanXMSS signature, which a BLS key does not make.

So from Izar it fails with `noXmssSigner`.

`getPayloadAttestationMessageXmssSignature` signs the data from Izar.

`isValidIndexedPayloadAttestation` checks that signature. -/
def getPayloadAttestationMessageSignature (config : Config) (state : BeaconState preset fork)
    (message : PayloadAttestationMessage fork) (key : Signatures.SecretKey) :
    Except ValidatorDutyError BLSSignature :=
  -- From Izar a BLS key cannot sign the data.
  if .izar ≤ fork then throw .noXmssSigner else
  -- The signature of the data alone under the PTC attester domain at the epoch of its slot.
  signAtEpoch config state DOMAIN_PTC_ATTESTER (computeEpochAtSlot preset message.data.slot)
    message.data key

/-- From Gloas: the signature of the preferences of a proposer.

The domain is that of preferences, at the fork version of the proposal epoch.

So a proposer can sign its preferences for the first epoch of a fork in the epoch before it. -/
def getProposerPreferencesSignature (config : Config) (state : BeaconState preset fork)
    (preferences : ProposerPreferences) (key : Signatures.SecretKey) :
    Except ValidatorDutyError BLSSignature := do
  -- The signing root under the preferences domain, at the fork version of the proposal epoch.
  let root ← (proposerPreferencesSigningRoot config state preferences).mapError .ssz
  -- The BLS signature of that root.
  (Signatures.sign key (bytesOfVector root)).mapError .bls

/-- From Gloas: the signed preferences of a proposer for a slot, on the chain of a head.

The dependent root is the block that fixes the proposers of the epoch of the slot, on that chain.

The signature is BLS.

From Izar the preferences need a leanXMSS signature, which a BLS key does not make.

So from Izar the duty fails with `noXmssSigner`.

`getSignedProposerPreferencesXmss` is the Izar duty. -/
def getSignedProposerPreferences (config : Config) (store : Store preset fork)
    (state : BeaconState preset fork) (headRoot : Root) (proposalSlot : Slot)
    (validatorIndex : ValidatorIndex) (feeRecipient : ExecutionAddress) (targetGasLimit : UInt64)
    (key : Signatures.SecretKey) : Except ValidatorDutyError (SignedProposerPreferences fork) := do
  -- From Izar a BLS key cannot sign the preferences.
  if izar : .izar ≤ fork then throw .noXmssSigner else
  -- The dependent root of the epoch of the proposal slot, on the chain of the head.
  let dependentRoot ← (store.getShufflingDependentRoot headRoot
    (computeEpochAtSlot preset proposalSlot)).mapError .forkChoice
  -- The preferences of the validator for the slot, with that root.
  let message := { dependentRoot, proposalSlot, validatorIndex, feeRecipient, targetGasLimit }
  -- The preferences with their signature.
  let signature ← getProposerPreferencesSignature config state message key
  return ⟨message, fun _ => signature, fun izar' => absurd izar' izar⟩

/-! ## Signatures from Izar -/

/-- From Izar: the leanXMSS signature of an object, under a domain type at an epoch.

The key of a seed signs at a leaf.

The signing root carries four trailing zero bytes, as PQ `compute_signing_root` gives it. -/
def xmssSignAtEpoch {α : Type} [SszType α] (config : Config) (state : BeaconState preset fork)
    (domainType : DomainType) (epoch : Epoch) (object : α)
    (leaves : Cryptography.Xmss.SingleTree.KeyLeaves) (privkey : Bytes32) (leafIndex : UInt64) :
    Except ValidatorDutyError XMSSSignature := do
  -- The domain of the type at the epoch, from the state.
  let domain ← (getDomain config state domainType (some epoch)).mapError .accessor
  -- The signing root of the object under that domain, and its leanXMSS signature at the leaf.
  let signingRoot ← (computeSigningRoot object domain).mapError .ssz
  (xmssSign leaves privkey leafIndex (pqSigningMessage signingRoot)).mapError .xmss

/-- From Izar: `get_block_signature`, the signature of a block by its proposer.

It signs in the epoch of the block's slot (validator.md:630–641 at `196f71028`).

`verifyBlockSignature` checks it under the proposer's XMSS key. -/
def getBlockXmssSignature (config : Config) (state : BeaconState preset fork) (_izar : .izar ≤ fork)
    (block : BeaconBlock preset fork) (leaves : Cryptography.Xmss.SingleTree.KeyLeaves)
    (privkey : Bytes32) (leafIndex : UInt64) : Except ValidatorDutyError XMSSSignature :=
  -- The signature of the block under the proposer domain at the epoch of its slot.
  xmssSignAtEpoch config state DOMAIN_BEACON_PROPOSER (computeEpochAtSlot preset block.slot) block
    leaves privkey leafIndex

/-- From Izar: `get_attestation_signature`, the signature of attestation data, in its target epoch.

Source: validator.md:656–667 at `196f71028`.

The validator broadcasts it in a `SingleAttestation`. -/
def getAttestationXmssSignature (config : Config) (state : BeaconState preset fork)
    (_izar : .izar ≤ fork) (attestationData : AttestationData)
    (leaves : Cryptography.Xmss.SingleTree.KeyLeaves) (privkey : Bytes32) (leafIndex : UInt64) :
    Except ValidatorDutyError XMSSSignature :=
  -- The signature of the data under the attester domain at its target epoch.
  xmssSignAtEpoch config state DOMAIN_BEACON_ATTESTER attestationData.target.epoch attestationData
    leaves privkey leafIndex

/-- From Izar: `get_payload_attestation_message_signature`, the signature of a PTC message's data.

It signs at the epoch of the data's slot (validator.md:714–725 at `196f71028`).

The message names its validator, but the signature covers only the data. -/
def getPayloadAttestationMessageXmssSignature (config : Config) (state : BeaconState preset fork)
    (_izar : .izar ≤ fork) (message : PayloadAttestationMessage fork)
    (leaves : Cryptography.Xmss.SingleTree.KeyLeaves) (privkey : Bytes32) (leafIndex : UInt64) :
    Except ValidatorDutyError XMSSSignature :=
  -- The signature of the data alone under the PTC attester domain at the epoch of its slot.
  xmssSignAtEpoch config state DOMAIN_PTC_ATTESTER (computeEpochAtSlot preset message.data.slot)
    message.data leaves privkey leafIndex

/-- From Izar: the leanXMSS signature of the preferences of a proposer.

The domain is that of preferences, at the fork version of the proposal epoch, as for BLS.

PQ `get_signed_proposer_preferences` computes it (validator.md:269–300 at `196f71028`). -/
def getProposerPreferencesXmssSignature (config : Config) (state : BeaconState preset fork)
    (preferences : ProposerPreferences) (leaves : Cryptography.Xmss.SingleTree.KeyLeaves)
    (privkey : Bytes32) (leafIndex : UInt64) : Except ValidatorDutyError XMSSSignature := do
  -- The signing root under the preferences domain, at the fork version of the proposal epoch.
  let root ← (proposerPreferencesSigningRoot config state preferences).mapError .ssz
  -- The leanXMSS signature of that root, with four trailing zero bytes.
  (xmssSign leaves privkey leafIndex (pqSigningMessage root)).mapError .xmss

/-- From Izar: `get_signed_proposer_preferences`, the signed preferences of a proposer for a slot.

They are on the chain of a head (validator.md:269–300 at `196f71028`).

The dependent root is the block that fixes the proposers of the epoch of the slot, on that chain.
-/
def getSignedProposerPreferencesXmss (config : Config) (store : Store preset fork)
    (state : BeaconState preset fork) (izar : .izar ≤ fork) (headRoot : Root) (proposalSlot : Slot)
    (validatorIndex : ValidatorIndex) (feeRecipient : ExecutionAddress) (targetGasLimit : UInt64)
    (leaves : Cryptography.Xmss.SingleTree.KeyLeaves) (privkey : Bytes32) (leafIndex : UInt64) :
    Except ValidatorDutyError (SignedProposerPreferences fork) := do
  -- The dependent root of the epoch of the proposal slot, on the chain of the head.
  let dependentRoot ← (store.getShufflingDependentRoot headRoot
    (computeEpochAtSlot preset proposalSlot)).mapError .forkChoice
  -- The preferences of the validator for the slot, with that root.
  let message := { dependentRoot, proposalSlot, validatorIndex, feeRecipient, targetGasLimit }
  -- The preferences with their leanXMSS signature.
  let signature ← getProposerPreferencesXmssSignature config state message leaves privkey leafIndex
  return ⟨message, fun before => absurd izar (Nat.not_le_of_lt before), fun _ => signature⟩

end EthLib.Consensus
