module

public import EthLib.Base.ListEq
public import EthLib.Consensus.Builders
public import EthLib.Consensus.Containers.Bid
public import EthLib.Consensus.Transition.Basic
public import EthLib.Consensus.Transition.Execution
public import EthLib.Consensus.Xmss

/-!
# `Consensus.Transition.Payload`

From Gloas: the bid of a block for its execution payload, and the signature checks of payloads.

A builder bids for the payload of a slot, and later reveals the payload in an envelope.

The block of the slot carries the bid, which the state keeps until the next block.

A bid with a value records a payment to the proposer, which the builder owes from then on.

A proposer may build its own payload, for no value and with no signature.

Both messages carry a signature under the builder domain, in the current epoch of the state.

A bid is signed by its builder.

An envelope is signed by its builder, or by the proposer of the latest block for a self-build.

The signature checks are an argument, as for the other steps of the transition.

A builder or proposer index outside its registry is an error.

A node checks an envelope against the state after its block, before it trusts the payload.

[EIP-7732] adds the bid, the envelope and the builder domain.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Serialization.Ssz.SszType

variable {preset : Preset} {fork : Base.Fork}

/-- The root that a builder signs for a message, under the builder domain of the current epoch. -/
def builderSigningRoot {α : Type} [Serialization.Ssz.SszType α] (config : Config)
    (state : BeaconState preset fork) (message : α) : Except TransitionError Root := do
  -- The signing root of the message under `DOMAIN_BEACON_BUILDER` at the current epoch.
  let domain ← liftAccessor (getDomain config state DOMAIN_BEACON_BUILDER)
  liftSsz (computeSigningRoot message domain)

/-- Whether a signed bid carries the signature of its builder, in the current epoch. -/
def verifyExecutionPayloadBidSignature (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (signed : SignedExecutionPayloadBid preset fork) : Except TransitionError Bool := do
  -- The signature verifies under the key of the builder of the bid.
  let signingRoot ← builderSigningRoot config state signed.message
  if izar : .izar ≤ fork then
    let key ← liftAccessor (getBuilderXmssPubkey state (Nat.le_trans (by decide) izar)
      signed.message.builderIndex)
    return checks.xmssVerify key (pqSigningMessage signingRoot) (signed.xmssSignature izar)
  else
    let builder ← liftAccessor (getBuilder state gloas signed.message.builderIndex)
    return checks.verify builder.pubkey (bytesOfVector signingRoot)
      (signed.signature (Nat.lt_of_not_le izar))

/-- The key that signs an envelope. -/
def envelopeSignerKey (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (builderIndex : BuilderIndex) : Except TransitionError BLSPubkey :=
  -- For a self-build, the key of the proposer of the latest block.
  if builderIndex = BUILDER_INDEX_SELF_BUILD then
    return (← liftAccessor (getValidator state state.latestBlockHeader.proposerIndex)).pubkey
  -- Else the key of the builder.
  else return (← liftAccessor (getBuilder state gloas builderIndex)).pubkey

/-- Whether a signed envelope carries the signature of its signer, in the current epoch.

From Izar it is Izar `verify_execution_payload_envelope_signature`, as PQ's at spec 71f90794f.

Its leanXMSS signature verifies under the proposer's XMSS key for a self-build, else the builder's.
-/
def verifyExecutionPayloadEnvelopeSignature (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (signed : SignedExecutionPayloadEnvelope preset fork) : Except TransitionError Bool := do
  if izar : .izar ≤ fork then
    -- The XMSS key of the proposer of the latest block for a self-build, else of the builder.
    let heze : .hegota ≤ fork := Nat.le_trans (by decide) izar
    let builderIndex := signed.message.builderIndex
    let key ← if builderIndex = BUILDER_INDEX_SELF_BUILD then
        liftAccessor (getValidator state state.latestBlockHeader.proposerIndex)
          |>.map (·.xmssPubkey)
      else liftAccessor (getBuilderXmssPubkey state heze builderIndex)
    -- The key is looked up first, then the signing root, as the spec computes them.
    let signingRoot ← builderSigningRoot config state signed.message
    return checks.xmssVerify key (pqSigningMessage signingRoot) (signed.xmssSignature izar)
  else
    -- The signature verifies under the key of the signer, in the current epoch.
    let pubkey ← envelopeSignerKey state gloas signed.message.builderIndex
    let signingRoot ← builderSigningRoot config state signed.message
    return checks.verify pubkey (bytesOfVector signingRoot)
      (signed.signature (Nat.lt_of_not_le izar))

/-- From Gloas: the payload request of an envelope, for the execution layer.

A request holds a bounded number of versioned hashes. -/
def ExecutionPayloadEnvelope.newPayloadRequest (envelope : ExecutionPayloadEnvelope preset fork)
    (commitments : Array Cryptography.Kzg.KZGCommitment)
    (bound : commitments.size ≤ preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat) :
    NewPayloadRequest preset fork where
  executionPayload := envelope.payload
  -- The versioned hashes of the commitments of the bid, in order.
  versionedHashes _ := ⟨commitments.map commitmentVersionedHash, by simpa using bound⟩
  parentBeaconBlockRoot _ := envelope.parentBeaconBlockRoot
  executionRequests _ := envelope.executionRequests

/-- Gloas `execution_payload_envelope_matches_block`.

The live check of an envelope and the backfill of an envelope both run it.

It checks the fields in this order, so the first mismatch is the error. -/
def executionPayloadEnvelopeMatchesBlock (gloas : .glamsterdam ≤ fork)
    (envelope : ExecutionPayloadEnvelope preset fork) (blockRoot : Root) (slot : Slot)
    (parentRoot : Root) (parentHash : Hash32) (bid : ExecutionPayloadBid preset fork) :
    Except TransitionError Unit := do
  let payload := envelope.payload
  ensure (envelope.builderIndex = bid.builderIndex)
    (.envelopeWrongBuilder envelope.builderIndex bid.builderIndex)
  ensure (payload.gasLimit = bid.gasLimit) (.wrongPayloadGasLimit payload.gasLimit bid.gasLimit)
  ensure (payload.slotNumber gloas = slot) (.wrongPayloadSlot (payload.slotNumber gloas) slot)
  ensure (envelope.beaconBlockRoot = blockRoot)
    (.envelopeWrongBlockRoot envelope.beaconBlockRoot blockRoot)
  ensure (envelope.parentBeaconBlockRoot = parentRoot)
    (.envelopeWrongParentRoot envelope.parentBeaconBlockRoot parentRoot)
  ensure (payload.prevRandao = bid.prevRandao)
    (.wrongPayloadRandao payload.prevRandao bid.prevRandao)
  ensure (payload.blockHash = bid.blockHash)
    (.wrongPayloadBlockHash payload.blockHash bid.blockHash)
  ensure (payload.parentHash = parentHash)
    (.wrongPayloadParentHash payload.parentHash parentHash)
  let requestsRoot ← liftSsz (hashTreeRoot envelope.executionRequests)
  ensure (requestsRoot = bid.executionRequestsRoot)
    (.wrongPayloadRequestsRoot requestsRoot bid.executionRequestsRoot)

/-- From Gloas: check an envelope against the state after its block.

[EIP-7732] makes this a pure check: the beacon state changes only at the next block.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#state-transition
-/
def verifyExecutionPayloadEnvelope (config : Config) (checks : SignatureChecks)
    (engine : ExecutionEngine preset fork) (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (signed : SignedExecutionPayloadEnvelope preset fork) :
    Except TransitionError Unit := do
  let envelope := signed.message
  let payload := envelope.payload
  -- It names the latest block, whose header takes the root of the state as its state root.
  let stateRoot ← liftSsz (hashTreeRoot state)
  let blockRoot ← liftSsz (hashTreeRoot { state.latestBlockHeader with stateRoot })
  let bid := state.latestExecutionPayloadBid gloas
  -- It matches that block and its bid.
  executionPayloadEnvelopeMatchesBlock gloas envelope blockRoot state.slot
    state.latestBlockHeader.parentRoot (state.latestBlockHash gloas) bid
  -- Its timestamp is the time of the slot.
  let time ← liftAccessor (liftArith (computeTimeAtSlot config state.genesisTime state.slot))
  ensure (payload.timestamp = time) (.wrongPayloadTimestamp payload.timestamp time)
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) gloas
  -- Its withdrawals are those that the state expects, compared by their roots.
  let withdrawalsRoot ← liftSsz (hashTreeRoot (payload.withdrawals capella))
  let expectedRoot ← liftSsz (hashTreeRoot (state.payloadExpectedWithdrawals gloas))
  let carried := (payload.withdrawals capella).data
  let expected := (state.payloadExpectedWithdrawals gloas).data
  ensure (withdrawalsRoot = expectedRoot)
    (.wrongWithdrawals (firstDifference carried expected) carried.size expected.size)
  -- The signature of its signer verifies.
  --
  -- The specification checks it after the withdrawals, so any other mismatch is reported first.
  let signatureValid ← verifyExecutionPayloadEnvelopeSignature config checks state gloas signed
  ensure (signatureValid = true)
    (.invalidEnvelopeSignature envelope.builderIndex envelope.beaconBlockRoot)
  -- The versioned hashes come from the commitments of the bid.
  --
  -- A request holds at most `MAX_BLOB_COMMITMENTS_PER_BLOCK` of them.
  let commitments := bid.blobKzgCommitments.data
  if bound : commitments.size ≤ preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat then
    -- The execution layer accepts the payload request.
    let request := envelope.newPayloadRequest commitments bound
    let accepted ← liftSsz (engine.verifyAndNotifyNewPayload request)
    ensure (accepted = true) (.invalidExecutionPayload payload.blockHash)
  else throw (.tooManyBlobCommitments commitments.size preset.MAX_BLOB_COMMITMENTS_PER_BLOCK.toNat)

/-- The position in the pending payments of a bid for a slot, in the second epoch of the list.

A preset with no slot in an epoch has no position, and is an error. -/
def bidPaymentPosition (preset : Preset) (slot : Slot) :
    Except TransitionError (Fin (2 * preset.SLOTS_PER_EPOCH.toNat)) :=
  if nonzero : preset.SLOTS_PER_EPOCH = 0 then throw (.accessor (.arith .divisionByZero))
  else
    -- `P + s mod P`, for the slot `s` and `P = SLOTS_PER_EPOCH`.
    return ⟨preset.SLOTS_PER_EPOCH.toNat + (slot % preset.SLOTS_PER_EPOCH).toNat, by
      have := toNat_mod_lt (i := slot) nonzero; omega⟩

/-- Whether a bid carries the empty signature of a self-build.

Before Izar it is the point at infinity, from Izar the leanXMSS signature of zero bytes only. -/
def SignedExecutionPayloadBid.signatureEmpty (signed : SignedExecutionPayloadBid preset fork) :
    Bool :=
  -- Before Izar: the BLS point at infinity, as EIP-7732 specifies.
  if before : fork < .izar then signed.signature before == Signatures.G2_POINT_AT_INFINITY
  -- From Izar: the leanXMSS signature of zero bytes only.
  --
  -- The 2,264 bytes are compared through their lists, which the kernel reduces cheaply.
  else Base.vectorBEq (signed.xmssSignature (Nat.le_of_not_lt before)) (Vector.replicate _ 0)

/-- The checks of the builder of a bid. -/
def checkBidBuilder (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (signed : SignedExecutionPayloadBid preset fork) : Except TransitionError Unit := do
  let bid := signed.message
  let builder := bid.builderIndex
  -- A self-built bid has a value of 0 and the empty signature.
  --
  -- EIP-7732 specifies it.
  if builder = BUILDER_INDEX_SELF_BUILD then
    ensure (bid.value = 0 ∧ signed.signatureEmpty = true)
      (.selfBuildBidPaid bid.value)
  else
    -- Otherwise the builder is active.
    let active ← liftAccessor (isActiveBuilder state gloas builder)
    ensure (active = true) (.builderNotActive builder)
    -- It is a payload builder, of version `PAYLOAD_BUILDER_VERSION`.
    let version := (← liftAccessor (getBuilder state gloas builder)).version
    ensure (version = PAYLOAD_BUILDER_VERSION) (.notPayloadBuilder builder)
    -- Its balance covers the value of the bid.
    let covered ← liftAccessor (canBuilderCoverBid state gloas builder bid.value)
    ensure (covered = true) (.bidNotCovered builder)
    -- It signed the bid.
    let valid ← verifyExecutionPayloadBidSignature config checks state gloas signed
    ensure (valid = true) (.invalidBidSignature builder bid.slot)

/-- The checks of the bid of a block. -/
def checkExecutionPayloadBid (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (signed : SignedExecutionPayloadBid preset fork) : Except TransitionError Unit := do
  -- Its builder passes its checks.
  checkBidBuilder config checks state gloas signed
  let bid := signed.message
  -- It commits to at most the blobs of a block, by the blob schedule at the current epoch.
  let limit := (config.getBlobParameters (getCurrentEpoch state)).maxBlobsPerBlock
  ensure (bid.blobKzgCommitments.data.size ≤ limit.toNat)
    (.tooManyBlobCommitments bid.blobKzgCommitments.data.size limit.toNat)
  -- It is for the slot `s` of the state, with `s` after `GENESIS_SLOT`.
  ensure (bid.slot = state.slot) (.bidWrongSlot bid.slot state.slot)
  ensure (GENESIS_SLOT < state.slot) .bidAtGenesis
  -- Its parent block hash is the latest block hash, and its block hash differs from it.
  --
  -- Hashes and roots are compared through their lists, which the kernel reduces cheaply.
  have := Base.vectorDecEq bid.parentBlockHash (state.latestBlockHash gloas)
  ensure (bid.parentBlockHash = state.latestBlockHash gloas)
    (.bidWrongParentHash bid.parentBlockHash (state.latestBlockHash gloas))
  have := Base.vectorDecEq bid.blockHash bid.parentBlockHash
  ensure (bid.blockHash ≠ bid.parentBlockHash) (.bidRepeatsParentHash bid.blockHash)
  -- Its parent block root is the block root at slot `s - 1`.
  let parentRoot ← liftAccessor (getBlockRootAtSlot state (state.slot - 1))
  have := Base.vectorDecEq bid.parentBlockRoot parentRoot
  ensure (bid.parentBlockRoot = parentRoot) (.bidWrongParentRoot bid.parentBlockRoot parentRoot)
  -- Its previous RANDAO is the mix of the current epoch.
  let mix ← liftAccessor (getRandaoMix state (getCurrentEpoch state))
  have := Base.vectorDecEq bid.prevRandao mix
  ensure (bid.prevRandao = mix) (.bidWrongRandao bid.prevRandao mix)

/-- The payment that a bid with a value owes to the proposer of its block. -/
def bidPayment (bid : ExecutionPayloadBid preset fork) (proposer : ValidatorIndex) :
    BuilderPendingPayment :=
  { weight := 0
    withdrawal := { feeRecipient := bid.feeRecipient
                    amount := bid.value
                    builderIndex := bid.builderIndex }
    proposerIndex := proposer }

/-- The state with the payment of a bid recorded, when the bid has a value. -/
def recordBidPayment (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (bid : ExecutionPayloadBid preset fork) : Except TransitionError (BeaconState preset fork) :=
  -- A bid with a positive value records a payment to the proposer of the slot.
  --
  -- It sits at the slot's position in the second half of the pending payments: the current epoch.
  if 0 < bid.value then do
    let proposer ← liftAccessor (getBeaconProposerIndex state)
    let position ← bidPaymentPosition preset bid.slot
    let payments := (state.builderPendingPayments gloas).set position (bidPayment bid proposer)
    return { state with builderPendingPayments := fun _ => payments }
  else return state

/-- The state after the bid of a block. -/
def processExecutionPayloadBid (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (signed : SignedExecutionPayloadBid preset fork) :
    Except TransitionError (BeaconState preset fork) := do
  -- The bid passes its checks.
  checkExecutionPayloadBid config checks state gloas signed
  -- A bid with a value records its payment to the proposer.
  let state ← recordBidPayment state gloas signed.message
  -- The state keeps the bid.
  return { state with latestExecutionPayloadBid := fun _ => signed.message }

end EthLib.Consensus
