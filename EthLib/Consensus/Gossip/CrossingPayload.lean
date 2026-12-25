module

public import EthLib.Consensus.Gossip.Crossing
public import EthLib.Consensus.Gossip.Sidecar

/-!
# `Consensus.Gossip.CrossingPayload`

What an Izar envelope and an Izar column sidecar get while a node still holds Heze blocks.

Both checks read the block that the message names, and neither reads the head.

- The envelope of the first Izar block reads its Heze ancestors, for the highest gas limit.
- An Izar envelope for a Heze block has an XMSS signature, and its state has no XMSS key.
- A column sidecar has the same fields at both forks.

So the check of a column gives one verdict on the topics of both forks.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Networking.Gossip

variable {preset : Preset}

/-- An Izar column sidecar with the type of Heze, which has the same fields. -/
def DataColumnSidecar.toHeze (sidecar : DataColumnSidecar preset .pq) :
    DataColumnSidecar preset .hegota where
  index := sidecar.index
  column := ⟨sidecar.column.data, sidecar.column.bound⟩
  kzgCommitments := fun before => absurd before (by decide)
  kzgProofs := ⟨sidecar.kzgProofs.data, sidecar.kzgProofs.bound⟩
  signedBlockHeader := fun before => absurd before (by decide)
  kzgCommitmentsInclusionProof := fun before => absurd before (by decide)
  slot := fun _ => sidecar.slot (by decide)
  beaconBlockRoot := fun _ => sidecar.beaconBlockRoot (by decide)

namespace CrossingView

variable (config : Config) (checks : SignatureChecks) (view : CrossingView preset)

/-- The parent block hash in the bid of a known block of either fork. -/
def bidParentHash? (root : Root) : Option Hash32 :=
  match view.izar.blocks[root]? with
  | some block => some (block.body.signedExecutionPayloadBid (by decide)).message.parentBlockHash
  | none => (view.heze.blocks[root]?).map fun block =>
    (block.body.signedExecutionPayloadBid (by decide)).message.parentBlockHash

/-- The gas limit of the verified payload of a block of either fork, if the node holds it. -/
def payloadGasLimit? (root : Root) : Option UInt64 :=
  match (view.izar.payloads (by decide))[root]? with
  | some envelope => some envelope.payload.gasLimit
  | none => ((view.heze.payloads (by decide))[root]?).map (·.payload.gasLimit)

/-- The highest gas limit of a payload, from the closest full ancestor of either fork.

It is `Store.getMaxPayloadGasLimit` for a view, and the walk goes on from Izar to Heze blocks.

The arguments are the slot, the parent root and the parent block hash of the child, and the bound.

The bound holds when no known ancestor is full. -/
def maxPayloadGasLimit (slot : Slot) (parentRoot : Root) (parentBlockHash : Hash32)
    (bound : UInt64) : Except ForkChoiceError UInt64 :=
  match view.header? parentRoot, view.bidBlockHash? parentRoot, view.bidParentHash? parentRoot with
  | some (parentSlot, nextRoot), some blockHash, some nextHash =>
    -- The child builds on the payload of its parent, so the node holds that payload.
    if parentBlockHash = blockHash then
      match view.payloadGasLimit? parentRoot with
      | some gasLimit => (maxGasLimitAfter gasLimit).mapError .arith
      | none => .error (.payloadNotVerified parentRoot)
    -- Else the walk goes to the parent, whose slot is lower.
    else if _lower : parentSlot < slot then maxPayloadGasLimit parentSlot nextRoot nextHash bound
    else .error (.parentSlotNotLower parentRoot)
  | _, _, _ => .ok bound
termination_by slot.toNat
decreasing_by exact UInt64.lt_iff_toNat_lt.mp _lower

/-- The checks of an Izar envelope, for a block of either fork.

For an Izar block they are those of `validateExecutionPayloadEnvelope`, in the same order.

For a Heze block the text goes through the same checks, and the last one is the signature.

This definition takes it as given that no XMSS signature is valid under a key of a Heze state.

Such a key has 48 bytes, and an XMSS key has 40, so EthLib has no check to run on it.

So the envelope is rejected here for its signature, where the text can give an earlier reason.

Each check of the text that is left out here can only reject the envelope or fail. -/
def validateExecutionPayloadEnvelope (blockHashOf : BlockHashOf preset .pq) (seen : Seen)
    (signed : SignedExecutionPayloadEnvelope preset .pq) :
    Except ForkChoiceError ValidationResult :=
  let root := signed.message.beaconBlockRoot
  if view.izar.blocks.contains root || (view.header? root).isNone then
    validateExecutionPayloadEnvelopeWith config checks blockHashOf seen view.izar (by decide)
      (fun block =>
        let bid := (block.body.signedExecutionPayloadBid (by decide)).message
        view.maxPayloadGasLimit block.slot block.parentRoot bid.parentBlockHash bid.gasLimit)
      signed
  else
    -- IGNORE unless it is the first valid envelope of its builder for its block.
    (ignoreUnless
      (!seen.executionPayloadEnvelopes.contains (root, signed.message.builderIndex))
      "already seen envelope for this block root from this builder").andThenM fun _ =>
    -- REJECT unless the block has a state, since a block without one failed validation.
    (rejectUnless (view.state? root).isSome "envelope's block failed validation").andThenM
      fun _ => do
    -- IGNORE unless the slot of the payload is at least the first slot of the finalized epoch.
    let finalizedSlot ←
      (computeStartSlotAtEpoch preset view.izar.finalizedCheckpoint.epoch).mapError .arith
    (ignoreUnless (finalizedSlot ≤ signed.message.payload.slotNumber (by decide))
      "envelope is from a slot before the latest finalized slot").andThenM fun _ =>
    -- REJECT, since no key of the Heze state verifies an XMSS signature.
    return .reject "invalid envelope signature"

/-- The checks of an Izar column sidecar, for a block of either fork.

They are those of `validateGloasDataColumnSidecar`, on the part of the view that has the block.

No check ties the slot of the sidecar to the fork of the topic. -/
def validateDataColumnSidecar (setup : Cryptography.Kzg.TrustedSetup) (seen : Seen)
    (sidecar : DataColumnSidecar preset .pq) (currentTimeMs subnetId : UInt64) :
    Except ForkChoiceError ValidationResult :=
  if view.izar.blocks.contains (sidecar.beaconBlockRoot (by decide)) then
    validateGloasDataColumnSidecar config setup seen view.izar (by decide) sidecar currentTimeMs
      subnetId
  else validateGloasDataColumnSidecar config setup seen view.heze (by decide) sidecar.toHeze
    currentTimeMs subnetId

end CrossingView

end EthLib.Consensus
