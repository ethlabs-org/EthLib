module

public import EthLib.Consensus.Gossip.Crossing

/-!
# `Consensus.Gossip.TargetVote`

A proposed rule for the Izar vote topic, which no specification has adopted.

It reads the committee, the key and the source of a vote in the state of the target of the vote.

The rule in force reads the committee and the key in the state of the head.

Two nodes with different heads can then disagree on one honest vote.

A sender chooses the target, and its state can take several epoch transitions to compute.

So the rule ignores a target that no known chain makes plausible.
-/

@[expose] public section

namespace EthLib.Consensus.CrossingView

open Base Uint64 Networking.Gossip

variable {preset : Preset}
variable (config : Config) (checks : SignatureChecks) (view : CrossingView preset)

/-- The slot and the root of each known and valid child of a block, of either fork. -/
def importedChildren (root : Root) : List (Slot × Root) :=
  (view.heze.blockStates.keys ++ view.izar.blockStates.keys).filterMap fun child =>
    match view.header? child with
    | some (slot, parentRoot) => if parentRoot = root then some (slot, child) else none
    | none => none

/-- Whether a known block is the checkpoint block of an epoch on a known chain.

The chain ends at the block, or goes on after the start of the epoch.

An unknown block is an error. -/
def isCheckpointOfKnownChain (checkpoint : Checkpoint) : Except ForkChoiceError Bool := do
  let start ← (computeStartSlotAtEpoch preset checkpoint.epoch).mapError .arith
  match view.header? checkpoint.root with
  | none => throw (.unknownBlock checkpoint.root)
  | some (slot, _) =>
    if start ≤ slot then return slot == start
    let children := view.importedChildren checkpoint.root
    return children.isEmpty || children.any fun (childSlot, _) => start < childSlot

/-- Whether a known block is the checkpoint block of an epoch on a known chain, or its parent.

An honest attester that has not seen the last block before its vote can vote for the parent.

One that has not seen the last two can vote for the block before them, and the rule ignores that. -/
def isPlausibleTarget (target : Checkpoint) : Except ForkChoiceError Bool := do
  if ← view.isCheckpointOfKnownChain target then return true
  (view.importedChildren target.root).anyM fun (_, child) =>
    view.isCheckpointOfKnownChain ⟨target.epoch, child⟩

/-- The Izar state at a target: that of its block, processed to the start of its epoch. -/
def targetState (target : Checkpoint) : Except ForkChoiceError (BeaconState preset .pq) := do
  let start ← (computeStartSlotAtEpoch preset target.epoch).mapError .arith
  (← view.blockState target.root).izarLookaheadState config checks start

/-- The checks of an Izar vote under the proposed rule, in its order.

They never read the head of the view.

A state or an ancestor that cannot be computed is an error, and not a reason to reject.

A client that turns such an error into a reject departs from the rule. -/
def validateSingleAttestationAtTarget (seen : Seen) (statuses : PayloadStatuses)
    (attestation : SingleAttestationPq) (currentTimeMs subnetId : UInt64) :
    Except ForkChoiceError ValidationResult :=
  let data := attestation.data
  let index := attestation.committeeIndex
  -- IGNORE when a valid attestation of the attester for the target epoch was already seen.
  (ignoreUnless
    (!seen.attestationValidatorEpochs.contains (data.target.epoch, attestation.attesterIndex))
    "already seen attestation for this epoch and validator").andThenM fun _ =>
  -- REJECT unless the index in the data is 0 or 1.
  (dataIndexOutcome .pq data.index "attestation data index is non-zero"
    "attestation data index must be 0 or 1").andThenM fun _ =>
  -- IGNORE unless the block voted for is known, and REJECT unless it passed validation.
  (view.votedBlockOutcome data.beaconBlockRoot).andThenM fun _ => do
  -- IGNORE unless the clock allows the slot and the epoch of the vote.
  (← voteTimeOutcome config view.izar data.slot currentTimeMs
    "attestation slot is from a future slot"
    "attestation epoch is not current or previous epoch").andThenM fun _ =>
  -- REJECT unless the target epoch is the epoch of the slot.
  (rejectUnless (data.target.epoch == computeEpochAtSlot preset data.slot)
    "attestation epoch does not match target epoch").andThenM fun _ =>
  -- IGNORE unless the target epoch is the upgrade epoch or later.
  (ignoreUnless (config.IZAR_FORK_EPOCH ≤ data.target.epoch)
    "attestation epoch is before the PQ upgrade").andThenM fun _ =>
  -- IGNORE when the target is older than the finalized checkpoint.
  let finalized := view.izar.finalizedCheckpoint
  (ignoreUnless (finalized.epoch ≤ data.target.epoch)
    "attestation target is older than the finalized checkpoint").andThenM fun _ => do
  -- IGNORE unless the finalized root is the ancestor of the block at the finalized epoch.
  let finalizedBlock ← view.checkpointBlock data.beaconBlockRoot finalized.epoch
  (ignoreUnless (finalizedBlock == finalized.root)
    "finalized checkpoint is not an ancestor of block").andThenM fun _ => do
  -- REJECT unless the target root is the ancestor of the block at the target epoch.
  let targetBlock ← view.checkpointBlock data.beaconBlockRoot data.target.epoch
  (rejectUnless (targetBlock == data.target.root)
    "target block is not an ancestor of LMD vote block").andThenM fun _ => do
  -- IGNORE a target that no known chain makes plausible, before its state is computed.
  let plausible ← view.isPlausibleTarget data.target
  (ignoreUnless plausible "attestation target is not a checkpoint of a known chain").andThenM
    fun _ => do
  let state ← view.targetState config checks data.target
  -- REJECT unless the committee index is below the committee count per slot of the target epoch.
  let committees ← (getCommitteeCountPerSlotChecked state data.target.epoch).mapError .accessor
  (rejectUnless (index < committees) "committee index out of range").andThenM fun _ =>
  -- REJECT unless the vote is on the one attestation subnet.
  (rejectUnless (subnetId == 0) "attestation is for wrong subnet").andThenM fun _ => do
  -- REJECT unless the attester is a member of the committee.
  let committee ← (getBeaconCommittee state data.slot index).mapError .accessor
  (rejectUnless (committee.contains attestation.attesterIndex)
    "attester is not a member of the committee").andThenM fun _ => do
  -- REJECT unless the XMSS key of the attester in that state signed the data.
  let attester ← (getValidator state attestation.attesterIndex).mapError .accessor
  let signingRoot ← signingRootAtEpoch config state DOMAIN_BEACON_ATTESTER data.target.epoch data
  (rejectUnless (checks.xmssVerify attester.xmssPubkey (pqSigningMessage signingRoot)
    attestation.signature) "invalid attestation signature").andThenM fun _ =>
  -- REJECT unless the source is the justified checkpoint of that state.
  (rejectUnless (data.source == state.currentJustifiedCheckpoint)
    "attestation source is not the justified checkpoint of the target state").andThenM fun _ =>
  view.payloadOutcome statuses data

end EthLib.Consensus.CrossingView
