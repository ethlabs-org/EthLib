import PqRing.EnterCoreControl
import PqRing.ScheduledConfigControl
import EthLib.Consensus.Transition.StateTransition
import KernelControls.StatePrinter

/-!
# The start state of the leaking-run witness

The start state of the witness of `twoThirds_of_coreTarget_leakRun`, pq-orbit-swarm task 442.

`s0` is a constructed PQ state on the minimal preset, at slot 87, the last slot of epoch 10.

It is not a run from genesis, and not a reachable PQ snapshot: it is only consistent in shape.

Its finalized epoch is 2, so it leaks.

Validators 0 to 3 are online, at 2048 ETH, with every flag set in both participation lists.

Validators 4 to 7 are offline, at 1024 ETH, the threshold of the witness, with no flag set.

Its ring holds the sets of epochs 9, 10 and 11, each with all eight validators in the core.

The configuration is `ScheduledConfigControl.member`: minimal, with PQ at epoch 10.

It also builds the block of slot 98, which carries the online members' attestations of epoch 11.
-/

namespace EthLib.Consensus.LeakWitness

open Base Uint64 StatePrinter

/-- The configuration of the witness: minimal, with the forks at epochs 1 to 8 and PQ at 10. -/
abbrev config : Config := ScheduledConfigControl.member

/-- Gloas precedes PQ, as one proof term, so that terms that use it agree syntactically. -/
theorem gloasPq : Base.Fork.glamsterdam ≤ .pq := by decide

/-- Bellatrix precedes PQ, as one proof term. -/
theorem bellatrixPq : Base.Fork.bellatrix ≤ .pq := by decide

/-- The set of an epoch, with all eight validators in the core and an empty orbit. -/
def set (epoch : Epoch) : AttestingSet Preset.minimal :=
  ⟨epoch, ⟨#[0, 1, 2, 3, 4, 5, 6, 7], by decide⟩, ⟨#[], by decide⟩, 0⟩

/-- The balance of validator `i`: 2048 ETH online, 1024 ETH offline. -/
def balanceOf (i : Nat) : Gwei := if i < 4 then 2048000000000 else 1024000000000

/-- The participation flags of validator `i`: all three online, none offline. -/
def flagsOf (i : Nat) : ParticipationFlags := if i < 4 then 7 else 0

/-- The VRF root of the tree whose secret and branch at slot 98 are all zero bytes.

The proposer of slot 98, validator 2, holds it, so the block of that slot can reveal. -/
def vrfRoot98 : VRFRoot :=
  #v[165, 106, 201, 6, 198, 70, 105, 24, 136, 143, 44, 9, 178, 44, 28, 245, 36, 169, 182, 225,
    70, 34, 205, 70, 128, 203, 20, 150, 210, 215, 83, 148, 165, 6, 188, 0, 63, 76, 57, 194]

/-- Validator `i`: active from epoch 0, not exiting, with compounding credentials. -/
def validatorOf (i : Nat) : Validator :=
  let validator := Ring.EnterCoreControl.validatorWith (i + 1).toUInt8 (balanceOf i)
  if i = 2 then { validator with vrfRoot := vrfRoot98 } else validator

/-- The start state, at slot 87. -/
def s0 : BeaconState Preset.minimal .pq := { Ring.EnterCoreControl.s0 with
  slot := 87
  -- The latest header already holds a state root, so no slot puts a state's root into a header.
  latestBlockHeader := ⟨70, 1, Vector.replicate 32 6, Vector.replicate 32 3, Vector.replicate 32 8⟩
  validators := .ofData ((List.range 8).map validatorOf).toArray (fun h => absurd h (by decide))
  balances := ⟨((List.range 8).map balanceOf).toArray, fun h => absurd h (by decide)⟩
  previousJustifiedCheckpoint := ⟨2, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨2, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨2, Vector.replicate 32 0⟩
  previousEpochParticipation := fun _ =>
    ⟨((List.range 8).map flagsOf).toArray, fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ =>
    ⟨((List.range 8).map flagsOf).toArray, fun h => absurd h (by decide)⟩
  inactivityScores := fun _ => ⟨Array.replicate 8 0, fun h => absurd h (by decide)⟩
  validatorPqRegistrations := fun _ => ⟨((List.range 8).map fun i =>
    (⟨i.toUInt64, Vector.replicate _ (i + 1).toUInt8, i.toUInt64, 0, 0⟩ :
      ValidatorPQRegistration)).toArray⟩
  -- The ring holds epoch 9 in slot 0, epoch 10 in slot 1 and epoch 11 in slot 2.
  attestingSets := fun _ => #v[set 9, set 10, set 11] }

/-! ## The block of slot 98 -/

/-- The attestation of the one member of the committee of `slot`, an epoch 11 slot.

Its target is epoch 11, so it counts as a previous-epoch vote in epoch 12.

`.acceptAll` checks no signature, so its one XMSS signature is zero bytes. -/
def attestation (state : BeaconState Preset.minimal .pq) (slot : Slot) :
    Attestation Preset.minimal .pq where
  aggregationBits := ⟨#[true], by decide⟩
  data := ⟨slot, 0, (getBlockRootAtSlot state slot).toOption.getD (Vector.replicate 32 0),
    state.previousJustifiedCheckpoint,
    ⟨11, (getBlockRoot state 11).toOption.getD (Vector.replicate 32 0)⟩⟩
  signature := fun _ => (cast (ite_eq_left (by decide)).symm
    (⟨#[Vector.replicate _ 0], by decide⟩ : XMSSSignatures Preset.minimal) :
      AttestationSignatureValue Preset.minimal .pq)
  committeeBits := fun _ => ⟨Vector.ofFn fun i => i.val = 0⟩

/-- The bid of the proposer itself, with no value, on the latest block hash. -/
def bid (state : BeaconState Preset.minimal .pq) : ExecutionPayloadBid Preset.minimal .pq where
  parentBlockHash := state.latestBlockHash (by decide)
  parentBlockRoot := (getBlockRootAtSlot state (state.slot - 1)).toOption.getD
    (Vector.replicate 32 0)
  blockHash := Vector.replicate 32 10
  prevRandao := (getRandaoMix state (getCurrentEpoch state)).toOption.getD (Vector.replicate 32 0)
  feeRecipient := Vector.replicate 20 0
  gasLimit := 0
  builderIndex := BUILDER_INDEX_SELF_BUILD
  slot := state.slot
  value := 0
  executionPayment := 0
  blobKzgCommitments := ⟨#[], by decide⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- The block at the slot of `state` with the attestations of the slots `slots` of epoch 11.

Its VRF reveal is the all-zero secret and branch that `vrfRoot98` commits to. -/
def block (state : BeaconState Preset.minimal .pq) (slots : List Slot)
    (few : slots.length ≤ (parameters Preset.minimal .pq).MAX_ATTESTATIONS.toNat) :
    BeaconBlock Preset.minimal .pq where
  slot := state.slot
  proposerIndex := (getBeaconProposerIndex state).toOption.getD 0
  parentRoot := (Serialization.Ssz.SszType.hashTreeRoot state.latestBlockHeader).toOption.getD
    (Vector.replicate 32 0)
  stateRoot := Vector.replicate 32 0
  body := {
    randaoReveal := fun h => absurd h (by decide)
    vrfReveal := fun _ => Vector.replicate _ (Vector.replicate 40 0)
    eth1Data := fun h => absurd h (by decide)
    graffiti := Vector.replicate 32 0
    proposerSlashings := ⟨#[], by decide⟩
    attesterSlashings := ⟨#[], by decide⟩
    attestations := ⟨(slots.map (attestation state)).toArray, by simpa using few⟩
    deposits := fun h => absurd h (by decide)
    voluntaryExits := fun h => absurd h (by decide)
    syncAggregate := fun h => absurd h.2 (by decide)
    executionPayload := fun h => absurd h.2 (by decide)
    blsToExecutionChanges := fun h => absurd h.2 (by decide)
    blobKzgCommitments := fun h => absurd h.2 (by decide)
    executionRequests := fun h => absurd h.2 (by decide)
    signedExecutionPayloadBid := fun _ =>
      ⟨bid state, fun h => absurd h (by decide), fun _ => Vector.replicate _ 0⟩
    payloadAttestations := fun h => absurd h.2 (by decide)
    parentExecutionRequests := fun _ => ExecutionRequests.empty _ _ }

end EthLib.Consensus.LeakWitness
