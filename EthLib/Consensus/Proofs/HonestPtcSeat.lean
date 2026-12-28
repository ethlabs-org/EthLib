module

public import EthLib.Consensus.ForkChoice.Handlers
public import EthLib.Consensus.HonestValidator
public import EthLib.Consensus.Proofs.ForkChoice.ReachableRules
public import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.ForkChoice.DependentRoot
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.HonestValidator
import EthLib.Consensus.Proofs.HonestXmssSigner
import EthLib.Consensus.Proofs.PayloadTimeliness
import EthLib.Consensus.Proofs.Transition.PtcKept
import EthLib.Consensus.Proofs.Transition.SigningContextKept

/-!
# Proofs: an honest member of a payload timeliness committee keeps its seat on its chain

A validator finds the slot of its payload timeliness committee in the state of its duty.

The handler of its message checks the seat in the state of the block that the message names.

The two states agree on the committee for that slot under two conditions.

Both chains start from a common state at Gloas or later and neither crosses the Izar upgrade.

The epoch of the slot is at most the last epoch of the lookahead of that state.

When all three states are at one fork, the member can sign under the state of its duty.

In a store at one fork, two blocks with one shuffling dependent root run on from such a state.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls
open Cryptography.Xmss.SingleTree

variable {preset : Preset} {fork : Base.Fork}

-- The assignment gives a seat independently of the signature scheme.
private theorem seat_of_assignment {config : Config} {checks : SignatureChecks}
    -- The forks of the duty and of the block are Gloas or later.
    {base duty : ForkedBeaconState preset} {dutyGloas : .glamsterdam ≤ duty.fork}
    -- The state is that of the block, at one fork with the message.
    {state : BeaconState preset fork} {gloas : .glamsterdam ≤ fork} {epoch : Epoch} {slot : Slot}
    {message : PayloadAttestationMessage fork}
    -- The validator found the slot of its committee in the state of its duty.
    (assigned : getPtcAssignment config duty.state dutyGloas epoch message.validatorIndex =
      .ok (some slot))
    -- The message is for that slot, which is the slot of the block.
    (forSlot : message.data.slot = slot) (atSlot : message.data.slot = state.slot)
    -- The common state is at Gloas or later.
    (baseGloas : .glamsterdam ≤ base.fork)
    -- Slots, blocks and upgrades lead from the common state to the state of the duty.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) base duty)
    -- They also lead from the common state to the state of the block.
    (toBlock : Relation.ReflTransGen (ChainStep config checks) base ⟨fork, state⟩)
    -- Neither chain crosses the upgrade to Izar.
    (dutyWithin : IzarUncrossed base.fork duty.fork) (within : IzarUncrossed base.fork fork)
    -- The epoch of the duty is within the lookahead of the common state.
    (lookahead : epoch.toNat ≤ (getCurrentEpoch base.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The last epoch of the window of the block state fits in 64 bits.
    (blockFits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The number of slots of a window fits in 64 bits.
    (windowFits : (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64) :
    -- The block state gives the slot a committee.
    ∃ ptc, getPtc config state gloas message.data.slot = .ok ptc ∧
      -- The validator is in that committee.
      message.validatorIndex ∈ ptc.toList := by
  obtain ⟨inEpoch, ⟨assignedPtc, assignedOk, member⟩, -⟩ := getPtcAssignment_sound assigned
  obtain ⟨position, positionOk, inside, -⟩ := getPtc_ok assignedOk
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
    Nat.pos_of_ne_zero fun zero => by simp [zero] at inside
  have forkLe := (ptcWindowPosition_sound positionOk).1
  -- The block is at the slot, so its window covers the slot as one of the current epoch.
  have blockEpoch : getCurrentEpoch state = computeEpochAtSlot preset slot := by
    rw [← forSlot, atSlot]
    rfl
  obtain ⟨ptc, ptcOk⟩ := getPtc_exists (config := config) (state := state) gloas (slot := slot)
    positive blockFits windowFits forkLe (by rw [blockEpoch]; omega) (by rw [blockEpoch]; omega)
  -- Both states reach the slot's committee from the common state.
  have same := getPtc_eq_of_chainSteps toDuty toBlock dutyWithin within baseGloas
    (lastGloas := gloas)
    (by rw [inEpoch]; exact lookahead) (getPtcAssignment_fits assigned) blockFits windowFits
    assignedOk ptcOk
  rw [← same] at member
  rw [← forSlot] at ptcOk
  exact ⟨_, ptcOk, member⟩

/-- From Gloas to Heze: the handler takes the message of a member that signs under its block. -/
theorem onPayloadAttestationMessage_of_getPtcAssignment {config : Config}
    -- The fork of the store is Gloas or later.
    {checks : SignatureChecks} {store : Store preset fork} {gloas : .glamsterdam ≤ fork}
    -- The fork of the store is before Izar, where a BLS key signs the message.
    (before : fork < .izar)
    -- The state of the duty is at Gloas or later.
    {base duty : ForkedBeaconState preset} {dutyGloas : .glamsterdam ≤ duty.fork}
    {state : BeaconState preset fork} {epoch : Epoch} {slot : Slot}
    {message : PayloadAttestationMessage fork} {key : Signatures.SecretKey}
    {signature : BLSSignature}
    -- The validator found the slot of its committee in the state of its duty.
    (assigned :
      getPtcAssignment config duty.state dutyGloas epoch message.validatorIndex = .ok (some slot))
    -- The message is for that slot.
    (forSlot : message.data.slot = slot)
    -- The store holds the state `state` of the block that the message names.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some state)
    -- That block state is at the slot of the message.
    (atSlot : message.data.slot = state.slot)
    -- The state `base` is from Gloas, since the upgrade to Gloas draws a new window.
    (baseGloas : .glamsterdam ≤ base.fork)
    -- Chain steps reach the state of the duty from `base`.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) base duty)
    -- The state of the duty is before Izar, whose upgrade draws new committees.
    (dutyBefore : duty.fork < .izar)
    -- Chain steps reach the state of the block from `base`.
    (toBlock : Relation.ReflTransGen (ChainStep config checks) base ⟨fork, state⟩)
    -- The epoch is at most the last epoch of the lookahead of `base`.
    (lookahead : epoch.toNat ≤
      (getCurrentEpoch base.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The last epoch of the lookahead of the block's state fits in 64 bits.
    (blockFits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The number of slots of the window fits in 64 bits.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The validator signs under the state of the block, where the handler reads the seat.
    (signed : getPayloadAttestationMessageSignature config state message key = .ok signature)
    -- The block state holds the validator at the index of the message.
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    -- The public key of the validator is that of the secret key `key`.
    (keyed : validator.pubkey = Signatures.skToPk key)
    -- The message is for the current slot.
    (current : store.getCurrentSlot config = .ok message.data.slot) :
    -- The block state has some payload timeliness committee `ptc`.
    ∃ ptc : PayloadTimelinessCommittee preset fork,
      -- That committee `ptc` is the one of the slot of the message in the block state.
      getPtc config state gloas message.data.slot = .ok ptc ∧
      -- The handler records the votes of the message at each position of the validator.
      store.onPayloadAttestationMessage config .bls gloas
          { message with signature := fun _ => signature } false =
        store.recordPtcVotes gloas message.data (ptcPositions ptc message.validatorIndex) := by
  obtain ⟨_, ptcOk, member⟩ := seat_of_assignment (gloas := gloas) assigned forSlot atSlot
    baseGloas toDuty toBlock (.inl dutyBefore) (.inl before) lookahead blockFits windowFits
  exact ⟨_, ptcOk, onPayloadAttestationMessage_getPayloadAttestationMessageSignature before known
    atSlot ptcOk member signed found keyed current⟩

/-- From Izar, the handler's call reduces to recording the votes of a member's message.

The common state must be at Izar or later, since the upgrade to Izar draws new committees. -/
theorem onPayloadAttestationMessage_of_getPtcAssignment_xmss {config : Config}
    {checks : SignatureChecks} {store : Store preset fork} {base duty : ForkedBeaconState preset}
    {state : BeaconState preset fork} {epoch : Epoch} {slot : Slot}
    {message : PayloadAttestationMessage fork} {leaves : KeyLeaves} {privkey : Bytes32}
    -- The common state is at Izar or later, since the upgrade to Izar draws new committees.
    {leafIndex : UInt64} (baseIzar : .izar ≤ base.fork)
    -- Chain steps reach the duty state from the common state.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) base duty)
    -- Chain steps reach the block state from the same state.
    (toBlock : Relation.ReflTransGen (ChainStep config checks) base ⟨fork, state⟩)
    -- The validator found the slot of its committee in the state of its duty.
    (assigned : getPtcAssignment config duty.state
      (Nat.le_trans (by decide) (Nat.le_trans baseIzar (fork_le_of_chainSteps toDuty)))
      epoch message.validatorIndex = .ok (some slot))
    -- The message is for that slot.
    (forSlot : message.data.slot = slot)
    -- The store holds the state of the block that the message names.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some state)
    -- That block state is at the slot of the message.
    (atSlot : message.data.slot = state.slot)
    -- The duty epoch is within the lookahead of the common state.
    (lookahead : epoch.toNat ≤ (getCurrentEpoch base.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The last epoch of the block state's lookahead fits in 64 bits.
    (blockFits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The number of slots in the window fits in 64 bits.
    (windowFits : (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The message carries the signature that the validator makes under the state of the check.
    (signed : getPayloadAttestationMessageXmssSignature config state
      (Nat.le_trans baseIzar (fork_le_of_chainSteps toBlock)) message leaves privkey leafIndex =
      .ok (message.xmssSignature (Nat.le_trans baseIzar (fork_le_of_chainSteps toBlock))))
    -- The block state holds the validator at the index of the message.
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    -- Its registered key is the encoding of the signer's public key.
    (registered : bytesOfVector validator.xmssPubkey = encodePublicKey (publicKey privkey leaves))
    -- The message is for the current slot.
    (current : store.getCurrentSlot config = .ok message.data.slot) :
    -- The fork is Gloas or later.
    let gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide)
      (Nat.le_trans baseIzar (fork_le_of_chainSteps toBlock))
    -- The block state gives the slot a committee.
    ∃ ptc, getPtc config state gloas message.data.slot = .ok ptc ∧
      -- The handler reaches the write for every seat of the validator.
      store.onPayloadAttestationMessage config .bls gloas message false =
        store.recordPtcVotes gloas message.data (ptcPositions ptc message.validatorIndex) := by
  intro gloas
  obtain ⟨_, ptcOk, member⟩ := seat_of_assignment (gloas := gloas) assigned forSlot atSlot
    (Nat.le_trans (by decide) baseIzar) toDuty toBlock (.inr baseIzar) (.inr baseIzar)
    lookahead blockFits windowFits
  exact ⟨_, ptcOk, onPayloadAttestationMessage_getPayloadAttestationMessageXmssSignature
    (Nat.le_trans baseIzar (fork_le_of_chainSteps toBlock)) known atSlot ptcOk member signed
    found registered current⟩

/-- From Gloas to Heze: the handler takes a message signed under a duty state of the same fork. -/
theorem onPayloadAttestationMessage_of_getPtcAssignment_of_dutySigned {config : Config}
    -- Assume the fork is Gloas or later.
    {checks : SignatureChecks} {store : Store preset fork} {gloas : .glamsterdam ≤ fork}
    -- Assume the fork is before Izar, where a BLS key signs the message.
    (before : fork < .izar)
    {base duty state : BeaconState preset fork} {epoch : Epoch} {slot : Slot}
    {message : PayloadAttestationMessage fork} {key : Signatures.SecretKey}
    {signature : BLSSignature}
    -- Assume the validator found the slot of its committee in the state of its duty.
    (assigned : getPtcAssignment config duty gloas epoch message.validatorIndex = .ok (some slot))
    -- Assume the message is for that slot.
    (forSlot : message.data.slot = slot)
    -- Assume the store holds the state `state` of the block that the message names.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some state)
    -- Assume that block state is at the slot of the message.
    (atSlot : message.data.slot = state.slot)
    -- Assume chain steps reach the state of the duty, at the same fork, from a common state `base`.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) ⟨fork, base⟩ ⟨fork, duty⟩)
    -- Assume chain steps reach the state of the block, at the same fork, from `base`.
    (toBlock : Relation.ReflTransGen (ChainStep config checks) ⟨fork, base⟩ ⟨fork, state⟩)
    -- Assume the epoch is at most the last epoch of the lookahead of `base`.
    (lookahead : epoch.toNat ≤
      (getCurrentEpoch base).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- Assume the last epoch of the lookahead of the block's state fits in 64 bits.
    (blockFits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- Assume the number of slots of the window fits in 64 bits too.
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- Assume the validator signs under the state of its duty.
    (signed : getPayloadAttestationMessageSignature config duty message key = .ok signature)
    -- Assume the block state holds the validator at the index of the message.
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    -- Assume the public key of the validator is that of the secret key `key`.
    (keyed : validator.pubkey = Signatures.skToPk key)
    -- Assume the message is for the current slot.
    (current : store.getCurrentSlot config = .ok message.data.slot) :
    -- The block state has some payload timeliness committee `ptc`.
    ∃ ptc : PayloadTimelinessCommittee preset fork,
      -- That committee `ptc` is the one of the slot of the message in the block state.
      getPtc config state gloas message.data.slot = .ok ptc ∧
      -- The handler records the votes of the message at each position of the validator.
      store.onPayloadAttestationMessage config .bls gloas
          { message with signature := fun _ => signature } false =
        store.recordPtcVotes gloas message.data (ptcPositions ptc message.validatorIndex) := by
  -- Both states keep the fork versions and the genesis validators root of the common state.
  have dutyContext := SigningContextKept.of_chainSteps toDuty
  have blockContext := SigningContextKept.of_chainSteps toBlock
  -- So both states read one domain, and the signature is the one under the state of the block.
  have underBlock : getPayloadAttestationMessageSignature config state message key =
      .ok signature := by
    unfold getPayloadAttestationMessageSignature at signed ⊢
    have beforeIzar : ¬.izar ≤ fork := Nat.not_le_of_lt before
    rw [ite_eq_right beforeIzar] at signed ⊢
    rw [signAtEpoch_eq_of_versionAt (state := duty)
      (by rw [blockContext.forkVersions, dutyContext.forkVersions])
      (blockContext.genesisValidatorsRoot.trans dutyContext.genesisValidatorsRoot.symm)]
    exact signed
  exact onPayloadAttestationMessage_of_getPtcAssignment before (duty := ⟨fork, duty⟩)
    (dutyGloas := gloas) assigned forSlot known atSlot gloas toDuty before toBlock lookahead
    blockFits windowFits underBlock found keyed current

-- The two states read the same domain, so the same leaf signs the same root.
private theorem payloadSignature_eq {config : Config} {base duty state : BeaconState preset fork}
    {message : PayloadAttestationMessage fork} {leaves : KeyLeaves} {privkey : Bytes32}
    {leafIndex : UInt64} {izar : .izar ≤ fork}
    (blockContext : SigningContextKept base state) (dutyContext : SigningContextKept base duty) :
    getPayloadAttestationMessageXmssSignature config state izar message leaves privkey leafIndex =
      getPayloadAttestationMessageXmssSignature config duty izar message leaves privkey
        leafIndex := by
  simp only [getPayloadAttestationMessageXmssSignature, xmssSignAtEpoch, getDomain,
    Option.getD_some, blockContext.forkVersions, dutyContext.forkVersions,
    blockContext.genesisValidatorsRoot, dutyContext.genesisValidatorsRoot]

/-- From Izar, the same holds for a member that signs under its duty state, at the same fork. -/
theorem onPayloadAttestationMessage_of_getPtcAssignment_of_dutySigned_xmss {config : Config}
    {checks : SignatureChecks} {store : Store preset fork}
    {base duty state : BeaconState preset fork}
    {epoch : Epoch} {slot : Slot} {message : PayloadAttestationMessage fork}
    -- The fork is Izar or later, where a leanXMSS key signs.
    {leaves : KeyLeaves} {privkey : Bytes32} {leafIndex : UInt64} (izar : .izar ≤ fork)
    -- The validator found the slot of its committee in the state of its duty.
    (assigned : getPtcAssignment config duty (Nat.le_trans (by decide) izar) epoch
      message.validatorIndex = .ok (some slot))
    -- The message is for that slot.
    (forSlot : message.data.slot = slot)
    -- The store holds the state of the block that the message names.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some state)
    -- That block state is at the slot of the message.
    (atSlot : message.data.slot = state.slot)
    -- Chain steps reach the duty state from the common state.
    (toDuty : Relation.ReflTransGen (ChainStep config checks) ⟨fork, base⟩ ⟨fork, duty⟩)
    -- Chain steps reach the block state from the same state.
    (toBlock : Relation.ReflTransGen (ChainStep config checks) ⟨fork, base⟩ ⟨fork, state⟩)
    -- The duty epoch is within the lookahead of the common state.
    (lookahead : epoch.toNat ≤ (getCurrentEpoch base).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The last epoch of the block state's lookahead fits in 64 bits.
    (blockFits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    -- The number of slots in the window fits in 64 bits.
    (windowFits : (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The message carries the signature that the validator makes under the state of its duty.
    (signed : getPayloadAttestationMessageXmssSignature config duty izar message leaves
      privkey leafIndex = .ok (message.xmssSignature izar))
    -- The block state holds the validator at the index of the message.
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    -- Its registered key is the encoding of the signer's public key.
    (registered : bytesOfVector validator.xmssPubkey = encodePublicKey (publicKey privkey leaves))
    -- The message is for the current slot.
    (current : store.getCurrentSlot config = .ok message.data.slot) :
    -- The fork is Gloas or later.
    let gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) izar
    -- The block state gives the slot a committee.
    ∃ ptc, getPtc config state gloas message.data.slot = .ok ptc ∧
      -- The handler reaches the write for every seat of the validator.
      store.onPayloadAttestationMessage config .bls gloas message false =
        store.recordPtcVotes gloas message.data (ptcPositions ptc message.validatorIndex) := by
  refine onPayloadAttestationMessage_of_getPtcAssignment_xmss (leafIndex := leafIndex)
    izar toDuty toBlock assigned
    forSlot known atSlot lookahead blockFits windowFits ?_ found registered current
  exact (payloadSignature_eq (SigningContextKept.of_chainSteps toBlock)
    (SigningContextKept.of_chainSteps toDuty)).trans signed

-- The dependent root fixes the seat and the anchor fixes the signing context.
private theorem Store.ForwardReachableWith.seatAndContext
    {config : Config} {checks : SignatureChecks} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    -- The handlers build the store from the anchor with a forward clock.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor block is no later than its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot) {gloas : .glamsterdam ≤ fork}
    {dutyRoot dependent : Root} {dutyHeld duty state : BeaconState preset fork} {epoch : Epoch}
    {dutySlot : Slot} {message : PayloadAttestationMessage fork}
    -- The block of the duty has the dependent root `dependent`.
    (dutyDependent : store.getShufflingDependentRoot dutyRoot epoch = .ok dependent)
    -- The block of the message has the same one.
    (blockDependent : store.getShufflingDependentRoot message.data.beaconBlockRoot epoch =
      .ok dependent)
    -- The store holds the state after the block of the duty.
    (dutyFound : store.blockStates[dutyRoot]? = some dutyHeld)
    -- The state of the duty follows it, perhaps after empty slots.
    (dutyRun : lookaheadState config checks dutyHeld dutySlot = .ok duty)
    -- The validator found the slot of the message in the state of its duty.
    (assigned : getPtcAssignment config duty gloas epoch message.validatorIndex =
      .ok (some message.data.slot))
    -- The store holds the state of the block that the message names.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some state)
    -- That state is at the slot of the message.
    (atSlot : message.data.slot = state.slot) :
    -- The block state gives the slot a committee.
    ∃ ptc, getPtc config state gloas message.data.slot = .ok ptc ∧
      -- The validator is in it, and the block state signs as the anchor state does.
      message.validatorIndex ∈ ptc.toList ∧ SigningContextKept anchorState state ∧
      -- So does the state of the duty.
      SigningContextKept anchorState duty := by
  obtain ⟨rfl, ⟨ptc, dutyRead, member⟩, -⟩ := getPtcAssignment_sound assigned
  -- The block is at the slot of the message, so no empty slot runs after it.
  have blockRun : lookaheadState config checks state state.slot = .ok state :=
    lookaheadState_eq_ok_iff.mpr (.inr ⟨UInt64.le_refl _, rfl⟩)
  have blockEpoch : getCurrentEpoch state = computeEpochAtSlot preset message.data.slot := by
    rw [atSlot]
    rfl
  have ptcOk := reached.getPtc_of_dependentRoot anchorSlot dutyDependent blockDependent dutyFound
    known dutyRun blockRun dutyRead (by rw [blockEpoch]; omega) (by rw [blockEpoch]; omega)
  -- Each block state keeps the signing context of its parent.
  have context : ∀ {root : Root} {held : BeaconState preset fork},
      store.blockStates[root]? = some held → SigningContextKept anchorState held := fun stored =>
    reached.reachable.blockState_induction reached.reachable.blockStatesFromParents
      (fun _ held => SigningContextKept anchorState held) (fun _ _ => .refl _)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ moved parent =>
        parent.trans (signingContextKept_stateTransition moved)) stored
  refine ⟨ptc, ptcOk, member, context known, ?_⟩
  rcases lookaheadState_eq_ok_iff.mp dutyRun with ⟨-, slotsOk⟩ | ⟨-, rfl⟩
  · exact (context dutyFound).trans (signingContextKept_processSlots slotsOk)
  · exact context dutyFound

/-- From Gloas to Heze, a member's message for another branch passes the handler's checks.

Both branches are at one fork.

The member found its slot after one block, and the message names one perhaps on another branch.

One shuffling dependent root fixes the committee after both blocks.

The call reduces to recording the votes of the message.

The theorem does not show that the recording succeeds. -/
theorem Store.ForwardReachableWith.onPayloadAttestationMessage_of_getPtcAssignment
    {config : Config} {checks : SignatureChecks} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    -- The handlers build the store from the anchor, with one check setting and a forward clock.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The fork is before Izar, where a BLS key signs the message.
    (before : fork < .izar)
    {dutyRoot dependent : Root} {dutyHeld duty state : BeaconState preset fork} {epoch : Epoch}
    {dutySlot : Slot} {message : PayloadAttestationMessage fork} {key : Signatures.SecretKey}
    {signature : BLSSignature}
    -- For the epoch, the chain of the block `dutyRoot` has the dependent root `dependent`.
    (dutyDependent : store.getShufflingDependentRoot dutyRoot epoch = .ok dependent)
    -- The chain of the block that the message names has the same dependent root.
    (blockDependent :
      store.getShufflingDependentRoot message.data.beaconBlockRoot epoch = .ok dependent)
    -- The store holds the state `dutyHeld` of the block `dutyRoot`.
    (dutyFound : store.blockStates[dutyRoot]? = some dutyHeld)
    -- Empty slots take `dutyHeld` to `duty` at `dutySlot`, unless it is there or later already.
    (dutyRun : lookaheadState config checks dutyHeld dutySlot = .ok duty)
    -- The validator found the slot of the message in the state of its duty.
    (assigned : getPtcAssignment config duty gloas epoch message.validatorIndex =
      .ok (some message.data.slot))
    -- The store holds the state `state` of the block that the message names.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some state)
    -- That block state is at the slot of the message.
    (atSlot : message.data.slot = state.slot)
    -- The validator signs under the state of its duty.
    (signed : getPayloadAttestationMessageSignature config duty message key = .ok signature)
    -- The block state holds the validator at the index of the message.
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    -- The public key of the validator is that of the secret key `key`.
    (keyed : validator.pubkey = Signatures.skToPk key)
    -- The message is for the current slot.
    (current : store.getCurrentSlot config = .ok message.data.slot) :
    -- The block state has some payload timeliness committee `ptc`.
    ∃ ptc : PayloadTimelinessCommittee preset fork,
      -- That committee `ptc` is the one of the slot of the message in the block state.
      getPtc config state gloas message.data.slot = .ok ptc ∧
      -- The call reduces to recording the votes at each position of the validator.
      store.onPayloadAttestationMessage config .bls gloas
          { message with signature := fun _ => signature } false =
        store.recordPtcVotes gloas message.data (ptcPositions ptc message.validatorIndex) := by
  obtain ⟨ptc, ptcOk, member, blockContext, dutyContext⟩ := reached.seatAndContext anchorSlot
    dutyDependent blockDependent dutyFound dutyRun assigned known atSlot
  refine ⟨ptc, ptcOk, ?_⟩
  refine onPayloadAttestationMessage_getPayloadAttestationMessageSignature before
    known atSlot ptcOk member ?_ found keyed current
  -- So the signature is the one under the state of the block.
  unfold getPayloadAttestationMessageSignature at signed ⊢
  have beforeIzar : ¬.izar ≤ fork := Nat.not_le_of_lt before
  rw [ite_eq_right beforeIzar] at signed ⊢
  rw [signAtEpoch_eq_of_versionAt (state := duty)
    (by rw [blockContext.forkVersions, dutyContext.forkVersions])
    (blockContext.genesisValidatorsRoot.trans dutyContext.genesisValidatorsRoot.symm)]
  exact signed

-- A reachable store has room for every seat, including repeated seats of one validator.
private theorem Store.Reachable.recordAssignedVotes
    {config : Config} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    -- The handlers build the store from the anchor.
    (reached : Store.Reachable config anchorState anchorBlock store)
    {message : PayloadAttestationMessage fork} {state : BeaconState preset fork}
    -- The store holds the state of the block that the message names.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some state)
    -- The fork is Gloas or later, and the committee is any committee.
    (gloas : .glamsterdam ≤ fork) (ptc : PayloadTimelinessCommittee preset fork) :
    -- The write of the votes for each seat of the validator succeeds.
    ∃ after, store.recordPtcVotes gloas message.data
      (ptcPositions ptc message.validatorIndex) = .ok after := by
  obtain ⟨block, held⟩ := reached.known_of_blockState known
  have contained : store.blocks.contains message.data.beaconBlockRoot := by
    simp [Std.TreeMap.contains_eq_isSome_getElem?, held]
  obtain ⟨⟨timeliness, timelinessFound, timelinessSize⟩, availability, availabilityFound,
    availabilitySize⟩ := reached.ptcVotes_size contained gloas
  obtain ⟨_, _, set⟩ := setPtcVotes_ok_of_inside (timeliness := timeliness)
    (availability := availability) (positions := ptcPositions ptc message.validatorIndex)
    message.data.payloadPresent message.data.blobDataAvailable
    fun position _ => ⟨position.isLt.trans_eq timelinessSize.symm,
      position.isLt.trans_eq availabilitySize.symm⟩
  simp [Store.recordPtcVotes, ptcVotes, timelinessFound, availabilityFound, set, bind,
    Except.bind, pure, Except.pure]

/-- From Gloas to Heze, within one fork, the handler accepts a member's message for another branch.

The member found its slot after one block, and the message names one perhaps on another branch.

One shuffling dependent root fixes the committee after both blocks.

The call succeeds and records the votes of the message. -/
theorem Store.ForwardReachableWith.onPayloadAttestationMessage_of_getPtcAssignment_of_dependentRoot
    {config : Config} {checks : SignatureChecks} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    -- The handlers build the store from the anchor, with one check setting and a forward clock.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor block is at or before the slot of the anchor state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- The fork is before Izar, where a BLS key signs the message.
    (before : fork < .izar)
    {dutyRoot dependent : Root} {dutyHeld duty state : BeaconState preset fork} {epoch : Epoch}
    {dutySlot : Slot} {message : PayloadAttestationMessage fork} {key : Signatures.SecretKey}
    {signature : BLSSignature}
    -- For the epoch, the chain of the block `dutyRoot` has the dependent root `dependent`.
    (dutyDependent : store.getShufflingDependentRoot dutyRoot epoch = .ok dependent)
    -- The chain of the block that the message names has the same dependent root.
    (blockDependent :
      store.getShufflingDependentRoot message.data.beaconBlockRoot epoch = .ok dependent)
    -- The store holds the state `dutyHeld` of the block `dutyRoot`.
    (dutyFound : store.blockStates[dutyRoot]? = some dutyHeld)
    -- Empty slots take `dutyHeld` to `duty` at `dutySlot`, unless it is there or later already.
    (dutyRun : lookaheadState config checks dutyHeld dutySlot = .ok duty)
    -- The validator found the slot of the message in the state of its duty.
    (assigned : getPtcAssignment config duty gloas epoch message.validatorIndex =
      .ok (some message.data.slot))
    -- The store holds the state `state` of the block that the message names.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some state)
    -- That block state is at the slot of the message.
    (atSlot : message.data.slot = state.slot)
    -- The validator signs under the state of its duty.
    (signed : getPayloadAttestationMessageSignature config duty message key = .ok signature)
    -- The block state holds the validator at the index of the message.
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    -- The public key of the validator is that of the secret key `key`.
    (keyed : validator.pubkey = Signatures.skToPk key)
    -- The message is for the current slot.
    (current : store.getCurrentSlot config = .ok message.data.slot) :
    -- There are a payload timeliness committee `ptc` and a store `after`.
    ∃ (ptc : PayloadTimelinessCommittee preset fork) (after : Store preset fork),
      -- That committee `ptc` is the one of the slot of the message in the block state.
      getPtc config state gloas message.data.slot = .ok ptc ∧
      -- The store `after` records the votes of the message at each position of the validator.
      store.recordPtcVotes gloas message.data (ptcPositions ptc message.validatorIndex) =
        .ok after ∧
      -- The handler accepts the signed message and returns that store.
      store.onPayloadAttestationMessage config .bls gloas
        { message with signature := fun _ => signature } false = .ok after := by
  -- The call reduces to recording the votes.
  obtain ⟨ptc, ptcOk, reduced⟩ := reached.onPayloadAttestationMessage_of_getPtcAssignment
    anchorSlot (gloas := gloas) before dutyDependent blockDependent dutyFound dutyRun assigned
    known atSlot signed found keyed current
  obtain ⟨after, recorded⟩ := reached.reachable.recordAssignedVotes known gloas ptc
  exact ⟨ptc, after, ptcOk, recorded, reduced.trans recorded⟩

/-- From Izar, a reachable store accepts a duty signature for another branch at the same fork.

The two blocks must have the same shuffling dependent root for the duty epoch. -/
theorem
    Store.ForwardReachableWith.onPayloadAttestationMessage_of_getPtcAssignment_of_dependentRoot_xmss
    {config : Config} {checks : SignatureChecks} {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    -- The handlers build the store from the anchor with a forward clock.
    (reached : Store.ForwardReachableWith config checks anchorState anchorBlock store)
    -- The anchor block is at or before the slot of its state.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    -- The fork is Izar or later, where a leanXMSS key signs.
    (izar : .izar ≤ fork)
    {dutyRoot dependent : Root} {dutyHeld duty state : BeaconState preset fork} {epoch : Epoch}
    {dutySlot : Slot} {message : PayloadAttestationMessage fork}
    {leaves : KeyLeaves} {privkey : Bytes32} {leafIndex : UInt64}
    -- The block of the duty gives the dependent root for the epoch.
    (dutyDependent : store.getShufflingDependentRoot dutyRoot epoch = .ok dependent)
    -- The block that the message names gives the same root.
    (blockDependent : store.getShufflingDependentRoot message.data.beaconBlockRoot epoch =
      .ok dependent)
    -- The store holds the state of the block of the duty.
    (dutyFound : store.blockStates[dutyRoot]? = some dutyHeld)
    -- Empty slots take that state to the duty slot unless it is there or later already.
    (dutyRun : lookaheadState config checks dutyHeld dutySlot = .ok duty)
    -- The validator found the slot of the message in the state of its duty.
    (assigned : getPtcAssignment config duty (Nat.le_trans (by decide) izar) epoch
      message.validatorIndex = .ok (some message.data.slot))
    -- The store holds the state of the block that the message names.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some state)
    -- That block state is at the slot of the message.
    (atSlot : message.data.slot = state.slot)
    -- The message carries the signature that the validator makes under the state of its duty.
    (signed : getPayloadAttestationMessageXmssSignature config duty izar message leaves
      privkey leafIndex = .ok (message.xmssSignature izar))
    -- The block state holds the validator at the index of the message.
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    -- Its registered key is the encoding of the signer's public key.
    (registered : bytesOfVector validator.xmssPubkey = encodePublicKey (publicKey privkey leaves))
    -- The message is for the current slot.
    (current : store.getCurrentSlot config = .ok message.data.slot) :
    -- The fork is Gloas or later.
    let gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) izar
    -- The block state gives the slot a committee.
    ∃ ptc after, getPtc config state gloas message.data.slot = .ok ptc ∧
      -- The write succeeds for all seats of the validator.
      store.recordPtcVotes gloas message.data (ptcPositions ptc message.validatorIndex) =
        .ok after ∧
      -- The handler accepts the message and returns the same store.
      store.onPayloadAttestationMessage config .bls gloas message false = .ok after := by
  intro gloas
  obtain ⟨ptc, ptcOk, member, blockContext, dutyContext⟩ := reached.seatAndContext anchorSlot
    dutyDependent blockDependent dutyFound dutyRun assigned known atSlot
  obtain ⟨after, recorded⟩ := reached.reachable.recordAssignedVotes known gloas ptc
  refine ⟨ptc, after, ptcOk, recorded, Eq.trans ?_ recorded⟩
  exact onPayloadAttestationMessage_getPayloadAttestationMessageXmssSignature izar known atSlot
    ptcOk member ((payloadSignature_eq blockContext dutyContext).trans signed) found registered
    current

end EthLib.Consensus
