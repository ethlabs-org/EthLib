module

public import EthLib.Consensus.Proofs.HonestBuilder
public import EthLib.Consensus.Proofs.HonestValidator
public import EthLib.Cryptography.Proofs.Xmss.SingleTreeSigner

/-!
# The leanXMSS signatures of an honest validator and an honest builder verify

From Izar a validator signs its blocks, attestations, payload votes and preferences with leanXMSS.

A builder signs its bids and envelopes with leanXMSS too.

A signature that `xmssSign` makes verifies under the public key of the signer's seed and leaves.

So each of these messages verifies under the key that the state registers for its signer.
-/

@[expose] public section

namespace EthLib.Consensus

open Base
open Cryptography.Xmss.SingleTree

open Serialization.Ssz

variable {preset : Preset} {fork : Fork}

/-- The check of a leanXMSS signature reads no leaf: it is the check of the decoded signature.

Whatever leaf the signature carries, a leaf below `2^15` included, the answer is that of `verify`.
-/
theorem leanXmssVerify_eq_verify {pubkey : XMSSPubkey} {message : Vector UInt8 40}
    {signature : XMSSSignature} {key : PublicKey} {decoded : Signature}
    (keyOk : decodePublicKey (bytesOfVector pubkey) = some key)
    (signatureOk : decodeSignature (bytesOfVector signature) = some decoded) :
    leanXmssVerify pubkey message signature = verify key message decoded := by
  unfold leanXmssVerify
  rw [keyOk, signatureOk]

/-- A signature that `xmssSign` makes verifies under the public key of its seed and leaves.

The key must be the encoding of that public key. Any leaf of the key verifies. -/
theorem leanXmssVerify_xmssSign {leaves : KeyLeaves} {privkey : Bytes32} {leafIndex : UInt64}
    {message : Vector UInt8 40} {signature : XMSSSignature} {pubkey : XMSSPubkey}
    (registered : bytesOfVector pubkey = encodePublicKey (publicKey privkey leaves))
    (signed : xmssSign leaves privkey leafIndex message = .ok signature) :
    leanXmssVerify pubkey message signature = true := by
  unfold xmssSign at signed
  split at signed
  · split at signed
    · rename_i sig signs
      cases signed
      unfold leanXmssVerify
      -- The key and the signature decode to what the signer made.
      have bytes : bytesOfVector ((signatureBytes sig).cast (by decide) : XMSSSignature) =
          encodeSignature sig := by
        rw [← packBytes_signatureBytes]
        rfl
      rw [registered, decodePublicKey_encodePublicKey, bytes, decodeSignature_encodeSignature]
      exact verify_sign signs
    · cases signed
  · cases signed

/-- The leanXMSS signature of an object at an epoch verifies on the signing root of its check.

The signer reads the domain in its state `signer`, and the check reads it in `state`.

Every signature that the signer returns verifies, at any leaf that it accepts. -/
theorem xmssSignAtEpoch_verifies {α : Type} [SszType α] {config : Config}
    {signer state : BeaconState preset fork} {domainType : DomainType} {epoch : Epoch} {object : α}
    {leaves : KeyLeaves} {privkey : Bytes32} {leafIndex : UInt64} {signature : XMSSSignature}
    {pubkey : XMSSPubkey}
    -- The two states read the same fork version at the epoch.
    (version : signer.forkVersions.versionAt epoch = state.forkVersions.versionAt epoch)
    -- The two states have the same genesis validators root.
    (chain : signer.genesisValidatorsRoot = state.genesisValidatorsRoot)
    -- The key is the encoding of the signer's public key.
    (registered : bytesOfVector pubkey = encodePublicKey (publicKey privkey leaves))
    -- The signer signs the object with the result `signature`.
    (signed : xmssSignAtEpoch config signer domainType epoch object leaves privkey leafIndex =
      .ok signature) :
    -- The object has a signing root, and the signature verifies on it.
    ∃ root, signingRootAtEpoch config state domainType epoch object = .ok root ∧
      leanXmssVerify pubkey (pqSigningMessage root) signature = true := by
  obtain ⟨domain, domained, signed⟩ := bind_ok_iff.mp signed
  obtain ⟨root, rooted, signs⟩ := bind_ok_iff.mp signed
  rw [mapError_ok_iff] at domained rooted signs
  -- The domain reads only the version at the epoch and the genesis validators root.
  have same : getDomain config state domainType (some epoch) =
      getDomain config signer domainType (some epoch) := by
    simp only [getDomain, Option.getD_some, version, chain]
  refine ⟨root, ?_, leanXmssVerify_xmssSign registered signs⟩
  simp [signingRootAtEpoch, same, domained, rooted, bind, Except.bind, Except.mapError]

/-- From Izar, the honest proposer's block signature verifies.

This discharges `HonestXmssBlockSignature` for a block that `getBlockXmssSignature` signs.

The state must register the encoding of the signer's public key for the proposer.

The slot of the block must be in the epoch of the state. Any leaf of the key verifies. -/
theorem honestXmssBlockSignature_of_getBlockXmssSignature {config : Config}
    {state : BeaconState preset fork} {block : BeaconBlock preset fork} {leaves : KeyLeaves}
    -- The fork is Izar or later.
    {privkey : Bytes32} {leafIndex : UInt64} {signature : XMSSSignature} (pq : .izar ≤ fork)
    -- The state registers the encoding of the signer's public key for the proposer.
    (registered : bytesOfVector (getValidatorXmssPubkey state (Nat.le_trans (by decide) pq)
      block.proposerIndex) = encodePublicKey (publicKey privkey leaves))
    -- The slot of the block is in the current epoch of the state.
    (current : computeEpochAtSlot preset block.slot = getCurrentEpoch state)
    -- The signer signs the block with the result `signature`.
    (signed : getBlockXmssSignature config state pq block leaves privkey leafIndex =
      .ok signature) :
    -- The signature of the block verifies under the registered key.
    HonestXmssBlockSignature config state pq block signature := by
  unfold getBlockXmssSignature at signed
  rw [current] at signed
  -- The signing root of the block at the current epoch, and the check of its signature.
  obtain ⟨root, rootOf, verifies⟩ := xmssSignAtEpoch_verifies rfl rfl registered signed
  obtain ⟨domain, domained, rooted⟩ := bind_ok_iff.mp rootOf
  rw [mapError_ok_iff] at domained rooted
  exact ⟨domain, root, domained, rooted, verifies⟩

/-- From Izar, the honest attester's signature of attestation data verifies.

The signer signs from its state `signer`, and the check reads the state `state`.

Every signature that the signer returns verifies, at any leaf that it accepts. -/
theorem getAttestationXmssSignature_verifies {config : Config}
    {signer state : BeaconState preset fork}
    {data : AttestationData} {attesterIndex : ValidatorIndex} {leaves : KeyLeaves}
    -- The fork is Izar or later.
    {privkey : Bytes32} {leafIndex : UInt64} {signature : XMSSSignature} (izar : .izar ≤ fork)
    -- The two states read the same fork version at the target epoch.
    --
    -- Take `ChainStep` runs from one Phase 0 genesis that `initializeBeaconStateFromEth1` builds.
    --
    -- When they reach both states at this fork, `forkVersions_eq_of_fork` gives this.
    (version : signer.forkVersions.versionAt data.target.epoch =
      state.forkVersions.versionAt data.target.epoch)
    -- The two states have the same genesis validators root.
    --
    -- `genesisValidatorsRoot_chainSteps`, on a run from one genesis to each state, gives this.
    (chain : signer.genesisValidatorsRoot = state.genesisValidatorsRoot)
    -- The key read for the attester is the encoding of the signer's public key.
    --
    -- An index with no validator reads the zero key.
    (registered : bytesOfVector (getValidatorXmssPubkey state (Nat.le_trans (by decide) izar)
      attesterIndex) = encodePublicKey (publicKey privkey leaves))
    -- The signer signs the data with the result `signature`.
    (signed : getAttestationXmssSignature config signer izar data leaves privkey leafIndex =
      .ok signature) :
    -- The data has a signing root at its target epoch, and the signature verifies on it.
    ∃ root, signingRootAtEpoch config state DOMAIN_BEACON_ATTESTER data.target.epoch data =
        .ok root ∧
      leanXmssVerify (getValidatorXmssPubkey state (Nat.le_trans (by decide) izar) attesterIndex)
        (pqSigningMessage root) signature = true := by
  exact xmssSignAtEpoch_verifies version chain registered signed

/-- From Izar, an honest payload committee member's signature passes the check of its vote.

The signer signs from its state `signer`, and the check reads the state `state`.

Every signature that the signer returns verifies, at any leaf that it accepts. -/
theorem isValidForkSignatureAtSlot_getPayloadAttestationMessageXmssSignature {config : Config}
    {signer state : BeaconState preset fork} {message : PayloadAttestationMessage fork}
    {leaves : KeyLeaves} {privkey : Bytes32} {leafIndex : UInt64}
    -- The check reads no BLS key, so `pubkey` is any key, and the fork is Izar or later.
    {pubkey : Cryptography.Bls.BLSPubkey} (izar : .izar ≤ fork)
    -- The two states read the same fork version at the epoch of the vote.
    --
    -- Take `ChainStep` runs from one Phase 0 genesis that `initializeBeaconStateFromEth1` builds.
    --
    -- When they reach both states at this fork, `forkVersions_eq_of_fork` gives this.
    (version : signer.forkVersions.versionAt (computeEpochAtSlot preset message.data.slot) =
      state.forkVersions.versionAt (computeEpochAtSlot preset message.data.slot))
    -- The two states have the same genesis validators root.
    --
    -- `genesisValidatorsRoot_chainSteps`, on a run from one genesis to each state, gives this.
    (chain : signer.genesisValidatorsRoot = state.genesisValidatorsRoot)
    -- The key read for the member is the encoding of the signer's public key.
    --
    -- An index with no validator reads the zero key.
    (registered : bytesOfVector (getValidatorXmssPubkey state (Nat.le_trans (by decide) izar)
      message.validatorIndex) = encodePublicKey (publicKey privkey leaves))
    -- The message carries the signature that the signer makes for its data.
    (signed : getPayloadAttestationMessageXmssSignature config signer izar message leaves
      privkey leafIndex = .ok (message.xmssSignature izar)) :
    -- The check of the signature passes.
    isValidForkSignatureAtSlot config .bls state DOMAIN_PTC_ATTESTER message.data.slot message.data
      pubkey message.validatorIndex message.signature message.xmssSignature = .ok true := by
  obtain ⟨root, rootOf, verifies⟩ := xmssSignAtEpoch_verifies version chain registered signed
  simp only [isValidForkSignatureAtSlot, isValidForkSignatureAtEpoch, rootOf, izar, ↓reduceDIte,
    SignatureChecks.bls, verifies, bind, Except.bind, pure, Except.pure]

/-- From Izar, a signed payload vote for the current slot passes the wire checks.

Izar fork choice, `on_payload_attestation_message`, checks the signer directly. -/
theorem validatePtcMessage_getPayloadAttestationMessageXmssSignature
    {config : Config} {store : Store preset fork} {state : BeaconState preset fork}
    {message : PayloadAttestationMessage fork} {leaves : KeyLeaves} {privkey : Bytes32}
    -- The fork is Izar or later, where a leanXMSS key signs.
    {leafIndex : UInt64} (izar : .izar ≤ fork)
    -- The message carries the signature that the validator makes under the state of the check.
    (signed : getPayloadAttestationMessageXmssSignature config state izar message leaves
      privkey leafIndex = .ok (message.xmssSignature izar))
    -- The registry holds the validator of the message.
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    -- Its registered key is the encoding of the signer's public key.
    (registered : bytesOfVector validator.xmssPubkey = encodePublicKey (publicKey privkey leaves))
    -- The message is for the current slot.
    (current : store.getCurrentSlot config = .ok message.data.slot) :
    -- The slot and signature checks pass.
    store.validatePtcMessage config .bls state message = .ok () := by
  -- The check reads the same domain and signing root as the signer.
  obtain ⟨root, rootOf, verifies⟩ := xmssSignAtEpoch_verifies rfl rfl registered signed
  obtain ⟨domain, domained, rooted⟩ := bind_ok_iff.mp rootOf
  rw [mapError_ok_iff] at domained rooted
  simp [Store.validatePtcMessage, current, izar, isValidPtcMessageXmssSignature, domained,
    rooted, found, SignatureChecks.bls, verifies, Except.mapError, bind, Except.bind,
    pure, Except.pure]

/-- From Izar, the handler reaches the write at every seat of the signed vote's sender.

The write itself needs vote arrays for the block. -/
theorem onPayloadAttestationMessage_getPayloadAttestationMessageXmssSignature
    {config : Config} {store : Store preset fork} {state : BeaconState preset fork}
    {message : PayloadAttestationMessage fork} {leaves : KeyLeaves} {privkey : Bytes32}
    -- The fork is Izar or later, where a leanXMSS key signs.
    {leafIndex : UInt64} (izar : .izar ≤ fork)
    -- The message names a known block, whose state is `state`.
    (known : store.blockStates[message.data.beaconBlockRoot]? = some state)
    -- The message is for the slot of that block.
    (atSlot : message.data.slot = state.slot) {ptc : PayloadTimelinessCommittee preset fork}
    -- The block state gives that slot the committee `ptc`.
    (seated : getPtc config state (Nat.le_trans (by decide) izar) message.data.slot = .ok ptc)
    -- The validator holds a seat in it.
    (member : message.validatorIndex ∈ ptc.toList)
    -- The message carries the signature that the validator makes under the state of the check.
    (signed : getPayloadAttestationMessageXmssSignature config state izar message leaves
      privkey leafIndex = .ok (message.xmssSignature izar))
    -- The registry holds the validator of the message.
    {validator : Validator} (found : getValidator state message.validatorIndex = .ok validator)
    -- Its registered key is the encoding of the signer's public key.
    (registered : bytesOfVector validator.xmssPubkey = encodePublicKey (publicKey privkey leaves))
    -- The message is for the current slot.
    (current : store.getCurrentSlot config = .ok message.data.slot) :
    -- The call reduces to recording the votes at each position of the validator.
    store.onPayloadAttestationMessage config .bls (Nat.le_trans (by decide) izar) message false =
      store.recordPtcVotes (Nat.le_trans (by decide) izar) message.data
        (ptcPositions ptc message.validatorIndex) := by
  -- One seat rules out the handler's empty list of positions.
  obtain ⟨index, inside, seat⟩ := List.getElem_of_mem member
  have position : (⟨index, by simpa using inside⟩ : Fin (ptcSize preset fork).toNat) ∈
      ptcPositions ptc message.validatorIndex := by simp [ptcPositions, ← seat]
  obtain ⟨first, rest, positions⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem position)
  have valid := validatePtcMessage_getPayloadAttestationMessageXmssSignature (store := store)
    izar signed found registered current
  have stateOk : store.blockState message.data.beaconBlockRoot = .ok state := by
    simp [Store.blockState, known, pure, Except.pure]
  rw [atSlot] at seated
  simp only [Store.onPayloadAttestationMessage, stateOk, atSlot, seated, positions, valid,
    bind, Except.bind, ne_eq, not_true_eq_false, ↓reduceIte, Except.mapError, List.isEmpty_cons,
    Bool.false_and, Bool.false_eq_true]

/-- From Izar, preferences signed by their proposer pass the check of their signature.

The signer signs from its state `signer`, and the check reads the state `state`.

Every signature that the signer returns verifies, at any leaf that it accepts. -/
theorem isValidProposerPreferencesSignature_of_xmssSign {config : Config}
    -- The proposer signs from a state of any fork on the chain.
    --
    -- For the epoch after the upgrade epoch, its head state may still be at the fork before Izar.
    --
    -- Izar validator guide, §Broadcasting `SignedProposerPreferences`: none for the upgrade epoch.
    {signerFork : Base.Fork} {signer : BeaconState preset signerFork}
    {state : BeaconState preset fork} {signed : SignedProposerPreferences fork}
    {validator : Validator} {leaves : KeyLeaves} {privkey : Bytes32} {leafIndex : UInt64}
    -- The fork is Izar or later.
    (izar : .izar ≤ fork)
    -- The two states have the same genesis validators root.
    --
    -- `genesisValidatorsRoot_chainSteps`, on a run from one genesis to each state, gives this.
    (chain : signer.genesisValidatorsRoot = state.genesisValidatorsRoot)
    -- The registry holds the validator of the preferences.
    (found : getValidator state signed.message.validatorIndex = .ok validator)
    -- Its registered key is the encoding of the signer's public key.
    (registered : bytesOfVector validator.xmssPubkey = encodePublicKey (publicKey privkey leaves))
    -- The preferences carry the signature that the signer makes for them.
    (signedBy : getProposerPreferencesXmssSignature config signer signed.message leaves privkey
      leafIndex = .ok (signed.xmssSignature izar)) :
    -- The check of the signature passes.
    isValidProposerPreferencesSignature config .bls state signed = .ok true := by
  obtain ⟨root, rooted, signs⟩ := bind_ok_iff.mp signedBy
  rw [mapError_ok_iff] at rooted signs
  -- The root reads the version from the config, and only the genesis root from the state.
  have checked : proposerPreferencesSigningRoot config state signed.message = .ok root := by
    simpa only [proposerPreferencesSigningRoot, chain] using rooted
  simp only [isValidProposerPreferencesSignature, izar, ↓reduceDIte, found, checked,
    SignatureChecks.bls, leanXmssVerify_xmssSign registered signs, Except.mapError, bind,
    Except.bind, pure, Except.pure]

/-- From Izar, the signed preferences carry the head's dependent root and the given values.

The signer, store and check are at one fork, as in `getSignedProposerPreferencesXmss`.

Izar validator guide, `get_signed_proposer_preferences`. -/
theorem getSignedProposerPreferencesXmss_ok {config : Config}
    {store : Store preset fork} {signer state : BeaconState preset fork} {headRoot : Root}
    {proposalSlot : Slot} {validatorIndex : ValidatorIndex} {feeRecipient : ExecutionAddress}
    {targetGasLimit : UInt64} {leaves : KeyLeaves} {privkey : Bytes32} {leafIndex : UInt64}
    -- The fork is Izar or later, where a leanXMSS key signs.
    {signed : SignedProposerPreferences fork} (izar : .izar ≤ fork)
    -- The validator makes and signs the preferences from the state of the signer.
    (made : getSignedProposerPreferencesXmss config store signer izar headRoot proposalSlot
      validatorIndex feeRecipient targetGasLimit leaves privkey leafIndex = .ok signed)
    -- In the state of the check, the registry holds the validator.
    {validator : Validator} (registered : getValidator state validatorIndex = .ok validator)
    -- Its registered key is the encoding of the signer's public key.
    (keyed : bytesOfVector validator.xmssPubkey = encodePublicKey (publicKey privkey leaves))
    -- The two states have the same genesis validators root.
    (sameChain : signer.genesisValidatorsRoot = state.genesisValidatorsRoot) :
    -- The head gives the dependent root of the preferences for the proposal epoch.
    store.getShufflingDependentRoot headRoot (computeEpochAtSlot preset proposalSlot) =
        .ok signed.message.dependentRoot ∧
      -- The proposal slot, the validator, the fee recipient and the gas limit are the given ones.
      signed.message.proposalSlot = proposalSlot ∧
      signed.message.validatorIndex = validatorIndex ∧
      signed.message.feeRecipient = feeRecipient ∧
      signed.message.targetGasLimit = targetGasLimit ∧
      -- The preferences pass the check of their signature.
      isValidProposerPreferencesSignature config .bls state signed = .ok true := by
  -- The duty reads the root before it builds and signs the preferences.
  obtain ⟨dependentRoot, rooted, made⟩ := bind_ok_iff.mp made
  rw [mapError_ok_iff] at rooted
  obtain ⟨signature, signedBy, made⟩ := bind_ok_iff.mp made
  simp only [pure, Except.pure, Except.ok.injEq] at made
  subst made
  exact ⟨rooted, rfl, rfl, rfl, rfl,
    isValidProposerPreferencesSignature_of_xmssSign izar sameChain registered keyed signedBy⟩

/-- From Izar, a bid signed with the key of its builder passes the check of its signature.

Every signature that the signer returns verifies, at any leaf that it accepts. -/
theorem verifyExecutionPayloadBidSignature_of_xmssSign {config : Config}
    -- The builder signs from a state of any fork on the chain, such as the last before Izar.
    {signerFork : Base.Fork} {signer : BeaconState preset signerFork}
    {state : BeaconState preset fork} {signed : SignedExecutionPayloadBid preset fork}
    {key : XMSSPubkey} {leaves : KeyLeaves} {privkey : Bytes32} {leafIndex : UInt64}
    -- The fork of the bid is Izar or later.
    (izar : .izar ≤ fork)
    -- The checking state registers `key` for the builder of the bid.
    (found : getBuilderXmssPubkey state (Nat.le_trans (by decide) izar)
      signed.message.builderIndex = .ok key)
    -- That key is the encoding of the signer's public key.
    (registered : bytesOfVector key = encodePublicKey (publicKey privkey leaves))
    -- The two states have the same genesis validators root.
    --
    -- `genesisValidatorsRoot_chainSteps`, on a run from one genesis to each state, gives this.
    (chain : signer.genesisValidatorsRoot = state.genesisValidatorsRoot)
    -- The checking state gives its current epoch the version that the fork schedule gives the bid.
    --
    -- `Run.versionAt_currentEpoch_of_genesis` gives this on a run, for a bid of the current epoch.
    (scheduled : state.forkVersions.versionAt (getCurrentEpoch state) =
      config.computeForkVersion (computeEpochAtSlot preset signed.message.slot))
    -- The bid carries the signature that the builder makes for it from `signer`.
    (signedBy : getExecutionPayloadBidXmssSignature config signer signed.message izar leaves privkey
      leafIndex = .ok (signed.xmssSignature izar)) :
    -- The check of the signature passes.
    verifyExecutionPayloadBidSignature config .bls state (Nat.le_trans (by decide) izar) signed =
      .ok true := by
  obtain ⟨root, rooted, signs⟩ := bind_ok_iff.mp signedBy
  rw [mapError_ok_iff] at rooted signs
  -- The bid is signed under the scheduled version, and checked under the version of the state.
  have checked := builderSigningRoot_bid chain scheduled (liftSsz_ok.mp rooted)
  simp only [verifyExecutionPayloadBidSignature, checked, izar, ↓reduceDIte, liftAccessor, found,
    SignatureChecks.bls, leanXmssVerify_xmssSign registered signs, Except.mapError, bind,
    Except.bind, pure, Except.pure]

/-- From Izar, a signer's envelope passes the check in the state that the signer signs from.

That state is the node's after the block that the envelope names.

A self-build envelope is signed with the latest proposer's key, unlike the self-build bid. -/
theorem verifyExecutionPayloadEnvelopeSignature_of_xmssSign {config : Config}
    {state : BeaconState preset fork} {signed : SignedExecutionPayloadEnvelope preset fork}
    {key : XMSSPubkey} {leaves : KeyLeaves} {privkey : Bytes32} {leafIndex : UInt64}
    -- The fork of the envelope is Izar or later.
    (izar : .izar ≤ fork)
    -- The state registers `key` for the signer: the proposer for a self-build, else the builder.
    (found :
      -- For a self-build, that is the proposer of the latest block.
      (signed.message.builderIndex = BUILDER_INDEX_SELF_BUILD ∧ ∃ proposer,
          getValidator state state.latestBlockHeader.proposerIndex = .ok proposer ∧
            proposer.xmssPubkey = key) ∨
        -- Else it is the builder that the envelope names.
        (signed.message.builderIndex ≠ BUILDER_INDEX_SELF_BUILD ∧
          getBuilderXmssPubkey state (Nat.le_trans (by decide) izar) signed.message.builderIndex =
            .ok key))
    -- That key is the encoding of the signer's public key.
    (registered : bytesOfVector key = encodePublicKey (publicKey privkey leaves))
    -- The envelope carries the signature made for it from the state that checks it.
    (signedBy : getExecutionPayloadEnvelopeXmssSignature config state izar signed.message leaves
      privkey leafIndex = .ok (signed.xmssSignature izar)) :
    -- The check of the signature passes.
    verifyExecutionPayloadEnvelopeSignature config .bls state (Nat.le_trans (by decide) izar)
      signed = .ok true := by
  obtain ⟨root, rooted, signs⟩ := bind_ok_iff.mp signedBy
  rw [mapError_ok_iff] at rooted signs
  -- The check looks up the key of the signer, then computes the same signing root.
  rcases found with ⟨self, proposer, got, same⟩ | ⟨other, got⟩
  · simp only [verifyExecutionPayloadEnvelopeSignature, izar, ↓reduceDIte, self, ↓reduceIte, got,
      liftAccessor, Except.mapError, Except.map, same, rooted, SignatureChecks.bls,
      leanXmssVerify_xmssSign registered signs, bind, Except.bind, pure, Except.pure]
  · simp only [verifyExecutionPayloadEnvelopeSignature, izar, ↓reduceDIte, other, ↓reduceIte, got,
      liftAccessor, Except.mapError, rooted, SignatureChecks.bls,
      leanXmssVerify_xmssSign registered signs, bind, Except.bind, pure, Except.pure]

end EthLib.Consensus
