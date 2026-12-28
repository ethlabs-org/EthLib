module

public import EthLib.Consensus.Proofs.Gossip.Attestation
public import EthLib.Consensus.Proofs.Gossip.Bid
public import EthLib.Consensus.Proofs.Gossip.Block
public import EthLib.Consensus.Proofs.Gossip.Payload
public import EthLib.Consensus.Proofs.Gossip.ProposerPreferences
public import EthLib.Consensus.Proofs.HonestXmssSigner

/-!
# Proofs: gossip accepts an honest leanXMSS message by its other checks alone

The signature that an honest signer makes passes the signature check of its topic.

So its message is valid exactly when the other checks pass, once the reads they need succeed.

A signer signs from its own state `signer`, and the topic reads the state of the node.

The theorems read the real signature checks, `SignatureChecks.bls`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Xmss.SingleTree Networking.Gossip
  Networking.Gossip.ValidationResult

variable {preset : Preset} {fork : Fork} {config : Config} {seen : Seen}
  {store : Store preset fork} {currentTimeMs : UInt64} {leaves : KeyLeaves} {privkey : Bytes32}
  {leafIndex : UInt64}

/-- An honest attester's single attestation is valid exactly when every other check passes.

The schedule selects `Fork.pq` from `IZAR_FORK_EPOCH` on, and the topic runs this check there.

The check of the intermediate `Fork.izar`, `validateSingleAttestationIzar`, has no such theorem yet.

The fork schedule never names that fork (`Config.forkAtEpoch_ne_izar`). -/
theorem validateSingleAttestationPq_eq_accept_of_xmssSign
    -- The fork is the last one, from `IZAR_FORK_EPOCH` on.
    {statuses : PayloadStatuses} {subnetId : UInt64} {pq : .pq ≤ fork}
    {attestation : SingleAttestationPq} {signer state head : BeaconState preset fork}
    {next : Epoch} {time ancestry : ValidationResult} {committee : Array ValidatorIndex}
    {attester : Validator}
    -- The state after the head of the store is `head`.
    (headOf : gossipHeadState config store = .ok head)
    -- The target epoch plus one is `next`, with no overflow.
    (nextOf : addChecked attestation.data.target.epoch 1 = .ok next)
    -- The head state, advanced to the target epoch when it is earlier, is `state`.
    (advanced : gossipStateAtEpoch config .bls head attestation.data.target.epoch = .ok state)
    -- The checks of the clock on the slot of the vote give `time`.
    (clock : voteTimeOutcome config store attestation.data.slot currentTimeMs
      "attestation slot is from a future slot"
      "attestation epoch is not current or previous epoch" = .ok time)
    -- The committee of the vote in `state` is `committee`.
    (committeeOf : getBeaconCommittee state attestation.data.slot attestation.committeeIndex =
      .ok committee)
    -- The attester index of the vote names `attester` in `state`.
    (found : getValidator state attestation.attesterIndex = .ok attester)
    -- The registered key of the attester is the encoding of the signer's public key.
    (registered : bytesOfVector attester.xmssPubkey = encodePublicKey (publicKey privkey leaves))
    -- The state of the signer and `state` read the same fork version at the target epoch.
    (version : signer.forkVersions.versionAt attestation.data.target.epoch =
      state.forkVersions.versionAt attestation.data.target.epoch)
    -- The state of the signer and `state` have the same genesis validators root.
    (chain : signer.genesisValidatorsRoot = state.genesisValidatorsRoot)
    -- The attestation carries the signature that the signer makes for its data.
    (signed : getAttestationXmssSignature config signer (Nat.le_trans (by decide) pq)
      attestation.data leaves privkey leafIndex = .ok attestation.signature)
    -- The checks of the ancestors and of the payload give `ancestry`.
    (ancestryOf : voteOutcome store statuses attestation.data = .ok ancestry) :
    -- The attestation is accepted exactly when all the facts below hold.
    validateSingleAttestationPq config .bls seen store statuses pq attestation currentTimeMs
        subnetId =
        .ok accept ↔
      -- No valid attestation of its attester for its target epoch was seen yet.
      (attestation.data.target.epoch, attestation.attesterIndex) ∉
          seen.attestationValidatorEpochs ∧
        -- The index in its data is valid at the fork.
        isValidDataIndex fork attestation.data.index = true ∧
        -- The store holds the block of the vote.
        attestation.data.beaconBlockRoot ∈ store.blocks ∧
        -- The store holds the state of that block.
        attestation.data.beaconBlockRoot ∈ store.blockStates ∧
        -- The committee index is below the number of committees of a slot.
        attestation.committeeIndex <
          getCommitteeCountPerSlot state attestation.data.target.epoch ∧
        -- The subnet is the only one, number 0.
        0 = subnetId ∧
        -- The clock allows the slot and the epoch of the vote.
        time = accept ∧
        -- The target epoch is the epoch of the slot.
        attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot ∧
        -- The target epoch is the upgrade epoch or later.
        config.IZAR_FORK_EPOCH ≤ attestation.data.target.epoch ∧
        -- The target epoch is not before the previous epoch of the head state.
        ¬ next < getCurrentEpoch head ∧
        -- The attester is a member of the committee.
        attestation.attesterIndex ∈ committee ∧
        -- The checks of the ancestors and of the payload pass.
        ancestry = accept := by
  obtain ⟨root, rootOf, verifies⟩ := getAttestationXmssSignature_verifies
    (attesterIndex := attestation.attesterIndex) (Nat.le_trans (by decide) pq) version chain
    (by simpa only [getValidatorXmssPubkey, getValidator_eq_ok_iff.mp found] using registered)
    signed
  -- The key that the state gives for the index is the registered key of the attester.
  simp only [getValidatorXmssPubkey, getValidator_eq_ok_iff.mp found] at verifies
  rw [validateSingleAttestationPq_eq_accept headOf nextOf advanced clock committeeOf found rootOf
    verifies ancestryOf]
  simp only [true_and]

/-- An honest committee member's payload vote is valid exactly when every other check passes. -/
theorem validatePayloadAttestationMessage_eq_accept_of_xmssSign
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {message : PayloadAttestationMessage fork} {current : Bool}
    {block : BeaconBlock preset fork} {blockState signer state : BeaconState preset fork}
    {validator : Validator} {committee : PayloadTimelinessCommittee preset fork}
    -- The fork is Izar or later.
    (izar : .izar ≤ fork)
    -- The clock gives `current`: whether it is in the slot of the vote, up to the disparity.
    (clock : store.isCurrentSlot config message.data.slot currentTimeMs = .ok current)
    -- The store holds `block` for the block root of the vote.
    (known : store.blocks[message.data.beaconBlockRoot]? = some block)
    -- The store holds `blockState` as the state after that block.
    (held : store.blockStates[message.data.beaconBlockRoot]? = some blockState)
    -- The state after the head of the store is `state`.
    (head : store.getHeadState config = .ok state)
    -- The validator index of the vote names `validator` in `state`.
    (found : state.validators.data[message.validatorIndex.toNat]? = some validator)
    -- The payload timeliness committee of the slot of the vote, in `state`, is `committee`.
    (seated : getPtc config state gloas message.data.slot = .ok committee)
    -- The registered key of the validator is the encoding of the signer's public key.
    (registered : bytesOfVector validator.xmssPubkey = encodePublicKey (publicKey privkey leaves))
    -- The state of the signer and `state` read the same fork version at its epoch.
    (version : signer.forkVersions.versionAt (computeEpochAtSlot preset message.data.slot) =
      state.forkVersions.versionAt (computeEpochAtSlot preset message.data.slot))
    -- The state of the signer and `state` have the same genesis validators root.
    (chain : signer.genesisValidatorsRoot = state.genesisValidatorsRoot)
    -- The vote carries the signature that the signer makes for its data.
    (signed : getPayloadAttestationMessageXmssSignature config signer izar message leaves
      privkey leafIndex = .ok (message.xmssSignature izar)) :
    -- The vote is accepted exactly when all the facts below hold.
    validatePayloadAttestationMessage config .bls seen store gloas message currentTimeMs =
        .ok accept ↔
      -- The epoch of its slot is at least the epoch floor of the fork.
      payloadAttestationEpochFloor config fork ≤ computeEpochAtSlot preset message.data.slot ∧
        -- No valid vote of its member at its slot was seen yet.
        (message.data.slot, message.validatorIndex) ∉ seen.payloadAttestationValidators ∧
        -- The clock is in its slot.
        current = true ∧
        -- The block is at the slot of the vote.
        block.slot = message.data.slot ∧
        -- Its validator index is in `committee`.
        message.validatorIndex ∈ committee.toList := by
  have valid := isValidForkSignatureAtSlot_getPayloadAttestationMessageXmssSignature
    (pubkey := validator.pubkey) izar version chain
    (by simpa only [getValidatorXmssPubkey, found] using registered) signed
  rw [validatePayloadAttestationMessage_eq_accept clock known held head found seated valid]
  simp only [and_true]

/-- An honest proposer's preferences are valid exactly when every other check passes. -/
theorem validateProposerPreferences_eq_accept_of_xmssSign
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {signed : SignedProposerPreferences fork}
    {past future possible : Bool} {start dependentSlot : Slot} {block : BeaconBlock preset fork}
    {dependentState state : BeaconState preset fork} {proposer : ValidatorIndex}
    {validator : Validator} {signerFork : Fork} {signer : BeaconState preset signerFork}
    -- The fork is Izar or later.
    (izar : .izar ≤ fork)
    -- The clock gives `past`: whether the proposal slot started more than the disparity ago.
    (clockPast : store.isPastSlot config signed.message.proposalSlot currentTimeMs = .ok past)
    -- The first slot of the lookahead of the epoch of the proposal slot is `start`.
    (started : computeShufflingLookaheadStartSlot preset
      (computeEpochAtSlot preset signed.message.proposalSlot) = .ok start)
    -- The clock gives `future`: whether `start` begins more than the disparity after the clock.
    (clockFuture : store.isFutureSlot config start currentTimeMs = .ok future)
    -- The store holds `block` for the dependent root.
    (known : store.blocks[signed.message.dependentRoot]? = some block)
    -- The store holds `dependentState` as the state after that block.
    (held : store.blockStates[signed.message.dependentRoot]? = some dependentState)
    -- The dependent slot of the epoch of the proposal slot is `dependentSlot`.
    (dependent : computeShufflingDependentSlot preset
      (computeEpochAtSlot preset signed.message.proposalSlot) = .ok dependentSlot)
    -- The check that the dependent root is a possible dependent block gives `possible`.
    (checked : store.isValidDependentRoot config signed.message.dependentRoot dependentSlot =
      .ok possible)
    -- The state `dependentState`, advanced to `start` when it is earlier, is `state`.
    (advanced : lookaheadState config .bls dependentState start = .ok state)
    -- The lookahead of `state` from `start` names `proposer` for the proposal slot.
    (named : lookaheadProposer state (Nat.le_trans (by decide) gloas) start
      signed.message.proposalSlot = .ok proposer)
    -- The validator index of the preferences names `validator` in `state`.
    (found : getValidator state signed.message.validatorIndex = .ok validator)
    -- The registered key of the validator is the encoding of the signer's public key.
    (registered : bytesOfVector validator.xmssPubkey = encodePublicKey (publicKey privkey leaves))
    -- The state of the signer and `state` have the same genesis validators root.
    (chain : signer.genesisValidatorsRoot = state.genesisValidatorsRoot)
    -- The preferences carry the signature that the signer makes for them.
    (signedBy : getProposerPreferencesXmssSignature config signer signed.message leaves privkey
      leafIndex = .ok (signed.xmssSignature izar)) :
    -- The preferences are accepted exactly when all the facts below hold.
    validateProposerPreferences config .bls seen store gloas signed currentTimeMs = .ok accept ↔
      -- No valid preferences for their proposal slot and dependent root were seen yet.
      seen.proposerPreferencesFor
          (signed.message.proposalSlot, signed.message.dependentRoot) = none ∧
        -- The epoch of the proposal slot is at least the Gloas fork epoch.
        config.GLOAS_FORK_EPOCH ≤ computeEpochAtSlot preset signed.message.proposalSlot ∧
        -- That epoch is not an upgrade epoch that the topic ignores.
        proposalAtUpgrade config fork
          (computeEpochAtSlot preset signed.message.proposalSlot) = false ∧
        -- The proposal slot did not start more than the disparity ago.
        past = false ∧
        -- The slot `start` begins at most the disparity after the clock.
        future = false ∧
        -- The dependent block is at a slot at most `dependentSlot`.
        block.slot ≤ dependentSlot ∧
        -- The dependent block is a possible dependent block.
        possible = true ∧
        -- The validator of the preferences is `proposer`.
        proposer = signed.message.validatorIndex := by
  rw [validateProposerPreferences_eq_accept clockPast started clockFuture known held dependent
    checked advanced named
    (isValidProposerPreferencesSignature_of_xmssSign izar chain found registered signedBy)]
  simp only [and_true]

/-- A signer's own envelope is valid exactly when every other check passes, from Izar.

The signer signs from `state`, the state that the store holds for the block of the envelope. -/
theorem validateExecutionPayloadEnvelope_eq_accept_of_xmssSign
    -- The fork is Gloas or later, and the block hash of a payload is read by `blockHashOf`.
    {gloas : .glamsterdam ≤ fork} {blockHashOf : BlockHashOf preset fork}
    {signed : SignedExecutionPayloadEnvelope preset fork} {block : BeaconBlock preset fork}
    {state : BeaconState preset fork} {finalizedSlot : Slot} {requestsRoot : Root} {time : UInt64}
    {withdrawalsRoot expectedRoot : Root} {maxGasLimit maxTransactions : UInt64}
    {key : XMSSPubkey}
    -- The fork is Izar or later.
    (izar : .izar ≤ fork)
    -- The store holds `block` for the block root of the envelope.
    (known : store.blocks[signed.message.beaconBlockRoot]? = some block)
    -- The store holds `state` as the state after that block.
    (held : store.blockStates[signed.message.beaconBlockRoot]? = some state)
    -- The first slot of the finalized epoch is `finalizedSlot`.
    (finalized : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The root of the execution requests of the envelope is `requestsRoot`.
    (rooted : Serialization.Ssz.SszType.hashTreeRoot signed.message.executionRequests =
      .ok requestsRoot)
    -- The time of the slot of the block is `time`.
    (timed : computeTimeAtSlot config state.genesisTime block.slot = .ok time)
    -- The root of the withdrawals of the payload is `withdrawalsRoot`.
    (withdrawn : Serialization.Ssz.SszType.hashTreeRoot
      (signed.message.payload.withdrawals (Nat.le_trans (by decide) gloas)) = .ok withdrawalsRoot)
    -- The highest gas limit that the payload of the block may have is `maxGasLimit`.
    (bounded : store.getMaxPayloadGasLimit gloas block = .ok maxGasLimit)
    -- That limit divided by the minimum gas of a transaction is `maxTransactions`.
    (counted : divChecked maxGasLimit config.MIN_TRANSACTION_GAS = .ok maxTransactions)
    -- The root of the withdrawals that `state` expects is `expectedRoot`.
    (expected : Serialization.Ssz.SszType.hashTreeRoot (state.payloadExpectedWithdrawals gloas) =
      .ok expectedRoot)
    -- The state registers `key` for the signer of the envelope.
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
    -- The envelope carries the signature made for it from that state.
    (signedBy : getExecutionPayloadEnvelopeXmssSignature config state izar signed.message leaves
      privkey leafIndex = .ok (signed.xmssSignature izar)) :
    -- The topic accepts the envelope exactly when every check below passes.
    validateExecutionPayloadEnvelope config .bls blockHashOf seen store gloas signed =
        .ok .accept ↔
      -- No valid envelope of its builder for its block was seen yet.
      (signed.message.beaconBlockRoot, signed.message.builderIndex) ∉
          seen.executionPayloadEnvelopes ∧
        -- The slot `finalizedSlot` is at most the slot of the payload.
        finalizedSlot ≤ signed.message.payload.slotNumber gloas ∧
        -- The block is at the slot of the payload.
        block.slot = signed.message.payload.slotNumber gloas ∧
        -- The envelope names the parent root of the block.
        signed.message.parentBeaconBlockRoot = block.parentRoot ∧
        -- The envelope names the builder of the bid of the block.
        signed.message.builderIndex =
          (block.body.signedExecutionPayloadBid gloas).message.builderIndex ∧
        -- The payload has the RANDAO mix of the bid.
        signed.message.payload.prevRandao =
          (block.body.signedExecutionPayloadBid gloas).message.prevRandao ∧
        -- The payload has the gas limit of the bid.
        signed.message.payload.gasLimit =
          (block.body.signedExecutionPayloadBid gloas).message.gasLimit ∧
        -- The payload has the block hash of the bid.
        signed.message.payload.blockHash =
          (block.body.signedExecutionPayloadBid gloas).message.blockHash ∧
        -- The root `requestsRoot` is the execution requests root of the bid.
        requestsRoot = (block.body.signedExecutionPayloadBid gloas).message.executionRequestsRoot ∧
        -- The payload has at most `maxTransactions` transactions.
        signed.message.payload.transactions.data.size ≤ maxTransactions.toNat ∧
        -- The parent hash of the payload is the latest block hash of `state`.
        signed.message.payload.parentHash = state.latestBlockHash gloas ∧
        -- The timestamp of the payload is `time`.
        signed.message.payload.timestamp = time ∧
        -- No transaction of the payload is empty.
        signed.message.payload.hasEmptyTransaction = false ∧
        -- The root `withdrawalsRoot` is `expectedRoot`.
        withdrawalsRoot = expectedRoot ∧
        -- The block hash of the payload is the hash of its header.
        blockHashOf signed.message = some signed.message.payload.blockHash := by
  rw [validateExecutionPayloadEnvelope_eq_accept known held finalized rooted timed withdrawn
    bounded counted expected
    (verifyExecutionPayloadEnvelopeSignature_of_xmssSign izar found registered signedBy)]
  simp only [and_true]

/-- An honest builder's bid is valid exactly when every other check passes.

The builder signs under the scheduled version, and the check reads that of `advanced`. -/
theorem validateExecutionPayloadBid_eq_accept_of_xmssSign
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {signed : SignedExecutionPayloadBid preset fork}
    {timely onHead compatible active covered exiting : Bool} {parent : BeaconBlock preset fork}
    {state advanced : BeaconState preset fork} {lookahead : Epoch} {dependentRoot : Root}
    {preferences : ProposerPreferences} {parentGasLimit due : UInt64} {randao : Bytes32}
    {builder : Builder} {limit : UInt64} {signerFork : Fork}
    {signer : BeaconState preset signerFork}
    -- The fork is Izar or later.
    (izar : .izar ≤ fork)
    -- The test whether the clock is in the slot of the bid or the slot before gives `timely`.
    (clock : store.isCurrentOrNextSlot config signed.message.slot currentTimeMs = .ok timely)
    -- The payload votes of the slot before the slot of the bid are due at `due` ms.
    (deadline : store.previousPayloadAttestationDueMs config signed.message.slot = .ok due)
    -- The store holds the parent block `parent` of the bid.
    (known : store.blocks[signed.message.parentBlockRoot]? = some parent)
    -- The store keeps the state `state` for the parent block.
    (held : store.blockStates[signed.message.parentBlockRoot]? = some state)
    -- The current epoch of `state` plus `MIN_SEED_LOOKAHEAD` is `lookahead`, with no overflow.
    (reach : addChecked (getCurrentEpoch state) preset.MIN_SEED_LOOKAHEAD = .ok lookahead)
    -- The dependent root of the epoch of the bid, on the chain of the parent, is `dependentRoot`.
    (dependent : store.getShufflingDependentRoot signed.message.parentBlockRoot
      (computeEpochAtSlot preset signed.message.slot) = .ok dependentRoot)
    -- The node holds the proposer preferences `preferences` for the slot and that root.
    (preferred : seen.proposerPreferencesFor (signed.message.slot, dependentRoot) =
      some preferences)
    -- A valid envelope's payload with the parent block hash has the gas limit `parentGasLimit`.
    (payload : seen.executionPayloadGasLimitFor signed.message.parentBlockHash =
      some parentGasLimit)
    -- The test whether the gas limit moves from `parentGasLimit` to the target gives `compatible`.
    (gas : isGasLimitTargetCompatible parentGasLimit signed.message.gasLimit
      preferences.targetGasLimit = .ok compatible)
    -- The check of the head branch gives `onHead`.
    (branch : store.isBidCompatibleWithHead config gloas signed.message = .ok onHead)
    -- The RANDAO mix of the current epoch of `state` is `randao`.
    (mix : getRandaoMix state (getCurrentEpoch state) = .ok randao)
    -- Processing the slots up to the slot of the bid takes `state` to `advanced`.
    (slots : processSlots config .bls state signed.message.slot = .ok advanced)
    -- The builder index of the bid names the builder `builder` in `advanced`.
    (found : (advanced.builders gloas).data[signed.message.builderIndex.toNat]? = some builder)
    -- The test whether that builder is active in `advanced` gives `active`.
    (activity : isActiveBuilder advanced gloas signed.message.builderIndex = .ok active)
    -- The bid limit of that builder in `advanced` is `limit`.
    (bidLimit : getBuilderBidLimit advanced gloas signed.message.builderIndex = .ok limit)
    -- The test whether the balance of the builder covers the value of the bid gives `covered`.
    (funds : canBuilderCoverBid advanced gloas signed.message.builderIndex signed.message.value =
      .ok covered)
    -- The check whether the parent payload asks the builder to exit gives `exiting`.
    (exit : builderMayExit store gloas advanced signed.message builder = .ok exiting)
    -- The registered key of the builder is the encoding of the signer's public key.
    (registered : bytesOfVector builder.xmssPubkey = encodePublicKey (publicKey privkey leaves))
    -- The builder signs from a state `signer` with the same genesis validators root.
    (chain : signer.genesisValidatorsRoot = advanced.genesisValidatorsRoot)
    -- The state `advanced` reads at its current epoch the version that the schedule gives the bid.
    (scheduled : advanced.forkVersions.versionAt (getCurrentEpoch advanced) =
      config.computeForkVersion (computeEpochAtSlot preset signed.message.slot))
    -- The bid carries the signature that the builder makes for it from `signer`.
    (signedBy : getExecutionPayloadBidXmssSignature config signer signed.message izar leaves privkey
      leafIndex = .ok (signed.xmssSignature izar)) :
    -- The topic accepts the bid exactly when every check below passes.
    validateExecutionPayloadBid config .bls seen store gloas signed currentTimeMs = .ok accept ↔
      -- The value of the bid beats the best value seen for its slot and parents, if any.
      (seen.bestExecutionPayloadBidFor (signed.message.slot, signed.message.parentBlockHash,
          signed.message.parentBlockRoot)).all (· < signed.message.value) = true ∧
        -- The clock is in the slot of the bid or in the slot before it.
        timely = true ∧
        -- The clock is at or after `due`.
        due ≤ currentTimeMs ∧
        -- The execution payment of the bid is 0.
        signed.message.executionPayment = 0 ∧
        -- The block hash of the bid is not its parent block hash.
        signed.message.blockHash ≠ signed.message.parentBlockHash ∧
        -- The bid commits to at most the most blobs per block at its epoch.
        signed.message.blobKzgCommitments.data.size ≤
          (config.getBlobParameters
            (computeEpochAtSlot preset signed.message.slot)).maxBlobsPerBlock.toNat ∧
        -- The parent block is at an earlier slot than the bid.
        parent.slot < signed.message.slot ∧
        -- The epoch of the bid is at most `lookahead`.
        computeEpochAtSlot preset signed.message.slot ≤ lookahead ∧
        -- The fee recipient of the bid is the one of the preferences.
        signed.message.feeRecipient = preferences.feeRecipient ∧
        -- The gas limit is compatible with the target.
        compatible = true ∧
        -- The bid builds on the branch of the head.
        onHead = true ∧
        -- The RANDAO mix of the bid is `randao`.
        signed.message.prevRandao = randao ∧
        -- The builder is a payload builder.
        builder.version = PAYLOAD_BUILDER_VERSION ∧
        -- The builder is active.
        active = true ∧
        -- The builder has fewer valid bids for the slot and parents than `limit`.
        seen.executionPayloadBidCount (signed.message.slot, signed.message.parentBlockHash,
          signed.message.parentBlockRoot, signed.message.builderIndex) < limit.toNat ∧
        -- The balance of the builder covers the value of the bid.
        covered = true ∧
        -- The parent payload does not ask to exit the builder.
        exiting = false := by
  have key : getBuilderXmssPubkey advanced (Nat.le_trans (by decide) izar)
      signed.message.builderIndex = .ok builder.xmssPubkey := by
    simp [getBuilderXmssPubkey, getBuilder, found, bind, Except.bind, pure, Except.pure]
  rw [validateExecutionPayloadBid_eq_accept clock deadline known held reach dependent preferred
    payload gas branch mix slots found activity bidLimit funds exit
    (verifyExecutionPayloadBidSignature_of_xmssSign izar key registered chain scheduled signedBy)]
  simp only [and_true]

/-- The topic accepts an honest proposer's block exactly when every other check passes. -/
theorem validateGloasBeaconBlock_eq_accept_of_xmssSign
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork} {signed : SignedBeaconBlock preset fork} {future : Bool}
    {finalizedSlot : Slot} {parent : BeaconBlock preset fork}
    {parentState signer state advanced : BeaconState preset fork} {proposer : Validator}
    {finalizedBlock : Root} {expected : ValidatorIndex} {bid : ExecutionPayloadBid preset fork}
    -- The fork is Izar or later.
    (izar : .izar ≤ fork)
    -- The test whether the slot of the block is in the future gives `future`.
    (clock : store.isFutureSlot config signed.message.slot currentTimeMs = .ok future)
    -- The first slot of the finalized epoch is `finalizedSlot`.
    (start : computeStartSlotAtEpoch preset store.finalizedCheckpoint.epoch = .ok finalizedSlot)
    -- The store holds the parent block `parent`.
    (known : store.blocks[signed.message.parentRoot]? = some parent)
    -- The store keeps the state `parentState` for the parent block.
    (parentKnown : store.blockStates[signed.message.parentRoot]? = some parentState)
    -- The state after the head of the fork choice is `state`.
    (head : store.getHeadState config = .ok state)
    -- The proposer index of the block names the validator `proposer` in `state`.
    (found : state.validators.data[signed.message.proposerIndex.toNat]? = some proposer)
    -- The registered key of the proposer is the encoding of the signer's public key.
    (registered : bytesOfVector proposer.xmssPubkey = encodePublicKey (publicKey privkey leaves))
    -- The state of the signer and `state` read the same fork version at the epoch of the block.
    (version : signer.forkVersions.versionAt (computeEpochAtSlot preset signed.message.slot) =
      state.forkVersions.versionAt (computeEpochAtSlot preset signed.message.slot))
    -- The state of the signer and `state` have the same genesis validators root.
    (chain : signer.genesisValidatorsRoot = state.genesisValidatorsRoot)
    -- The block carries the signature that the signer makes for it.
    (signedBy : getBlockXmssSignature config signer izar signed.message leaves privkey leafIndex =
      .ok (signed.xmssSignature izar))
    -- The ancestor of the parent at the first slot of the finalized epoch is `finalizedBlock`.
    (checkpoint : store.getCheckpointBlock signed.message.parentRoot
      store.finalizedCheckpoint.epoch = .ok finalizedBlock)
    -- Processing the slots up to the slot of the block takes `parentState` to `advanced`.
    (slots : processSlots config .bls parentState signed.message.slot = .ok advanced)
    -- The proposer of the slot of the block in `advanced` is `expected`.
    (proposerOf : getBeaconProposerIndex advanced = .ok expected)
    -- The block carries the bid `bid`.
    (bidOf : (signed.message.body.signedExecutionPayloadBid gloas).message = bid) :
    -- The topic accepts the block exactly when every check below passes.
    validateGloasBeaconBlock config .bls seen store gloas signed currentTimeMs = .ok accept ↔
      -- No valid block had its slot and its proposer.
      (signed.message.slot, signed.message.proposerIndex) ∉ seen.proposerSlots ∧
        -- A block of `ATTESTER_SLASHINGS_DISABLED_EPOCH` or later has no attester slashing.
        attesterSlashingsAllowed config signed.message = true ∧
        -- The slot of the block is not in the future.
        future = false ∧
        -- The slot of the block is after `finalizedSlot`.
        finalizedSlot < signed.message.slot ∧
        -- From PQ, the signature counts of the block are within their limits.
        (.pq ≤ fork → hasValidSignatureCounts signed.message.body = true) ∧
        -- From PQ, each attestation has one signature for each set aggregation bit.
        attestationSignaturesMatch signed.message.body = true ∧
        -- From PQ, each slashing attestation has one signature for each attesting index.
        attesterSlashingSignaturesOutcome signed.message.body = accept ∧
        -- If the parent is full, the store holds a verified payload of it.
        (Store.parentPayloadStatus signed.message parent = .full →
          store.isPayloadVerified gloas signed.message.parentRoot = true) ∧
        -- The parent is at an earlier slot than the block.
        parent.slot < signed.message.slot ∧
        -- The root of the finalized checkpoint is `finalizedBlock`.
        finalizedBlock = store.finalizedCheckpoint.root ∧
        -- The bid commits to at most the most blobs per block at the epoch of the block.
        bid.blobKzgCommitments.data.size ≤
          (config.getBlobParameters
            (computeEpochAtSlot preset signed.message.slot)).maxBlobsPerBlock.toNat ∧
        -- The parent block of the bid is the parent of the block.
        bid.parentBlockRoot = signed.message.parentRoot ∧
        -- The proposer of the block is `expected`.
        signed.message.proposerIndex = expected ∧
        -- If the parent is not full, the bid builds on the latest block hash of `advanced`.
        (Store.parentPayloadStatus signed.message parent ≠ .full →
          bid.parentBlockHash = advanced.latestBlockHash gloas) := by
  have key : getValidatorXmssPubkey state (Nat.le_trans (by decide) izar)
      signed.message.proposerIndex = proposer.xmssPubkey := by
    simp only [getValidatorXmssPubkey, found]
  -- The block is signed at the epoch of its slot, where the topic checks the signature.
  obtain ⟨root, rootOf, verifies⟩ := xmssSignAtEpoch_verifies version chain registered signedBy
  have valid : isValidForkSignatureAtSlot config .bls state DOMAIN_BEACON_PROPOSER
      signed.message.slot signed.message proposer.pubkey signed.message.proposerIndex
      signed.signature signed.xmssSignature = .ok true := by
    simp only [isValidForkSignatureAtSlot, isValidForkSignatureAtEpoch, rootOf, izar, ↓reduceDIte,
      key, SignatureChecks.bls, verifies, bind, Except.bind, pure, Except.pure]
  rw [validateGloasBeaconBlock_eq_accept clock start known parentKnown head found valid checkpoint
    slots proposerOf bidOf]
  simp only [true_and]

end EthLib.Consensus
