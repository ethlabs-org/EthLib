module

public import EthLib.Consensus.Transition.Operations
public import EthLib.Consensus.Transition.PqRegistrations

/-!
# `Consensus.Transition.ParentPayload`

From Gloas: the payload of the parent block, which the next block applies.

A block of Gloas carries no payload.

Its builder reveals the payload later, in an envelope, and the next block takes its effects.

That next block names the hash of the parent payload that it builds on, in its own bid.

If that hash is the hash of the parent bid, the parent payload was revealed, and the parent is full.

Otherwise the parent is empty, and its payload has no effect.

A full parent applies its payload, in this order:

* the payment of its builder is settled;
* the requests of its payload run, at the slot of the new block;
* its slot is marked as having a payload, and its hash becomes the latest block hash.

The block carries the requests of the parent payload, which must match the root in the parent bid.

[EIP-7732] moves the payload out of the block.

[EIP-8282] adds the requests of builders, and [EIP-8483] the PQ registrations from Heze.

The first block of Heze may build on a full parent of Gloas, whose bid commits to Gloas requests.

[EIP-7732]: https://eips.ethereum.org/EIPS/eip-7732#beacon-chain-changes
[EIP-8282]: https://eips.ethereum.org/EIPS/eip-8282#consensus-layer-processing
[EIP-8483]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8483.md#consensus-layer
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz.SszType

variable {preset : Preset} {fork : Base.Fork}

/-- From Heze: the number of PQ registration requests of a payload, of validators and builders.

Before Heze it is zero. -/
def ExecutionRequests.pqCount (requests : ExecutionRequests preset fork) : Nat :=
  -- The sum of the lengths of the two lists.
  if heze : .hegota ≤ fork then
    (requests.validatorPqRegistrations heze).data.size +
      (requests.builderPqRegistrations heze).data.size +
      (if pq : .pq ≤ fork then
        (requests.voluntaryExits pq).data.size + (requests.validatorPreregistrations pq).data.size
       else 0)
  else 0

/-- From Gloas: whether the requests of a payload hold no request of any type. -/
def ExecutionRequests.isEmpty (requests : ExecutionRequests preset fork)
    (gloas : .glamsterdam ≤ fork) : Bool :=
  -- Each of the five lists is empty, and from Heze the two lists of PQ registrations too.
  requests.deposits.data.isEmpty && requests.withdrawals.data.isEmpty &&
    requests.consolidations.data.isEmpty && (requests.builderDeposits gloas).data.isEmpty &&
    (requests.builderExits gloas).data.isEmpty && requests.pqCount == 0

/-- From Gloas: the total number of requests of a payload, over all its types. -/
def ExecutionRequests.count (requests : ExecutionRequests preset fork)
    (gloas : .glamsterdam ≤ fork) : Nat :=
  -- The sum of the lengths of the five lists, and from Heze of the two lists of PQ registrations.
  requests.deposits.data.size + requests.withdrawals.data.size +
    requests.consolidations.data.size + (requests.builderDeposits gloas).data.size +
    (requests.builderExits gloas).data.size + requests.pqCount

/-- From Gloas: the requests in the form of Gloas, without the lists that Heze adds. -/
def ExecutionRequests.toGloas (requests : ExecutionRequests preset fork)
    (gloas : .glamsterdam ≤ fork) : ExecutionRequests preset .glamsterdam where
  deposits := ⟨requests.deposits.data, fun before => absurd before (by decide)⟩
  withdrawals := requests.withdrawals.cast .glamsterdam
  consolidations := requests.consolidations.cast .glamsterdam
  builderDeposits := fun _ => requests.builderDeposits gloas
  builderExits := fun _ => requests.builderExits gloas
  validatorPqRegistrations := fun heze => absurd heze (by decide)
  builderPqRegistrations := fun heze => absurd heze (by decide)
  voluntaryExits := fun pq => absurd pq (by decide)
  validatorPreregistrations := fun pq => absurd pq (by decide)

/-- The seven lists committed by the last full parent before PQ. -/
def ExecutionRequests.toHeze (requests : ExecutionRequests preset fork)
    (heze : .hegota ≤ fork) : ExecutionRequests preset .hegota where
  deposits := ⟨requests.deposits.data, fun before => absurd before (by decide)⟩
  withdrawals := requests.withdrawals.cast .hegota
  consolidations := requests.consolidations.cast .hegota
  builderDeposits := fun _ => requests.builderDeposits (Nat.le_trans (by decide) heze)
  builderExits := fun _ => requests.builderExits (Nat.le_trans (by decide) heze)
  validatorPqRegistrations := fun _ => requests.validatorPqRegistrations heze
  builderPqRegistrations := fun _ => requests.builderPqRegistrations heze
  voluntaryExits := fun pq => absurd pq (by decide)
  validatorPreregistrations := fun pq => absurd pq (by decide)

/-- From Gloas: the position of the pending payment of the block at a slot, if it has one.

The position is read against the epoch of the state.

An older block's payment has left the pending payments.

A block of a later epoch has no position yet. -/
def slotPaymentPosition (state : BeaconState preset fork) (slot : Slot) : Option UInt64 :=
  -- The epoch of the slot `s`, and `s mod P` for `P = SLOTS_PER_EPOCH`.
  let epoch := computeEpochAtSlot preset slot
  let position := slot % preset.SLOTS_PER_EPOCH
  -- A block of the current epoch has its payment at `P + s mod P`, in the second half.
  if epoch = getCurrentEpoch state then some (preset.SLOTS_PER_EPOCH + position)
  -- A block of the previous epoch has it at `s mod P`, in the first half.
  else if epoch = getPreviousEpoch state then some position
  else none

/-- From Gloas: the position of the pending payment of the parent's builder, if it has one. -/
def parentPaymentPosition (state : BeaconState preset fork) : Option UInt64 :=
  -- The parent is the block of the latest block header.
  slotPaymentPosition state state.latestBlockHeader.slot

/-- From Gloas: the state after the payment of the builder of the parent payload. -/
def settleParentPayment (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) :
    Except TransitionError (BeaconState preset fork) :=
  match parentPaymentPosition state with
  -- A parent of the current or the previous epoch settles its pending payment.
  | some position => liftAccessor (settleBuilderPayment state gloas position)
  -- An older parent has no pending payment left.
  | none =>
    let parentBid := state.latestExecutionPayloadBid gloas
    -- If its bid has a value, that value joins the builder withdrawals directly.
    if 0 < parentBid.value then
      let withdrawal : BuilderPendingWithdrawal :=
        ⟨parentBid.feeRecipient, parentBid.value, parentBid.builderIndex⟩
      let withdrawals := (state.builderPendingWithdrawals gloas).data.push withdrawal
      .ok { state with builderPendingWithdrawals := fun _ => ⟨withdrawals⟩ }
    else .ok state

/-- From PQ: whether a late registration of a validator is accepted.

The checks are those of spec [b002504af], in order.

An active validator that is not exiting and holds no registration may register.

It registers from its withdrawal address.

The key must not be held by any registration, preregistration, validator or pending deposit.

Consolidation data is ignored, since it is processed only at the upgrade.

[b002504af]: https://github.com/ethlabs-org/consensus-specs/blob/b002504af/specs/_features/pq/beacon-chain.md#modified-process_validator_pq_registration_request -/
def lateRegistrationAccepted (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (validator : Validator) (validatorIndex : ValidatorIndex)
    (request : ValidatorPQRegistrationRequest) : Bool :=
  have heze : .hegota ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  let pubkey := pqKey request.pqData
  let depositPubkey : Cryptography.Bls.BLSPubkey :=
    ⟨PqDepositIdentity.XMSS_DEPOSIT_PREFIX ++ pubkey⟩
  -- The validator is active, not exiting and not registered.
  isActiveValidator validator (getCurrentEpoch state) &&
    validator.exitEpoch == FAR_FUTURE_EPOCH &&
    !isRegisteredValidator state pq validatorIndex &&
    -- Its credentials are execution credentials, and name the source address.
    hasExecutionWithdrawalCredential validator &&
    credentialAddress validator.withdrawalCredentials == request.sourceAddress &&
    -- Consolidation data is processed only at the upgrade.
    !isPqConsolidation request.pqData &&
    -- No registration, preregistration, validator or pending deposit holds the key.
    !(state.validatorPqRegistrations heze).data.any (pqKey ·.pqData == pubkey) &&
    !((state.validatorPreregistrations pq).data.find? (·.pubkey == pubkey)).isSome &&
    !state.validators.data.any (·.pubkey == depositPubkey) &&
    !(state.pendingDeposits electra).data.any (·.pubkey == depositPubkey)

/-- From PQ: the state with the eligibility epoch of the validator at a position written.

A registration of that validator is appended. -/
def writeLateRegistration (state : BeaconState preset fork) (pq : .pq ≤ fork) (position : Nat)
    (inside : position < state.validators.data.size) (index : ValidatorIndex)
    (eligibility : Epoch) (pqData : Vector UInt8 72) : BeaconState preset fork :=
  have heze : .hegota ≤ fork := Nat.le_trans (by decide) pq
  let state' := state.putValidator position inside
    { state.validators.data[position] with activationEligibilityEpoch := eligibility }
  { state' with validatorPqRegistrations := fun _ =>
    ⟨(state.validatorPqRegistrations heze).data.push ⟨index, pqData⟩⟩ }

/-- From PQ: the state after a late validator PQ registration request, by spec [b002504af].

`lateRegistrationAccepted` gathers the checks of the spec.

Each check returns the state unchanged when it fails.

The validator's eligibility epoch becomes the next epoch.

So it takes a seat or proposes only once its registration is finalized.

[b002504af]: https://github.com/ethlabs-org/consensus-specs/blob/b002504af/specs/_features/pq/beacon-chain.md#modified-process_validator_pq_registration_request -/
def processValidatorPqRegistrationRequestPq (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (request : ValidatorPQRegistrationRequest) :
    Except TransitionError (BeaconState preset fork) := do
  -- The key is that of a validator.
  let some position := findValidatorByPubkey state request.validatorPubkey | return state
  let validatorIndex ← liftAccessor (liftArith (Uint64.ofNatChecked position.val))
  let validator := state.validators.data[position]
  unless lateRegistrationAccepted state pq validator validatorIndex request do return state
  -- The eligibility epoch is the next epoch, and the registration joins the end of the list.
  let eligibility ← liftAccessor (liftArith (Uint64.addChecked (getCurrentEpoch state) 1))
  return writeLateRegistration state pq position.val position.isLt validatorIndex eligibility
    request.pqData

/-- From Heze: the state after the PQ registration requests of a payload.

The registrations of validators run first, then those of builders.

Before Heze nothing changes. -/
def processParentPqRegistrations (state : BeaconState preset fork)
    (requests : ExecutionRequests preset fork) :
    Except TransitionError (BeaconState preset fork) :=
  if heze : .hegota ≤ fork then do
    let state ← (requests.validatorPqRegistrations heze).data.foldlM
      (processValidatorPqRegistrationRequest · heze ·) state
    (requests.builderPqRegistrations heze).data.foldlM
      (processBuilderPqRegistrationRequest · heze ·) state
  else return state

/-- From Gloas: the state after the requests of the parent payload. -/
def processParentRequests (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (requests : ExecutionRequests preset fork) :
    Except TransitionError (BeaconState preset fork) := do
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  -- The deposit requests run first, then the withdrawal and consolidation requests.
  --
  -- They run at the slot of the new block, not that of the parent.
  let state ← requests.deposits.data.foldlM (processDepositRequest · electra ·) state
  let state ← requests.withdrawals.data.foldlM (processWithdrawalRequest config · electra ·) state
  let state ←
    requests.consolidations.data.foldlM (processConsolidationRequest config · electra ·) state
  -- The builder deposit requests follow, then the builder exit requests, as EIP-7732 specifies.
  let state ← (requests.builderDeposits gloas).data.foldlM
    (processBuilderDepositRequest config checks · gloas ·) state
  let state ←
    (requests.builderExits gloas).data.foldlM (processBuilderExitRequest config · gloas ·) state
  -- From PQ the validator registrations run as late registrations.
  --
  -- Builders no longer register (spec b002504af :2301–2303).
  if pq : .pq ≤ fork then
    let state ← (requests.validatorPqRegistrations (Nat.le_trans (by decide) pq)).data.foldlM
      (processValidatorPqRegistrationRequestPq · pq ·) state
    let state ← (requests.validatorPreregistrations pq).data.foldlM
      (processValidatorPreregistrationRequest · pq ·) state
    return ← (requests.voluntaryExits pq).data.foldlM (processVoluntaryExitRequest config · pq ·) state
  processParentPqRegistrations state requests

/-- From Gloas: the state after the payload of a full parent, given its requests.

A builder whose payment is still pending cannot exit by a request of the same payload.

The types of the request lists bound their counts, so no count is checked here.

Upstream commit 2465d6cdb moves those limits into the types; [43baf66f3] carries it.

[43baf66f3]: https://github.com/ethlabs-org/consensus-specs/blob/43baf66f35721c603706efe226dca56092f65ce4/specs/_features/pq/beacon-chain.md#modified-apply_parent_execution_payload -/
def applyParentExecutionPayload (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (requests : ExecutionRequests preset fork) :
    Except TransitionError (BeaconState preset fork) := do
  let parentBid := state.latestExecutionPayloadBid gloas
  let parentSlot := state.latestBlockHeader.slot
  -- The payment of the builder is settled before the requests run.
  let state ← settleParentPayment state gloas
  -- Then the requests of the payload run.
  let state ← processParentRequests config checks state gloas requests
  -- The slot of the parent is marked as having a payload.
  let bits ← liftAccessor
    (writeCircular (state.executionPayloadAvailability gloas).bits parentSlot true)
  -- The block hash of the parent bid becomes the latest block hash.
  return { state with
    executionPayloadAvailability := fun _ => ⟨bits⟩
    latestBlockHash := fun _ => parentBid.blockHash }

/-- From Gloas: the root of the requests that a block carries for its full parent.

From Heze, a parent of a slot before the fork has a bid that commits to requests of Gloas.

Such requests carry no PQ registration, and their root is that of the Gloas form. -/
def parentRequestsRoot (config : Config) (parentBid : ExecutionPayloadBid preset fork)
    (gloas : .glamsterdam ≤ fork) (requests : ExecutionRequests preset fork) :
    Except TransitionError Root :=
  if pq : .pq ≤ fork then do
    if computeEpochAtSlot preset parentBid.slot < config.PQ_FORK_EPOCH then
      let count := (requests.voluntaryExits pq).data.size
      checkCount count 0
      checkCount (requests.validatorPreregistrations pq).data.size 0
      liftSsz (hashTreeRoot (requests.toHeze (Nat.le_trans (by decide) pq)))
    else liftSsz (hashTreeRoot requests)
  else if .hegota ≤ fork ∧ computeEpochAtSlot preset parentBid.slot < config.HEZE_FORK_EPOCH then do
    ensure (requests.pqCount = 0) (.preForkParentPqRegistrations requests.pqCount)
    liftSsz (hashTreeRoot (requests.toGloas gloas))
  else liftSsz (hashTreeRoot requests)

/-- From Gloas: the state after the parent payload, as a block finds it.

[EIP-7732] specifies this step.

[EIP-7732]: https://eips.ethereum.org/EIPS/eip-7732#state-transition
-/
def processParentExecutionPayload (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (body : BeaconBlockBody preset fork) : Except TransitionError (BeaconState preset fork) := do
  let bid := (body.signedExecutionPayloadBid gloas).message
  let parentBid := state.latestExecutionPayloadBid gloas
  let requests := body.parentExecutionRequests gloas
  -- The parent is full when the bid of the block builds on the block hash of the parent bid.
  --
  -- An empty parent leaves the state as it is, and the block carries no request.
  if bid.parentBlockHash ≠ parentBid.blockHash then
    ensure (requests.isEmpty gloas) (.parentRequestsNotEmpty (requests.count gloas))
    return state
  -- For a full parent, the root of the requests of the block is the root in the parent bid.
  let root ← parentRequestsRoot config parentBid gloas requests
  ensure (root = parentBid.executionRequestsRoot)
    (.wrongParentRequestsRoot root parentBid.executionRequestsRoot)
  -- The payload of the parent then applies with these requests.
  applyParentExecutionPayload config checks state gloas requests

end EthLib.Consensus
