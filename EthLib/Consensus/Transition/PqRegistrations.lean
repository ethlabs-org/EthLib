module

public import EthLib.Consensus.Transition.Requests

/-!
# `Consensus.Transition.PqRegistrations`

From Heze: the PQ registrations of validators and builders that the execution layer requests.

A request that fails one of its conditions changes nothing, and a 64-bit index overflow is an error.

[EIP-8483] defines the two requests.

[EIP-8483]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8483.md#consensus-layer
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- The first 40 bytes of the PQ data of a validator, meant for a PQ public key. -/
def pqKey (pqData : PQData) : XMSSPubkey :=
  -- Byte `i` of the key is byte `i` of the data.
  Vector.ofFn fun i => pqData[i.val]

/-- From Heze: whether a registration is a consolidation, whose target is another validator.

Spec 89dee62f9 defines it in heze/beacon-chain.md:161–164. -/
def isConsolidationEntry (r : ValidatorPQRegistration) : Bool :=
  r.targetIndex != r.validatorIndex

/-- A zero prefix of 32 bytes reserves the request for consolidation. -/
def ValidatorPQRegistrationRequest.consolidates (r : ValidatorPQRegistrationRequest) : Bool :=
  r.pqData.extract 0 32 == Vector.replicate 32 0

/-- The last 48 bytes name the consolidation target. Otherwise the validator registers itself. -/
def ValidatorPQRegistrationRequest.targetPubkey (r : ValidatorPQRegistrationRequest) :
    Cryptography.Bls.BLSPubkey :=
  if r.consolidates then ⟨r.pqData.extract 32 80⟩ else r.validatorPubkey

/-- The target key on the wire is not registered PQ material. -/
def ValidatorPQRegistrationRequest.storedData (r : ValidatorPQRegistrationRequest) : PQData :=
  if r.consolidates then Vector.replicate 80 0 else r.pqData

/-- Only a consolidation may name another validator, and that validator must be active. -/
def ValidatorPQRegistrationRequest.validTarget (r : ValidatorPQRegistrationRequest)
    (source target : ValidatorIndex) (active : Bool) : Bool :=
  (r.consolidates == (source != target)) && (!r.consolidates || active)

/-- From Heze: the state after a validator PQ registration request (af30c331f).

Both keys are those of validators, and the source has not started to exit.

The source has execution credentials, `0x01` or `0x02`, whose address sent the request.

A self-registration takes data whose first 40 bytes no other validator has registered.

A consolidation stores zeroed data and requires a zero sweep threshold.

The target must hold a self-registration.

A pending consolidation into the source does not block the request (233021b4f).

So a validator that registered a consolidation cannot be a target, and the entries form no loop.

The request then writes the entry of its source, and changes no other entry. -/
def processValidatorPqRegistrationRequest (state : BeaconState preset fork)
    (heze : .hegota ≤ fork ∧ fork < .pq) (request : ValidatorPQRegistrationRequest) :
    Except TransitionError (BeaconState preset fork) := do
  -- Both keys are those of validators.
  let some sourcePosition := findValidatorByPubkey state request.validatorPubkey | return state
  let some targetPosition := findValidatorByPubkey state request.targetPubkey | return state
  let sourceIndex ← liftAccessor (liftArith (ofNatChecked sourcePosition.val))
  let targetIndex ← liftAccessor (liftArith (ofNatChecked targetPosition.val))
  let source := state.validators.data[sourcePosition]
  -- The source has not started to exit.
  unless source.exitEpoch == FAR_FUTURE_EPOCH do return state
  -- Its credentials are execution credentials, `0x01` or `0x02`.
  unless hasExecutionWithdrawalCredential source do return state
  -- Their last 20 bytes are the source address of the request.
  unless credentialAddress source.withdrawalCredentials == request.sourceAddress do
    return state
  -- A consolidation encoded with the source's own key cannot become a self-registration.
  unless request.validTarget sourceIndex targetIndex
      (isActiveValidatorAtFork fork state.validators.data[targetPosition]
        (getCurrentEpoch state)) do
    return state
  let registrations := (state.validatorPqRegistrations heze).data
  if sourceIndex == targetIndex then
    -- Check the first 40 bytes against all other entries, even on a constructed state.
    if registrations.any fun r => r.validatorIndex != sourceIndex &&
        pqKey r.pqData == pqKey request.storedData then
      return state
  else
    -- The sweep threshold is zero: a consolidation sets no threshold.
    unless request.sweepThreshold == 0 do return state
    -- The target holds a registration for itself; neither its data nor its threshold is read.
    unless registrations.any (fun r => r.validatorIndex == targetIndex &&
        r.targetIndex == targetIndex) do
      return state
  -- The registration records the slot of its last write (cf754297d).
  let registration : ValidatorPQRegistration :=
    ⟨sourceIndex, targetIndex, request.storedData, request.sweepThreshold, state.slot⟩
  -- A registration of the source takes the new fields, and otherwise a new one joins the end.
  let registrations :=
    match registrations.findFinIdx? (·.validatorIndex == sourceIndex) with
    | some found => registrations.set found registration
    | none => registrations.push registration
  return { state with validatorPqRegistrations := fun _ => ⟨registrations⟩ }

/-- From Heze: the state after a builder PQ registration request.

The builder must not have started to exit.

The request comes from the execution address of the builder, and its data is not yet registered.

From spec 621f48f1c each write records the slot of the state (heze/beacon-chain.md:686–729).
-/
def processBuilderPqRegistrationRequest (state : BeaconState preset fork)
    (heze : .hegota ≤ fork ∧ fork < .pq) (request : BuilderPQRegistrationRequest) :
    Except TransitionError (BeaconState preset fork) := do
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze.1
  -- The key is that of a builder.
  let some position := findBuilderByPubkey state gloas request.builderPubkey | return state
  -- The position fits a builder index, as for the other requests of builders.
  let _ ← liftAccessor (liftArith (ofNatChecked position.val))
  let builder := (state.builders gloas).data[position]
  -- The builder has not started to exit.
  unless builder.withdrawableEpoch == FAR_FUTURE_EPOCH do return state
  -- The source address of the request is the execution address of the builder.
  unless builder.executionAddress == request.sourceAddress do return state
  let registrations := (state.builderPqRegistrations heze).data
  -- No registration has the same PQ data.
  if registrations.any (·.pqData == request.pqData) then return state
  -- The registration records the slot of its last write (621f48f1c).
  let registration : BuilderPQRegistration := ⟨request.builderPubkey, request.pqData, state.slot⟩
  -- A registration of the key takes the new data, and otherwise a new one joins the end.
  let registrations :=
    match registrations.findFinIdx? (·.builderPubkey == request.builderPubkey) with
    | some found => registrations.set found registration
    | none => registrations.push registration
  return { state with builderPqRegistrations := fun _ => ⟨registrations⟩ }

/-- PQ `process_validator_preregistration_request` at 3d396fa7a (beacon-chain.md:3043–3068).

It stores a preregistration unless the list is full, or the key is already preregistered.

It also refuses the key of a validator, and a key that a pending deposit names.

A pending deposit names `compute_validator_deposit_pubkey` of its key and its credentials.

That is `is_pending_validator` at 9b46ad6ce (beacon-chain.md:1332–1347).

From PQ a validator holds the request form of its XMSS key, which the key test compares. -/
def processValidatorPreregistrationRequest (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (request : ValidatorPreregistrationRequest) :
    Except TransitionError (BeaconState preset fork) := do
  let entries := (state.validatorPreregistrations pq).data
  if entries.size ≥ preset.PREREGISTRATIONS_LIMIT.toNat ||
      entries.any (·.pubkey == request.pubkey) then return state
  if state.validators.data.any (·.pubkey == requestPubkey request.pubkey) ||
      (state.pendingDeposits (Nat.le_trans (by decide) pq)).data.any
        (fun deposit => computeValidatorDepositPubkey deposit.pubkey.bytes
          deposit.withdrawalCredentials == request.pubkey) then
    return state
  let expiry ← liftAccessor (liftArith
    (addChecked (getCurrentEpoch state) preset.PREREGISTRATION_EXPIRY_EPOCHS))
  return { state with validatorPreregistrations := fun _ => ⟨entries.push ⟨request, expiry⟩⟩ }

/-- PQ `process_builder_preregistration_request` at 3d396fa7a (beacon-chain.md:3078–3099).

It stores a preregistration unless the list is full, or the key is already preregistered.

It also refuses the key of a builder, which from PQ holds the request form of its XMSS key. -/
def processBuilderPreregistrationRequest (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (request : BuilderPreregistrationRequest) :
    Except TransitionError (BeaconState preset fork) := do
  let entries := (state.builderPreregistrations pq).data
  if entries.size ≥ preset.PREREGISTRATIONS_LIMIT.toNat ||
      entries.any (·.pubkey == request.pubkey) then return state
  if (findBuilderByPubkey state (Nat.le_trans (by decide) pq) (requestPubkey request.pubkey)).isSome
  then return state
  let expiry ← liftAccessor (liftArith
    (addChecked (getCurrentEpoch state) preset.PREREGISTRATION_EXPIRY_EPOCHS))
  return { state with builderPreregistrations := fun _ => ⟨entries.push ⟨request, expiry⟩⟩ }

/-- Expire bindings against the latest payload bid, which can lag behind the beacon state. -/
def processPreregistrationExpiry (state : BeaconState preset fork) (pq : .pq ≤ fork) :
    BeaconState preset fork :=
  let bid := state.latestExecutionPayloadBid (Nat.le_trans (by decide) pq)
  let epoch := computeEpochAtSlot preset bid.slot
  { state with
    validatorPreregistrations := fun _ =>
      ⟨(state.validatorPreregistrations pq).data.filter (epoch < ·.expiryEpoch)⟩
    builderPreregistrations := fun _ =>
      ⟨(state.builderPreregistrations pq).data.filter (epoch < ·.expiryEpoch)⟩ }

/-- PQ `process_voluntary_exit_request` at 3d396fa7a (beacon-chain.md:3109–3128).

It starts the exit of the first validator with the XMSS key of the request.

From PQ a validator holds the request form of that key, which the lookup compares.

An unknown key, or a validator that may not exit, changes nothing. -/
def processVoluntaryExitRequest (config : Config) (state : BeaconState preset fork)
    (pq : .pq ≤ fork) (request : VoluntaryExitRequest) :
    Except TransitionError (BeaconState preset fork) := do
  let some position := findValidatorByPubkey state (requestPubkey request.pubkey) | return state
  let index ← liftAccessor (liftArith (ofNatChecked position.val))
  let validator := state.validators.data[position]
  -- It is active, its exit epoch is `FAR_FUTURE_EPOCH`, and it has been active long enough.
  unless ← canRequest config state validator do return state
  -- It owes no pending partial withdrawal.
  let owed ← liftAccessor (getPendingBalanceToWithdraw state (Nat.le_trans (by decide) pq) index)
  if owed != 0 then return state
  liftAccessor (initiateValidatorExit config state index)

end EthLib.Consensus
