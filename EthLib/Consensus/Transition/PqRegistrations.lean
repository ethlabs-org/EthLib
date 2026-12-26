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

/-- A consolidation's target key: the last 48 bytes of the PQ data (heze/beacon-chain.md:662). -/
def pqTargetPubkey (pqData : PQData) : Cryptography.Bls.BLSPubkey :=
  -- Byte `i` of the key is byte `32 + i` of the data.
  Cryptography.Bls.BLSPubkey.mk (Vector.ofFn fun (i : Fin 48) => pqData[32 + i.val])

/-- Whether a request is a consolidation: the first 32 bytes of its PQ data are zero. -/
def pqConsolidation (pqData : PQData) : Bool :=
  pqData.extract 0 32 == Vector.replicate 32 0

/-- From Heze: the state with a validator's registration written.

A registration of the same validator takes it, and otherwise it joins the end. -/
def writeValidatorPqRegistration (state : BeaconState preset fork)
    (heze : .hegota ≤ fork ∧ fork < .izar) (registration : ValidatorPQRegistration) :
    BeaconState preset fork :=
  let registrations := (state.validatorPqRegistrations heze).data
  let registrations :=
    match registrations.findFinIdx? (·.validatorIndex == registration.validatorIndex) with
    | some found => registrations.set found registration
    | none => registrations.push registration
  { state with validatorPqRegistrations := fun _ => ⟨registrations⟩ }

/-- From Heze: the state after a validator PQ registration request.

The validator must not have started to exit, and must have execution credentials, `0x01` or `0x02`.

The request comes from the address of those credentials.

A registration's key is held by no other validator, so a validator can rewrite its own entry.

A consolidation (spec af30c331f) names another validator.

That validator is active, not exiting (PR 6050) and registered for itself.

Its threshold is zero, and it stores zero data and the target (heze/beacon-chain.md:628-709). -/
def processValidatorPqRegistrationRequest (state : BeaconState preset fork)
    (heze : .hegota ≤ fork ∧ fork < .izar) (request : ValidatorPQRegistrationRequest) :
    Except TransitionError (BeaconState preset fork) := do
  -- The key is that of a validator.
  let some position := findValidatorByPubkey state request.validatorPubkey | return state
  let validatorIndex ← liftAccessor (liftArith (ofNatChecked position.val))
  let validator := state.validators.data[position]
  -- The validator has not started to exit.
  unless validator.exitEpoch == FAR_FUTURE_EPOCH do return state
  -- Its credentials are execution credentials, `0x01` or `0x02`.
  unless hasExecutionWithdrawalCredential validator do return state
  -- Their last 20 bytes are the source address of the request.
  unless credentialAddress validator.withdrawalCredentials == request.sourceAddress do
    return state
  let registrations := (state.validatorPqRegistrations heze).data
  if !pqConsolidation request.pqData then
    -- No registration of another validator has the same first 40 bytes of PQ data.
    if registrations.any fun r =>
        r.validatorIndex != validatorIndex && pqKey r.pqData == pqKey request.pqData then
      return state
    -- The registration records the slot of its last write (cf754297d).
    return writeValidatorPqRegistration state heze
      ⟨validatorIndex, request.pqData, validatorIndex, request.sweepThreshold, state.slot⟩
  -- The last 48 bytes are the key of the target.
  let some targetPosition := findValidatorByPubkey state (pqTargetPubkey request.pqData)
    | return state
  let targetIndex ← liftAccessor (liftArith (ofNatChecked targetPosition.val))
  -- The target is another validator.
  if targetIndex == validatorIndex then return state
  -- The threshold is zero.
  unless request.sweepThreshold == 0 do return state
  -- The target is active and has not started to exit.
  --
  -- Since an exit keeps the target's registration, the registration alone no longer implies this.
  let target := state.validators.data[targetPosition]
  unless isActiveValidator target (getCurrentEpoch state) do return state
  unless target.exitEpoch == FAR_FUTURE_EPOCH do return state
  -- The target has registered for itself.
  unless registrations.any (fun r =>
      r.targetIndex == r.validatorIndex && r.validatorIndex == targetIndex) do
    return state
  return writeValidatorPqRegistration state heze
    ⟨validatorIndex, Vector.replicate 80 0, targetIndex, request.sweepThreshold, state.slot⟩

/-- The withdrawal credentials of the pending deposit of a late registration.

They are the compounding prefix, the sweep threshold in little-endian order and 9 zero bytes.

The execution address of the old validator ends them. -/
def lateRegistrationCredentials (sweepThreshold : UInt16) (address : ExecutionAddress) : Bytes32 :=
  COMPOUNDING_WITHDRAWAL_PREFIX ++ #v[sweepThreshold.toUInt8, (sweepThreshold >>> 8).toUInt8] ++
    Vector.replicate 9 (0 : UInt8) ++ address

/-- The pending deposit that moves a balance to a late registration's key, at a slot.

Its signature field holds the VRF root of the new validator and 56 zero bytes. -/
def lateRegistrationDeposit (request : ValidatorPQRegistrationRequest) (address : ExecutionAddress)
    (balance : Gwei) (slot : Slot) : PendingDeposit where
  pubkey := requestPubkey (pqKey request.pqData)
  withdrawalCredentials := lateRegistrationCredentials request.sweepThreshold address
  amount := balance
  signature := request.pqData.extract 40 80 ++ Vector.replicate 56 (0 : UInt8)
  slot := slot

/-- The position of the last validator with a key in the registry, if any.

A dictionary from keys to positions gives it, since a later entry replaces an earlier one. -/
def findLastValidatorByPubkey (state : BeaconState preset fork)
    (pubkey : Cryptography.Bls.BLSPubkey) : Option (Fin state.validators.data.size) :=
  (Array.finRange state.validators.data.size).findRev? fun i =>
    state.validators.data[i].pubkey == pubkey

/-- Izar `process_validator_pq_registration_request`: the state after a late registration.

It serves a validator that the upgrade left without a registered key, and so exited.

The whole balance moves to a pending deposit for the new key, which later creates a validator.

A request that fails a condition changes nothing, and so does one after the deadline.

The deadline is the epoch from which the old validator is withdrawable. -/
def processValidatorPqRegistrationRequestIzar (state : BeaconState preset fork)
    (pq : .pq ≤ fork) (request : ValidatorPQRegistrationRequest) :
    Except TransitionError (BeaconState preset fork) := do
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  -- The request is not a consolidation.
  if pqConsolidation request.pqData then return state
  -- Only a validator without a registered key holds the key derived from its BLS key.
  let some position := findLastValidatorByPubkey state
      (requestPubkey (computeLegacyXmssPubkey request.validatorPubkey.bytes))
    | return state
  let validatorIndex ← liftAccessor (liftArith (ofNatChecked position.val))
  let validator := state.validators.data[position]
  -- The validator is not slashed.
  if validator.slashed then return state
  -- The request comes from the execution address of the validator.
  unless validator.executionAddress == request.sourceAddress do return state
  -- The deadline has not passed: the validator is not withdrawable yet.
  if validator.withdrawableEpoch ≤ getCurrentEpoch state then return state
  let balance ← liftAccessor (getBalance state validatorIndex)
  let sweepThreshold ← liftAccessor (liftArith
    (mulChecked request.sweepThreshold.toUInt64 preset.EFFECTIVE_BALANCE_INCREMENT))
  let deposit := lateRegistrationDeposit request validator.executionAddress balance state.slot
  -- The balance can activate the new validator.
  if balance < preset.MIN_ACTIVATION_BALANCE then return state
  -- The sweep cannot withdraw effective balance.
  if sweepThreshold < validator.effectiveBalance then return state
  -- No validator and no pending deposit holds the new key.
  if (findValidatorByPubkey state deposit.pubkey).isSome then return state
  if (state.pendingDeposits electra).data.any (·.pubkey == deposit.pubkey) then return state
  liftAccessor do addPendingDeposit (← state.setBalance validatorIndex 0) electra deposit

/-- From Heze: the state after a builder PQ registration request.

The builder must not have started to exit.

The request comes from the execution address of the builder, and its data is not yet registered.

From spec 621f48f1c each write records the slot of the state (heze/beacon-chain.md:686–729).
-/
def processBuilderPqRegistrationRequest (state : BeaconState preset fork)
    (heze : .hegota ≤ fork ∧ fork < .izar) (request : BuilderPQRegistrationRequest) :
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

end EthLib.Consensus
