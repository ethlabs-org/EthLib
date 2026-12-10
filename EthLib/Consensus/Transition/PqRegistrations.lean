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

/-- The first 36 bytes of the PQ data of a validator, meant for a PQ public key. -/
def pqKey (pqData : Vector UInt8 72) : Vector UInt8 36 :=
  -- Byte `i` of the key is byte `i` of the data.
  Vector.ofFn fun i => pqData[i.val]

/-- From Heze: whether PQ data asks to consolidate into another validator at the PQ fork.

Its first 24 bytes are `PQ_CONSOLIDATION_PREFIX`. -/
def isPqConsolidation (pqData : Vector UInt8 72) : Bool :=
  (Vector.ofFn fun i : Fin 24 => pqData[i.val]) == PQ_CONSOLIDATION_PREFIX

/-- From Heze: the BLS public key that consolidation PQ data names, its last 48 bytes. -/
def pqConsolidationTarget (pqData : Vector UInt8 72) : Cryptography.Bls.BLSPubkey :=
  ⟨Vector.ofFn fun i : Fin 48 => pqData[24 + i.val]⟩

/-- From Heze: the state after a validator PQ registration request.

The validator must not have started to exit, and must have execution credentials, `0x01` or `0x02`.

The request comes from the address of those credentials.

Its key is not registered by another validator, so a validator can rewrite its own entry.

Consolidation PQ data skips that check.

Instead it must name a validator whose registration is not itself a consolidation.

Upstream commits bfc0d92d6 and 5b3e78751 set the first two conditions.

Commit 5efe1da49 adds consolidation PQ data, as [b002504af] specifies.

[b002504af]: https://github.com/ethlabs-org/consensus-specs/blob/b002504afe945d9cceee463964bd5d3ac4948fdd/specs/heze/beacon-chain.md#new-process_validator_pq_registration_request -/
def processValidatorPqRegistrationRequest (state : BeaconState preset fork)
    (heze : .hegota ≤ fork) (request : ValidatorPQRegistrationRequest) :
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
  if isPqConsolidation request.pqData then
    -- The validator to consolidate into has registered PQ data that is not a consolidation.
    let registeredPubkeys ← (registrations.filter (!isPqConsolidation ·.pqData)).mapM fun r =>
      return (← liftAccessor (getValidator state r.validatorIndex)).pubkey
    unless registeredPubkeys.contains (pqConsolidationTarget request.pqData) do return state
  -- Otherwise no registration of another validator has the same first 36 bytes of PQ data.
  else if registrations.any fun r =>
      r.validatorIndex != validatorIndex && pqKey r.pqData == pqKey request.pqData then
    return state
  let registration : ValidatorPQRegistration := ⟨validatorIndex, request.pqData⟩
  -- A registration of the validator takes the new data, and otherwise a new one joins the end.
  let registrations :=
    match registrations.findFinIdx? (·.validatorIndex == validatorIndex) with
    | some found => registrations.set found registration
    | none => registrations.push registration
  return { state with validatorPqRegistrations := fun _ => ⟨registrations⟩ }

/-- From Heze: the state after a builder PQ registration request.

The builder must not have started to exit.

The request comes from the execution address of the builder, and its data is not yet registered.
-/
def processBuilderPqRegistrationRequest (state : BeaconState preset fork)
    (heze : .hegota ≤ fork) (request : BuilderPQRegistrationRequest) :
    Except TransitionError (BeaconState preset fork) := do
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) heze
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
  let registration : BuilderPQRegistration := ⟨request.builderPubkey, request.pqData⟩
  -- A registration of the key takes the new data, and otherwise a new one joins the end.
  let registrations :=
    match registrations.findFinIdx? (·.builderPubkey == request.builderPubkey) with
    | some found => registrations.set found registration
    | none => registrations.push registration
  return { state with builderPqRegistrations := fun _ => ⟨registrations⟩ }

/-- Store a binding only for a new XMSS key not already named by the pending deposits. -/
def processValidatorPreregistrationRequest (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (request : ValidatorPreregistrationRequest) : Except TransitionError (BeaconState preset fork) := do
  let entries := (state.validatorPreregistrations pq).data
  if entries.size ≥ preset.PREREGISTRATIONS_LIMIT.toNat ||
      entries.any (·.pubkey == request.pubkey) then return state
  let regs := (state.validatorPqRegistrations (Nat.le_trans (by decide) pq)).data
  if regs.any (pqKey ·.pqData == request.pubkey) then return state
  let key : Cryptography.Bls.BLSPubkey := ⟨Vector.replicate 12 (0 : UInt8) ++ request.pubkey⟩
  if state.validators.data.any (·.pubkey == key) ||
      (state.pendingDeposits (Nat.le_trans (by decide) pq)).data.any (·.pubkey == key) then
    return state
  let expiry ← liftAccessor (liftArith (addChecked (getCurrentEpoch state) preset.PREREGISTRATION_EXPIRY_EPOCHS))
  return { state with validatorPreregistrations := fun _ => ⟨entries.push ⟨request, expiry⟩⟩ }

/-- PQ spec `bda788d40`, `process_builder_preregistration_request`.

A builder binding checks only names and held keys in the builder set. -/
def processBuilderPreregistrationRequest (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (request : BuilderPreregistrationRequest) :
    Except TransitionError (BeaconState preset fork) := do
  let entries := (state.builderPreregistrations pq).data
  if entries.size ≥ preset.PREREGISTRATIONS_LIMIT.toNat ||
      entries.any (·.pubkey == request.pubkey) then return state
  have heze : .hegota ≤ fork := Nat.le_trans (by decide) pq
  if isBuilderXmssPubkey state heze request.pubkey then return state
  let name : Cryptography.Bls.BLSPubkey := ⟨Vector.replicate 12 (0 : UInt8) ++ request.pubkey⟩
  if (findBuilderByPubkey state (Nat.le_trans (by decide) heze) name).isSome then return state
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

/-- From PQ: request an exit by the registered XMSS key, without changing an unknown key. -/
def processVoluntaryExitRequest (config : Config) (state : BeaconState preset fork)
    (pq : .pq ≤ fork) (request : VoluntaryExitRequest) : Except TransitionError (BeaconState preset fork) := do
  let regs := (state.validatorPqRegistrations (Nat.le_trans (by decide) pq)).data
  let some reg := regs.find? (fun r => pqKey r.pqData == request.pubkey) | return state
  let v ← liftAccessor (getValidator state reg.validatorIndex)
  unless ← canRequest config state v do return state
  let owed ← liftAccessor (getPendingBalanceToWithdraw state (Nat.le_trans (by decide) pq) reg.validatorIndex)
  if owed != 0 then return state
  liftAccessor (initiateValidatorExit config state reg.validatorIndex)

end EthLib.Consensus
