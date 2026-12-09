import PqRing.Model
import EthLib.Consensus.Transition.PqRegistrations
import EthLib.Consensus.Transition.PqDepositIdentity
import EthLib.Consensus.Transition.Operations

/-!
# SKETCH: the PQ writers of the validator registrations and eligibility epochs

Ring lane R2 (#13 r551). The ring's `has_finalized_registration` relies on the PQ late
registration setting `activation_eligibility_epoch = current_epoch + 1`. EthLib at pin-b002504
applies the Heze rule at PQ (`ParentPayload.lean:152`), which writes no eligibility epoch and lets
a registered validator rewrite its key. So this file translates, line for line, the PQ writers of
the two fields the rule reads.

Spec: ethlabs-org/consensus-specs `pq-fast/gloas-min-ring` at fa80959a1. The first two functions
are the same at orbit-v2 f5eee2265 and at b002504af (:2658–2713 there), but for one comment.

- `processValidatorPqRegistrationRequestPq`: `process_validator_pq_registration_request` at PQ
  (pq/beacon-chain.md:2292–2347).
- `addValidatorPq`: the new-validator branch of `apply_pending_deposit` at PQ (:1765–1803), from
  `get_index_for_new_validator` on, after the checks that precede it.
- `markActivationEligibility`: the eligibility branch of `process_registry_updates`, which PQ no
  longer modifies, so Electra's applies (electra/beacon-chain.md:1087–1088). Its other branches,
  ejection and activation, write exit, withdrawable and activation epochs and the exit churn only.

At PQ these are the only writers of `validator_pq_registrations` and of
`activation_eligibility_epoch`: the spec writes the registrations at :1801 and :2339, and the
eligibility at :2347 and in the Electra loop. A new validator gets `FAR_FUTURE_EPOCH` from
`get_validator_from_deposit`. PQ drops `remove_validator_pq_registration` from
`initiate_validator_exit` (:1422) and `initiate_validator_consolidation` (:1451), so no PQ step
removes a registration; EthLib's `removeValidatorPqRegistration` is already the identity at PQ
(`Mutators.lean:168`). This census is read from the spec, not checked.

Porting these into `EthLib.Consensus` belongs to L8 (#13).
-/

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset}

/-! ## Reads -/

/-- The validator registrations of a state, in order. -/
def regsOf (state : BeaconState preset .pq) : List ValidatorPQRegistration :=
  (state.validatorPqRegistrations (by decide)).data.toList

/-- The registered PQ data of a validator: the first registration that names it, as
`get_validator_pq_pubkey` and `get_validator_vrf_root` read it. -/
def keyOf (state : BeaconState preset .pq) (index : ValidatorIndex) : Option (Vector UInt8 64) :=
  ((regsOf state).find? (·.validatorIndex == index)).map (·.pqData)

/-- The activation eligibility epoch of a validator, `FAR_FUTURE_EPOCH` past the registry. -/
def eligibilityOf (state : BeaconState preset .pq) (index : ValidatorIndex) : Epoch :=
  (state.validators.data[index.toNat]?.map (·.activationEligibilityEpoch)).getD FAR_FUTURE_EPOCH

/-- `is_registered_validator`. -/
def isRegisteredValidator (state : BeaconState preset .pq) (index : ValidatorIndex) : Bool :=
  -- `index in [registration.validator_index for registration in ...]`
  ((regsOf state).map (·.validatorIndex)).contains index

/-- `get_validator_preregistration`: the first preregistration of the key. -/
def getValidatorPreregistration (state : BeaconState preset .pq) (pubkey : Bytes32) :
    Option ValidatorPreregistration :=
  (state.validatorPreregistrations (by decide)).data.find? (·.pubkey == pubkey)

/-! ## Writers -/

/-- The two writes of a late registration (:2339–2347): the registration joins the end, and the
validator at `position` gets the eligibility epoch. -/
def writeLateRegistration (state : BeaconState preset .pq)
    (position : Fin state.validators.data.size) (eligibility : Epoch)
    (registration : ValidatorPQRegistration) : BeaconState preset .pq :=
  let registrations := (state.validatorPqRegistrations (by decide)).data
  let state := state.putValidator position.val position.isLt
    { state.validators.data[position] with activationEligibilityEpoch := eligibility }
  -- `state.validator_pq_registrations.append(...)`
  { state with validatorPqRegistrations := fun _ => ⟨registrations.push registration⟩ }

/-- `process_validator_pq_registration_request` at PQ (:2292–2347).

The checked addition is the uint64 overflow of `current_epoch + 1`, which Python raises after the
append; either way the request fails. -/
def processValidatorPqRegistrationRequestPq (state : BeaconState preset .pq)
    (request : ValidatorPQRegistrationRequest) :
    Except TransitionError (BeaconState preset .pq) := do
  let currentEpoch := getCurrentEpoch state
  -- `if request.validator_pubkey not in validator_pubkeys: return`
  let some position := findValidatorByPubkey state request.validatorPubkey | return state
  let validatorIndex ← liftAccessor (liftArith (ofNatChecked position.val))
  let validator := state.validators.data[position]
  -- Verify the validator is active, not exiting and not registered
  unless isActiveValidator validator currentEpoch do return state
  unless validator.exitEpoch == FAR_FUTURE_EPOCH do return state
  if isRegisteredValidator state validatorIndex then return state
  -- Verify the validator has execution withdrawal credentials
  unless hasExecutionWithdrawalCredential validator do return state
  -- Verify the request comes from the validator's withdrawal address
  unless credentialAddress validator.withdrawalCredentials == request.sourceAddress do
    return state
  -- Consolidation entries are processed only at the upgrade
  if isPqConsolidation request.pqData then return state
  -- Verify no validator, preregistration or pending deposit holds the key
  let pubkey := pqKey request.pqData
  let registrations := (state.validatorPqRegistrations (by decide)).data
  if registrations.any (pqKey ·.pqData == pubkey) then return state
  if (getValidatorPreregistration state pubkey).isSome then return state
  let depositPubkey : Cryptography.Bls.BLSPubkey :=
    ⟨PqDepositIdentity.XMSS_DEPOSIT_PREFIX ++ pubkey⟩
  if state.validators.data.any (·.pubkey == depositPubkey) then return state
  if (state.pendingDeposits (by decide)).data.any (·.pubkey == depositPubkey) then return state
  -- `validator.activation_eligibility_epoch = current_epoch + 1`
  let eligibility ← liftAccessor (liftArith (addChecked currentEpoch 1))
  return writeLateRegistration state position eligibility ⟨validatorIndex, request.pqData⟩

/-- The new-validator branch of `apply_pending_deposit` at PQ (:1765–1803), from
`index = get_index_for_new_validator(state)` on. An XMSS deposit registers its key for the new
validator unless the key is registered or the effective balance is below
`MIN_ACTIVATION_BALANCE`. -/
def addValidatorPq (state : BeaconState preset .pq) (deposit : PendingDeposit) :
    Except TransitionError (BeaconState preset .pq) := do
  let isXmssDeposit := PqDepositIdentity.isXmssPubkey deposit.pubkey
  let index ← liftAccessor (getIndexForNewValidator state)
  let state ← addValidatorToRegistry state deposit.pubkey deposit.withdrawalCredentials
    deposit.amount
  if isXmssDeposit then
    let xmssPubkey : Bytes32 := Vector.ofFn fun i : Fin 32 => deposit.pubkey.bytes[16 + i.val]
    let registrations := (state.validatorPqRegistrations (by decide)).data
    let effectiveBalance :=
      (state.validators.data[index.toNat]?.map (·.effectiveBalance)).getD 0
    if !(registrations.any (pqKey ·.pqData == xmssPubkey)) &&
        preset.MIN_ACTIVATION_BALANCE ≤ effectiveBalance then
      -- `pq_data = Bytes64(xmss_pubkey + deposit.signature[:32])`
      let pqData : Vector UInt8 64 := Vector.ofFn fun i : Fin 64 =>
        if h : i.val < 32 then xmssPubkey[i.val] else deposit.signature[i.val - 32]
      return { state with validatorPqRegistrations := fun _ =>
        ⟨registrations.push ⟨index, pqData⟩⟩ }
  return state

/-- The eligibility branch of `process_registry_updates` (electra/beacon-chain.md:1087–1088):
every validator eligible for the activation queue gets `current_epoch + 1`. -/
def markActivationEligibility (state : BeaconState preset .pq) :
    Except TransitionError (BeaconState preset .pq) := do
  -- The spec adds `current_epoch + 1` only when it marks a validator, so with none to mark an
  -- overflow cannot arise; with one, it raises at the first, before the loop writes anything
  -- that survives the exception.
  unless state.validators.data.any (isEligibleForActivationQueue preset .pq) do return state
  let eligibility ← liftAccessor (liftArith (addChecked (getCurrentEpoch state) 1))
  let mark (validator : Validator) : Validator :=
    if isEligibleForActivationQueue preset .pq validator then
      { validator with activationEligibilityEpoch := eligibility }
    else validator
  return { state with validators := .ofData (state.validators.data.map mark) (by
    intro before
    simpa using state.validators.bound before) }

end EthLib.Consensus.Ring
