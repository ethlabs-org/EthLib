module

public import EthLib.Consensus.Credentials
public import EthLib.Consensus.DepositPubkey
public import EthLib.Consensus.Transition.Basic
public import EthLib.Consensus.Transition.PqRegistrations

/-!
# The validators at the upgrade to Izar

Izar `upgrade_validators_to_izar` and `is_legacy_validator`, consensus-specs d3955a199 (#6050).

The text is specs/izar/fork.md:87-148, the same at ethlabs-org/consensus-specs 28bf3801c.

The derivation of keys from a BLS key and the sweep threshold are arguments.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- Izar `Validator` (izar/beacon-chain.md:1074), with its eleven fields in order.

It has no withdrawal credentials: the execution address replaces them. -/
structure IzarValidator where
  /-- The version of the record, 0 at the upgrade. -/
  version : UInt8
  /-- The XMSS public key that signs for the validator. -/
  pubkey : XMSSPubkey
  /-- The root of the validator's VRF tree. -/
  vrfRoot : VRFRoot
  /-- The address that receives withdrawals, zero without execution credentials. -/
  executionAddress : ExecutionAddress
  /-- The sweep threshold: the largest effective balance. -/
  maxEffectiveBalance : Gwei
  /-- The balance that counts for rewards and votes. -/
  effectiveBalance : Gwei
  /-- Whether the validator has been slashed. -/
  slashed : Bool
  /-- The epoch at which the validator joined the queue for activation. -/
  activationEligibilityEpoch : Epoch
  /-- The epoch at which the validator became active. -/
  activationEpoch : Epoch
  /-- The epoch at which the validator stops being active. -/
  exitEpoch : Epoch
  /-- The epoch from which the balance can be withdrawn. -/
  withdrawableEpoch : Epoch
  deriving DecidableEq, Repr

/-- The execution address at the upgrade: bytes 12 to 32 of execution credentials, else zero. -/
def upgradeExecutionAddress (validator : Validator) : ExecutionAddress :=
  if hasExecutionWithdrawalCredential validator then
    (validator.withdrawalCredentials.extract 12 32).cast (by decide)
  else Vector.replicate 20 0

/-- The Izar record of a Heze validator before any registration applies.

It takes the keys derived from its BLS key and keeps its balance, flag and epochs. -/
def izarValidatorOfLegacy (preset : Preset) (deriveKey : Vector UInt8 48 → XMSSPubkey)
    (deriveVrf : Vector UInt8 48 → VRFRoot) (validator : Validator) : IzarValidator where
  version := 0
  pubkey := deriveKey validator.pubkey.bytes
  vrfRoot := deriveVrf validator.pubkey.bytes
  executionAddress := upgradeExecutionAddress validator
  maxEffectiveBalance := getMaxEffectiveBalance preset validator
  effectiveBalance := validator.effectiveBalance
  slashed := validator.slashed
  activationEligibilityEpoch := validator.activationEligibilityEpoch
  activationEpoch := validator.activationEpoch
  exitEpoch := validator.exitEpoch
  withdrawableEpoch := validator.withdrawableEpoch

/-- Whether the upgrade applies a registration: written by the finalized slot, for itself. -/
def isAppliedRegistration (finalizedSlot : Slot) (registration : ValidatorPQRegistration) : Bool :=
  registration.slot ≤ finalizedSlot && registration.validatorIndex == registration.targetIndex

/-- One step of the loop over the registrations of `upgrade_validators_to_izar`.

`threshold` is `get_upgrade_sweep_threshold`, read from the validator of the Heze state. -/
def applyIzarRegistration (threshold : Validator → ValidatorPQRegistration → Gwei)
    (legacy : Array Validator) (finalizedSlot : Slot) (validators : Array IzarValidator)
    (registration : ValidatorPQRegistration) : Except TransitionError (Array IzarValidator) := do
  -- Records written after the finalized slot are skipped, then consolidations.
  if !isAppliedRegistration finalizedSlot registration then return validators
  let index := registration.validatorIndex
  -- The spec indexes the new registry and the Heze one, and fails past their end.
  let some validator := legacy[index.toNat]?
    | throw (.accessor (.indexOutOfRange index))
  if inside : index.toNat < validators.size then
    let updated := { validators[index.toNat] with
      pubkey := pqKey registration.pqData
      vrfRoot := registration.pqData.extract 40 80
      maxEffectiveBalance := threshold validator registration }
    return validators.set index.toNat updated inside
  else throw (.accessor (.indexOutOfRange index))

/-- Izar `upgrade_validators_to_izar`: the registry after the upgrade.

Every validator takes keys derived from its BLS key.

Then each finalized self-registration, in list order, writes its keys and sweep threshold.

A later write for one index replaces an earlier one, whatever the exit status of the validator. -/
def upgradeValidatorsToIzar (deriveKey : Vector UInt8 48 → XMSSPubkey)
    (deriveVrf : Vector UInt8 48 → VRFRoot) (threshold : Validator → ValidatorPQRegistration → Gwei)
    (pre : BeaconState preset .hegota) : Except TransitionError (Array IzarValidator) := do
  let legacy := pre.validators.data
  let validators := legacy.map (izarValidatorOfLegacy preset deriveKey deriveVrf)
  -- `compute_start_slot_at_epoch` fails when the product overflows 64 bits.
  let finalizedSlot ←
    liftAccessor (liftArith (computeStartSlotAtEpoch preset pre.finalizedCheckpoint.epoch))
  (pre.validatorPqRegistrations (by decide)).data.foldlM
    (applyIzarRegistration threshold legacy finalizedSlot) validators

/-- Izar `is_legacy_validator`: whether the key after the upgrade is the one derived from BLS.

The spec indexes both registries, and fails past the end of either. -/
def isLegacyValidator (deriveKey : Vector UInt8 48 → XMSSPubkey)
    (pre : BeaconState preset .hegota) (post : Array IzarValidator) (index : ValidatorIndex) :
    Except TransitionError Bool := do
  let some legacy := pre.validators.data[index.toNat]?
    | throw (.accessor (.indexOutOfRange index))
  let some validator := post[index.toNat]?
    | throw (.accessor (.indexOutOfRange index))
  return validator.pubkey == deriveKey legacy.pubkey.bytes

end EthLib.Consensus
