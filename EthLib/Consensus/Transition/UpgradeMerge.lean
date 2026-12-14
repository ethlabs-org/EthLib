module

public import EthLib.Consensus.Credentials
public import EthLib.Consensus.DepositPubkey
public import EthLib.Consensus.Transition.BuilderRequests
public import EthLib.Consensus.Transition.PqRegistrations
public import EthLib.Consensus.Transition.Requests
import Std.Data.TreeSet

/-!
# The consolidation entries at the PQ fork

Heze lets a validator register a consolidation into a target, which it names by its index.

That registration repeats the target's PQ data and sweep threshold.

The upgrade to PQ consolidates each such validator into its target, with no churn.

It does so when the target's own registration holds the same PQ data and threshold.

That is spec 50179bbb9, fork.md :83–233.

From ad64fb622 it skips a consolidation that leaves its target above the PQ cap (fork.md :188–194).

It allows one increment above `MAX_EFFECTIVE_BALANCE_PQ`.

Then it gives each validator registered for itself compounding credentials.

They store its maximum effective balance, and its effective balance is capped there.

The registrations and the pending queues stay as they are.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset}

/-- PQ `get_validator_pq_registrations` (fork.md :243–257): the self-registrations.

It leaves out a registration that holds a validator's derived key.

A derived key is the XMSS key derived from the BLS key of a validator.

Anyone can compute such a key, so two validators could otherwise share one XMSS key.

The derived keys sit in a search tree, so each registration looks its key up in `O(log V)` steps.

`upgradeValidatorRegistrations_eq_filter` states the scan of the specification. -/
def upgradeValidatorRegistrations (pre : BeaconState preset .hegota) :
    Array ValidatorPQRegistration :=
  let legacy : Std.TreeSet (Vector UInt8 36) :=
    .ofList (pre.validators.data.toList.map fun v => computeLegacyXmssPubkey v.pubkey.bytes)
  (pre.validatorPqRegistrations (by decide)).data.filter fun r =>
    !isConsolidationEntry r && !legacy.contains (pqKey r.pqData)

/-- `target_of[source] = target`:

A source with a pair takes the new target in its place.

A Python dictionary keeps the position of a key it overwrites, and a new source goes last. -/
def setConsolidationTarget (targetOf : List (ValidatorIndex × ValidatorIndex))
    (source target : ValidatorIndex) : List (ValidatorIndex × ValidatorIndex) :=
  if targetOf.any (·.1 == source) then
    targetOf.map fun p => if p.1 == source then (source, target) else p
  else targetOf ++ [(source, target)]

/-- One pass of the loop of `get_consolidation_targets` (fork.md :98–108).

A registration into another validator counts when that validator's own registration matches it.

That registration is the last of the validator in `registered`.

It must hold the same PQ data and sweep threshold. -/
def consolidationTargetStep (registered : Array ValidatorPQRegistration)
    (targetOf : List (ValidatorIndex × ValidatorIndex)) (registration : ValidatorPQRegistration) :
    List (ValidatorIndex × ValidatorIndex) :=
  if !isConsolidationEntry registration then targetOf else
  -- The registration of the target index; a later registration of an index overwrites.
  match registered.findRev? (·.validatorIndex == registration.targetIndex) with
  | none => targetOf
  | some target =>
    if target.pqData == registration.pqData &&
        target.sweepThreshold == registration.sweepThreshold then
      setConsolidationTarget targetOf registration.validatorIndex registration.targetIndex
    else targetOf

/-- PQ `get_consolidation_targets` (fork.md :88–110), read on `pre`.

It gives the target of each validator that registered a matching consolidation.

A consolidation matches when its target's own registration has the same data and threshold.

They come as pairs of a source and its target, in the order of the dictionary. -/
def getConsolidationTargets (pre : BeaconState preset .hegota) :
    List (ValidatorIndex × ValidatorIndex) :=
  (pre.validatorPqRegistrations (by decide)).data.foldl
    (consolidationTargetStep (upgradeValidatorRegistrations pre)) []

/-- PQ `apply_upgrade_consolidation` (fork.md :117–131): move `source`'s balance into `target`.

Then exit `source` at the upgrade epoch with no effective balance. -/
def applyUpgradeConsolidation (pre : BeaconState preset .hegota) (source target : ValidatorIndex) :
    Except AccessorError (BeaconState preset .hegota) := do
  -- The current epoch of the Heze state, which fails for `SLOTS_PER_EPOCH = 0`.
  let epoch ← liftArith (divChecked pre.slot preset.SLOTS_PER_EPOCH)
  let pre ← increaseBalance pre target (← getBalance pre source)
  let pre ← pre.setBalance source 0
  let sourceValidator ← getValidator pre source
  pre.setValidator source
    { sourceValidator with effectiveBalance := 0, exitEpoch := epoch, withdrawableEpoch := epoch }

/-- One pass of the first loop of PQ `process_validator_pq_registrations` (ad64fb622, fork.md :190).

It skips a consolidation whose two balances exceed the PQ cap plus one increment.

Otherwise it applies the consolidation and appends its pair to `applied`. -/
def applyCappedConsolidation
    (step : BeaconState preset .hegota × List (ValidatorIndex × ValidatorIndex))
    (pair : ValidatorIndex × ValidatorIndex) :
    Except AccessorError (BeaconState preset .hegota × List (ValidatorIndex × ValidatorIndex)) := do
  let (pre, applied) := step
  -- The balances are those that the earlier passes left, so a target's grows with each source.
  --
  -- Both sums are `Gwei` additions, which fail on overflow.
  let consolidated ← liftArith
    (addChecked (← getBalance pre pair.1) (← getBalance pre pair.2))
  let limit ← liftArith
    (addChecked preset.MAX_EFFECTIVE_BALANCE_PQ preset.EFFECTIVE_BALANCE_INCREMENT)
  if consolidated > limit then return (pre, applied)
  -- The spec's `targets` are the targets of the applied pairs.
  return (← applyUpgradeConsolidation pre pair.1 pair.2, applied ++ [pair])

/-- The first maximum of `get_upgrade_max_effective_balance` (fork.md :151–157).

It is the sweep threshold in Gwei.

When the threshold is out of range, it is the Heze maximum of the validator. -/
def upgradeThresholdMax (pre : BeaconState preset .hegota)
    (registration : ValidatorPQRegistration) : Except AccessorError Gwei := do
  let threshold ← liftArith
    (mulChecked registration.sweepThreshold.toUInt64 preset.EFFECTIVE_BALANCE_INCREMENT)
  if threshold < preset.MIN_ACTIVATION_BALANCE || threshold > preset.MAX_EFFECTIVE_BALANCE_PQ then
    -- The Heze maximum effective balance, by the credentials as Electra reads them.
    return getMaxEffectiveBalance preset (← getValidator pre registration.validatorIndex)
  return threshold

/-- PQ `get_upgrade_max_effective_balance` (fork.md :143–163).

It is the maximum effective balance for the validator of a registration.

It is the sweep threshold, or the Heze maximum when that is out of range.

When the balance is more than one increment above it, it rises to the balance in whole increments.

It rises at most to `MAX_EFFECTIVE_BALANCE_PQ`. -/
def getUpgradeMaxEffectiveBalance (pre : BeaconState preset .hegota)
    (registration : ValidatorPQRegistration) : Except AccessorError Gwei := do
  let maxEffectiveBalance ← upgradeThresholdMax pre registration
  let balance ← getBalance pre registration.validatorIndex
  let raised ← liftArith (addChecked maxEffectiveBalance preset.EFFECTIVE_BALANCE_INCREMENT)
  if raised < balance then
    -- `balance % EFFECTIVE_BALANCE_INCREMENT` fails for a zero increment.
    if preset.EFFECTIVE_BALANCE_INCREMENT = 0 then throw (.arith .divisionByZero)
    return min (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT)
      preset.MAX_EFFECTIVE_BALANCE_PQ
  return maxEffectiveBalance

/-- `0x01` credentials become `0x02`, and the rest of the credentials stays (fork.md :222–225). -/
def upgradeCompoundingCredentials (validator : Validator) : Validator :=
  if hasEth1WithdrawalCredential validator then
    { validator with withdrawalCredentials :=
      validator.withdrawalCredentials.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0] }
  else validator

/-- Compounding credentials store the maximum effective balance (fork.md :226–227).

Other credentials stay. -/
def storeUpgradeMaxEffectiveBalance (preset : Preset) (validator : Validator)
    (maxEffectiveBalance : Gwei) : Except AccessorError Validator := do
  if hasCompoundingWithdrawalCredential validator then
    -- Dividing the maximum by the increment fails for a zero increment.
    if preset.EFFECTIVE_BALANCE_INCREMENT = 0 then throw (.arith .divisionByZero)
    -- `Uint16` fails from `2^16` on (fork.md :77).
    if 2 ^ 16 ≤ (maxEffectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat then
      throw (.arith .overflow)
    return setMaxEffectiveBalance preset validator maxEffectiveBalance
  return validator

/-- One pass of the second loop of `process_validator_pq_registrations` (fork.md :218–232).

Execution credentials become compounding, and compounding credentials store the maximum.

A target's effective balance is its balance in whole increments.

Every effective balance is capped at the maximum. -/
def upgradeRegistrationStep (targets : List ValidatorIndex) (pre : BeaconState preset .hegota)
    (registration : ValidatorPQRegistration) :
    Except AccessorError (BeaconState preset .hegota) := do
  let index := registration.validatorIndex
  let validator ← getValidator pre index
  let maxEffectiveBalance ← getUpgradeMaxEffectiveBalance pre registration
  let validator ← storeUpgradeMaxEffectiveBalance preset (upgradeCompoundingCredentials validator)
    maxEffectiveBalance
  -- A target counts its consolidated balance at once.
  let effectiveBalance ← if targets.contains index then do
      let balance ← getBalance pre index
      if preset.EFFECTIVE_BALANCE_INCREMENT = 0 then throw (.arith .divisionByZero)
      pure (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT)
    else pure validator.effectiveBalance
  pre.setValidator index
    { validator with effectiveBalance := min effectiveBalance maxEffectiveBalance }

/-- PQ `remove_unfinalized_registrations`, at spec cf754297d.

It removes each validator registration last written after the finalized slot.

The finalized slot is the first slot of the finalized epoch.

Its validator counts as unregistered, even if an earlier version of the registration was finalized.

Registrations into another validator are removed by the same rule. -/
abbrev removeUnfinalizedRegistrations (pre : BeaconState preset .hegota) :
    BeaconState preset .hegota :=
  -- A registration stays when its slot `s` has `s <= e * SLOTS_PER_EPOCH`, for finalized epoch `e`.
  --
  -- The product is taken in `Nat`, so this step cannot fail.
  --
  -- The specification fails when the product overflows 64 bits, and the upgrade checks that first.
  let finalizedSlot := pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat
  let kept := (pre.validatorPqRegistrations (by decide)).data.filter
    (·.slot.toNat ≤ finalizedSlot)
  { pre with validatorPqRegistrations := fun _ => ⟨kept⟩ }

/-- PQ `process_validator_pq_registrations`, at spec 50179bbb9 (fork.md :206–233).

It consolidates each validator that registered a matching consolidation into its target.

From ad64fb622 it skips a consolidation whose two balances exceed the PQ cap plus one increment.

Only the applied targets count as targets.

Then it sets the credentials and caps the effective balance of each self-registered validator.

It reads the balances after the consolidations.

It keeps the registrations and the pending queues.

Where the specification fails, it is an error: on a generic preset, or at an unknown index.

The Lean name stays from the earlier merge, which its readers cite. -/
def mergeConsolidationRegistrations (pre : BeaconState preset .hegota) :
    Except AccessorError (BeaconState preset .hegota) := do
  let (pre, applied) ← (getConsolidationTargets pre).foldlM applyCappedConsolidation (pre, [])
  -- The set of the applied targets, read only for membership.
  (upgradeValidatorRegistrations pre).foldlM (upgradeRegistrationStep (applied.map (·.2))) pre

end EthLib.Consensus
