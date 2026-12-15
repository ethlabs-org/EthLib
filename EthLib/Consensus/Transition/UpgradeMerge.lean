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

The upgrade to PQ first switches the credentials of the registered validators.

That is the first loop at spec 60f972c2b, fork.md :168–182.

Then it consolidates each such validator into its target, with no churn (:184–192).

The target must hold a registration for itself (:73–86) and be compounding after the switch.

A consolidation that leaves its target more than one increment above the PQ cap is skipped.

Last, each applied target takes its consolidated balance as its effective balance (:194–203).

Each threshold rises to its validator's effective balance.

The upgrade stores the thresholds in the validators it builds.

The registrations and the pending queues stay as they are.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset}

/-- PQ `get_validator_pq_registrations` (60f972c2b, fork.md :215–228): the self-registrations.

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

/-- One pass of the dictionary of `get_consolidation_targets` (60f972c2b, fork.md :82–86).

A registration into another validator counts when that validator holds a self-registration.

The self-registration is one in `registered`. -/
def consolidationTargetStep (registered : Array ValidatorPQRegistration)
    (targetOf : List (ValidatorIndex × ValidatorIndex)) (registration : ValidatorPQRegistration) :
    List (ValidatorIndex × ValidatorIndex) :=
  if !isConsolidationEntry registration then targetOf else
  if registered.any (·.validatorIndex == registration.targetIndex) then
    -- A later registration of a source overwrites its target in place.
    setConsolidationTarget targetOf registration.validatorIndex registration.targetIndex
  else targetOf

/-- PQ `get_consolidation_targets` (60f972c2b, fork.md :73–86), read on `pre`.

It gives the target of each consolidation whose target holds a registration for itself.

They come as pairs of a source and its target, in the order of the dictionary. -/
def getConsolidationTargets (pre : BeaconState preset .hegota) :
    List (ValidatorIndex × ValidatorIndex) :=
  (pre.validatorPqRegistrations (by decide)).data.foldl
    (consolidationTargetStep (upgradeValidatorRegistrations pre)) []

/-- PQ `apply_upgrade_consolidation` (b2ac52cef, fork.md :104–123): move `amount` to `target`.

The source's effective balance falls to its remainder in whole increments, if that is lower.

A source left with no balance exits and is withdrawable at the upgrade epoch.

A source with a remainder keeps its epochs here; `compute_validators` exits it, unregistered. -/
def applyUpgradeConsolidation (pre : BeaconState preset .hegota) (source target : ValidatorIndex)
    (amount : Gwei) : Except AccessorError (BeaconState preset .hegota) := do
  let pre ← increaseBalance pre target amount
  let pre ← decreaseBalance pre source amount
  let sourceValidator ← getValidator pre source
  let balance ← getBalance pre source
  -- `balance % EFFECTIVE_BALANCE_INCREMENT` fails for a zero increment.
  if preset.EFFECTIVE_BALANCE_INCREMENT = 0 then throw (.arith .divisionByZero)
  let effective := min sourceValidator.effectiveBalance
    (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT)
  if balance = 0 then
    -- The current epoch of the Heze state, which fails for `SLOTS_PER_EPOCH = 0`.
    let epoch ← liftArith (divChecked pre.slot preset.SLOTS_PER_EPOCH)
    pre.setValidator source
      { sourceValidator with
        effectiveBalance := effective
        exitEpoch := epoch
        withdrawableEpoch := epoch }
  else pre.setValidator source { sourceValidator with effectiveBalance := effective }

/-- The threshold of a registration in Gwei (60f972c2b, fork.md :172–174).

It is the sweep threshold in increments, or the Heze maximum of the validator when out of range. -/
def registrationThreshold (preset : Preset) (raw : UInt16) (validator : Validator) :
    Except AccessorError Gwei := do
  let threshold ← liftArith (mulChecked raw.toUInt64 preset.EFFECTIVE_BALANCE_INCREMENT)
  if threshold < preset.MIN_ACTIVATION_BALANCE || threshold > preset.MAX_EFFECTIVE_BALANCE_PQ then
    -- The Heze maximum effective balance, by the credentials before any switch to `0x02`.
    return getMaxEffectiveBalance preset validator
  return threshold

/-- Whether a registered `0x01` validator keeps its credentials (fork.md :175–177).

Its threshold is `MIN_ACTIVATION_BALANCE`, so it keeps the Heze sweep. -/
def keepsEth1Credentials (preset : Preset) (threshold : Gwei) : Bool :=
  threshold == preset.MIN_ACTIVATION_BALANCE

/-- `0x01` credentials become `0x02`, and the rest of the credentials stays (fork.md :178–180). -/
def upgradeCompoundingCredentials (validator : Validator) : Validator :=
  if hasEth1WithdrawalCredential validator then
    { validator with withdrawalCredentials :=
      validator.withdrawalCredentials.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0] }
  else validator

/-- One pass of the first loop of `process_validator_pq_registrations` (fork.md :169–182).

A `0x01` validator switches to `0x02` unless `keepsEth1Credentials`.

A validator that is then compounding records its threshold, by position, in `thresholds`. -/
def upgradeCredentialsStep
    (step : BeaconState preset .hegota × Std.TreeMap Nat Gwei)
    (registration : ValidatorPQRegistration) :
    Except AccessorError (BeaconState preset .hegota × Std.TreeMap Nat Gwei) := do
  let (pre, thresholds) := step
  let index := registration.validatorIndex
  let validator ← getValidator pre index
  let threshold ← registrationThreshold preset registration.sweepThreshold validator
  if hasEth1WithdrawalCredential validator && keepsEth1Credentials preset threshold then
    return (pre, thresholds)
  -- Only a switch from `0x01` writes the validator.
  let pre ← if hasEth1WithdrawalCredential validator then
      pre.setValidator index (upgradeCompoundingCredentials validator)
    else pure pre
  if hasCompoundingWithdrawalCredential (upgradeCompoundingCredentials validator) then
    -- A later registration of a position overwrites its threshold.
    return (pre, thresholds.insert index.toNat threshold)
  return (pre, thresholds)

/-- The first loop of `process_validator_pq_registrations` (fork.md :168–182).

It runs over the registrations that `get_validator_pq_registrations` keeps. -/
def upgradeCredentials (pre : BeaconState preset .hegota) :
    Except AccessorError (BeaconState preset .hegota × Std.TreeMap Nat Gwei) :=
  (upgradeValidatorRegistrations pre).foldlM upgradeCredentialsStep (pre, ∅)

/-- One pass of the second loop of `process_validator_pq_registrations` (fork.md :182–193).

It skips a consolidation whose target recorded no threshold, so is not compounding.

From fe6624861 it skips one whose source or target is not active at the upgrade epoch.

From b2ac52cef it skips one whose target already holds `MAX_EFFECTIVE_BALANCE_PQ`.

Otherwise the source moves as much as fits in the target up to that cap, in registration order.

It appends the transfer, with its amount, to `applied`. -/
def applyCappedConsolidation (thresholds : Std.TreeMap Nat Gwei)
    (step : BeaconState preset .hegota × List (ValidatorIndex × ValidatorIndex × Gwei))
    (pair : ValidatorIndex × ValidatorIndex) :
    Except AccessorError
      (BeaconState preset .hegota × List (ValidatorIndex × ValidatorIndex × Gwei)) := do
  let (pre, applied) := step
  if !thresholds.contains pair.2.toNat then return (pre, applied)
  -- Both are active at the upgrade epoch, as EIP-7251 requires (fork.md :187–195 at fe6624861).
  --
  -- The first loop writes only credentials and the slot stays, so this is the Heze epoch.
  let epoch := getCurrentEpoch pre
  unless isActiveValidator (← getValidator pre pair.1) epoch do return (pre, applied)
  unless isActiveValidator (← getValidator pre pair.2) epoch do return (pre, applied)
  -- The balances are those that the earlier passes left, so a target's grows with each source.
  let targetBalance ← getBalance pre pair.2
  if targetBalance ≥ preset.MAX_EFFECTIVE_BALANCE_PQ then return (pre, applied)
  -- The room is positive here, so the subtraction does not wrap.
  let amount := min (← getBalance pre pair.1) (preset.MAX_EFFECTIVE_BALANCE_PQ - targetBalance)
  -- The spec's `targets` are the targets of the applied transfers.
  let pre ← applyUpgradeConsolidation pre pair.1 pair.2 amount
  return (pre, applied ++ [(pair.1, pair.2, amount)])

/-- One pass of the third loop of `process_validator_pq_registrations` (fork.md :194–203).

It is the pass for the threshold `t` recorded at position `i`.

An applied target first takes its consolidated balance in whole increments as its effective balance.

That effective balance is at most `MAX_EFFECTIVE_BALANCE_PQ`.

The threshold then rises to the validator's effective balance. -/
def raiseThresholdStep (targets : List ValidatorIndex)
    (step : BeaconState preset .hegota × Std.TreeMap Nat Gwei) (entry : Nat × Gwei) :
    Except AccessorError (BeaconState preset .hegota × Std.TreeMap Nat Gwei) := do
  let (pre, thresholds) := step
  let (i, threshold) := entry
  -- A recorded position is the index of a registration, so it fits 64 bits.
  let index := i.toUInt64
  let validator ← getValidator pre index
  -- Only an applied target counts its consolidated balance at once.
  if targets.contains index then
    let balance ← getBalance pre index
    -- `balance % EFFECTIVE_BALANCE_INCREMENT` fails for a zero increment.
    if preset.EFFECTIVE_BALANCE_INCREMENT = 0 then throw (.arith .divisionByZero)
    let effective := min (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT)
      preset.MAX_EFFECTIVE_BALANCE_PQ
    let pre ← pre.setValidator index { validator with effectiveBalance := effective }
    return (pre, thresholds.insert i (max threshold effective))
  return (pre, thresholds.insert i (max threshold validator.effectiveBalance))

/-- The third loop of `process_validator_pq_registrations` (fork.md :194–203).

It runs over the recorded thresholds.

Each pass writes only its own position, so the order of the dictionary does not matter. -/
def raiseThresholds (targets : List ValidatorIndex) (thresholds : Std.TreeMap Nat Gwei)
    (pre : BeaconState preset .hegota) :
    Except AccessorError (BeaconState preset .hegota × Std.TreeMap Nat Gwei) :=
  thresholds.toList.foldlM (raiseThresholdStep targets) (pre, thresholds)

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

/-- PQ `process_validator_pq_registrations`, at spec b2ac52cef (fork.md :156–203).

It switches credentials and records thresholds.

It fills each target with a threshold from its sources, in order, up to the PQ cap.

Then it raises the thresholds with `raiseThresholds`.

It returns the state, and the sweep threshold of each registered compounding validator. -/
def processValidatorPqRegistrations (pre : BeaconState preset .hegota) :
    Except AccessorError (BeaconState preset .hegota × Std.TreeMap Nat Gwei) := do
  let (pre, thresholds) ← upgradeCredentials pre
  let (pre, applied) ←
    (getConsolidationTargets pre).foldlM (applyCappedConsolidation thresholds) (pre, [])
  -- The set of the applied targets, read only for membership.
  raiseThresholds (applied.map (·.2.1)) thresholds pre

/-- The state that `process_validator_pq_registrations` leaves.

The Lean name stays from the earlier merge, which its readers cite. -/
def mergeConsolidationRegistrations (pre : BeaconState preset .hegota) :
    Except AccessorError (BeaconState preset .hegota) :=
  (·.1) <$> processValidatorPqRegistrations pre

/-- The sweep thresholds that `process_validator_pq_registrations` returns, by position.

They are empty when the pass fails, where the upgrade fails too. -/
def registrationThresholds (pre : BeaconState preset .hegota) : Std.TreeMap Nat Gwei :=
  match processValidatorPqRegistrations pre with
  | .ok (_, sweepThresholds) => sweepThresholds
  | .error _ => ∅

end EthLib.Consensus
