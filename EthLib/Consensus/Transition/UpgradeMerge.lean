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

The upgrade to PQ first switches the credentials of the registered validators (spec 92a86d882,
fork.md :183–197).

Then it consolidates each such validator into its target, with no churn (:199–207).

The target must hold a registration for itself (:91–104) and be compounding after the switch.

A consolidation that leaves its target more than one increment above the PQ cap is skipped.

Last, one pass over the validators sets each registered one's threshold, and clears the stored cap
of the others (:209–224).

The registrations and the pending queues stay as they are.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset}

/-- PQ `get_validator_pq_registrations` (92a86d882, fork.md :236–249): the self-registrations.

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

/-- One pass of the dictionary of `get_consolidation_targets` (92a86d882, fork.md :99–104).

A registration into another validator counts when that validator holds a self-registration in
`registered`. -/
def consolidationTargetStep (registered : Array ValidatorPQRegistration)
    (targetOf : List (ValidatorIndex × ValidatorIndex)) (registration : ValidatorPQRegistration) :
    List (ValidatorIndex × ValidatorIndex) :=
  if !isConsolidationEntry registration then targetOf else
  if registered.any (·.validatorIndex == registration.targetIndex) then
    -- A later registration of a source overwrites its target in place.
    setConsolidationTarget targetOf registration.validatorIndex registration.targetIndex
  else targetOf

/-- PQ `get_consolidation_targets` (92a86d882, fork.md :91–104), read on `pre`.

It gives the target of each consolidation whose target holds a registration for itself.

They come as pairs of a source and its target, in the order of the dictionary. -/
def getConsolidationTargets (pre : BeaconState preset .hegota) :
    List (ValidatorIndex × ValidatorIndex) :=
  (pre.validatorPqRegistrations (by decide)).data.foldl
    (consolidationTargetStep (upgradeValidatorRegistrations pre)) []

/-- PQ `apply_upgrade_consolidation` (92a86d882, fork.md :112–126): move `source`'s balance into `target`.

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

/-- The threshold of a registration in Gwei (92a86d882, fork.md :187–189).

It is the sweep threshold in increments, or the Heze maximum of the validator when out of range. -/
def upgradeThresholdMax (preset : Preset) (raw : UInt16) (validator : Validator) :
    Except AccessorError Gwei := do
  let threshold ← liftArith (mulChecked raw.toUInt64 preset.EFFECTIVE_BALANCE_INCREMENT)
  if threshold < preset.MIN_ACTIVATION_BALANCE || threshold > preset.MAX_EFFECTIVE_BALANCE_PQ then
    -- The Heze maximum effective balance, by the credentials before any switch to `0x02`.
    return getMaxEffectiveBalance preset validator
  return threshold

/-- Whether a registered `0x01` validator keeps its credentials (fork.md :190–192).

Its threshold is `MIN_ACTIVATION_BALANCE`, so it keeps the Heze sweep. -/
def keepsEth1Credentials (preset : Preset) (threshold : Gwei) : Bool :=
  threshold == preset.MIN_ACTIVATION_BALANCE

/-- `0x01` credentials become `0x02`, and the rest of the credentials stays (fork.md :193–195). -/
def upgradeCompoundingCredentials (validator : Validator) : Validator :=
  if hasEth1WithdrawalCredential validator then
    { validator with withdrawalCredentials :=
      validator.withdrawalCredentials.set 0 COMPOUNDING_WITHDRAWAL_PREFIX[0] }
  else validator

/-- One pass of the first loop of `process_validator_pq_registrations` (fork.md :184–197).

A `0x01` validator switches to `0x02` unless `keepsEth1Credentials`.

A validator that is then compounding records its threshold, by position, in `thresholds`. -/
def upgradeCredentialsStep
    (step : BeaconState preset .hegota × Std.TreeMap Nat Gwei)
    (registration : ValidatorPQRegistration) :
    Except AccessorError (BeaconState preset .hegota × Std.TreeMap Nat Gwei) := do
  let (pre, thresholds) := step
  let index := registration.validatorIndex
  let validator ← getValidator pre index
  let threshold ← upgradeThresholdMax preset registration.sweepThreshold validator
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

/-- The first loop of `process_validator_pq_registrations`, over the registrations that
`get_validator_pq_registrations` keeps (fork.md :183–197). -/
def upgradeCredentials (pre : BeaconState preset .hegota) :
    Except AccessorError (BeaconState preset .hegota × Std.TreeMap Nat Gwei) :=
  (upgradeValidatorRegistrations pre).foldlM upgradeCredentialsStep (pre, ∅)

/-- One pass of the second loop of `process_validator_pq_registrations` (fork.md :200–207).

It skips a consolidation whose target recorded no threshold, so is not compounding.

It also skips one whose two balances exceed the PQ cap plus one increment.

Otherwise it applies the consolidation and appends its pair to `applied`. -/
def applyCappedConsolidation (thresholds : Std.TreeMap Nat Gwei)
    (step : BeaconState preset .hegota × List (ValidatorIndex × ValidatorIndex))
    (pair : ValidatorIndex × ValidatorIndex) :
    Except AccessorError (BeaconState preset .hegota × List (ValidatorIndex × ValidatorIndex)) := do
  let (pre, applied) := step
  if !thresholds.contains pair.2.toNat then return (pre, applied)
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

/-- PQ `set_max_effective_balance` as the upgrade calls it (fork.md :74–81).

It fails for a zero increment, and for a count of increments from `2^16` on. -/
def storeUpgradeMaxEffectiveBalance (preset : Preset) (validator : Validator)
    (maxEffectiveBalance : Gwei) : Except AccessorError Validator := do
  -- Dividing the maximum by the increment fails for a zero increment.
  if preset.EFFECTIVE_BALANCE_INCREMENT = 0 then throw (.arith .divisionByZero)
  -- `Uint16` fails from `2^16` on (fork.md :79).
  if 2 ^ 16 ≤ (maxEffectiveBalance / preset.EFFECTIVE_BALANCE_INCREMENT).toNat then
    throw (.arith .overflow)
  return setMaxEffectiveBalance preset validator maxEffectiveBalance

/-- One pass of the third loop of `process_validator_pq_registrations` (fork.md :209–224), at
position `i`.

A compounding validator without a threshold stores a zero cap, so its cap reads as the Heze
maximum.

One with a threshold stores it, raised to its balance in whole increments up to
`MAX_EFFECTIVE_BALANCE_PQ` when more than one increment below it.

Its effective balance is capped there, after an applied target takes its balance in whole
increments. -/
def upgradeValidatorStep (targets : List ValidatorIndex) (thresholds : Std.TreeMap Nat Gwei)
    (pre : BeaconState preset .hegota) (i : Nat) :
    Except AccessorError (BeaconState preset .hegota) := do
  -- A position of a registry within its limit fits 64 bits, as in the other loops of the library.
  let index := i.toUInt64
  let validator ← getValidator pre index
  if !hasCompoundingWithdrawalCredential validator then return pre
  match thresholds[index.toNat]? with
  | none => pre.setValidator index (← storeUpgradeMaxEffectiveBalance preset validator 0)
  | some threshold =>
    let balance ← getBalance pre index
    -- `balance % EFFECTIVE_BALANCE_INCREMENT` fails for a zero increment.
    if preset.EFFECTIVE_BALANCE_INCREMENT = 0 then throw (.arith .divisionByZero)
    let rounded := balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT
    let raised ← liftArith (addChecked threshold preset.EFFECTIVE_BALANCE_INCREMENT)
    let threshold := if raised < balance then min rounded preset.MAX_EFFECTIVE_BALANCE_PQ
      else threshold
    let validator ← storeUpgradeMaxEffectiveBalance preset validator threshold
    -- Only an applied target counts its consolidated balance at once.
    let effective := if targets.contains index then rounded else validator.effectiveBalance
    pre.setValidator index { validator with effectiveBalance := min effective threshold }

/-- The third loop of `process_validator_pq_registrations` (fork.md :209–224), over the positions in
order. -/
def registrationPass (targets : List ValidatorIndex) (thresholds : Std.TreeMap Nat Gwei)
    (pre : BeaconState preset .hegota) : Except AccessorError (BeaconState preset .hegota) :=
  (List.range pre.validators.data.size).foldlM (upgradeValidatorStep targets thresholds) pre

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

/-- PQ `process_validator_pq_registrations`, at spec 92a86d882 (fork.md :178–224).

It switches credentials and records thresholds, applies each consolidation into a compounding
target that the PQ cap allows, then runs `registrationPass`.

The Lean name stays from the earlier merge, which its readers cite. -/
def mergeConsolidationRegistrations (pre : BeaconState preset .hegota) :
    Except AccessorError (BeaconState preset .hegota) := do
  let (pre, thresholds) ← upgradeCredentials pre
  let (pre, applied) ←
    (getConsolidationTargets pre).foldlM (applyCappedConsolidation thresholds) (pre, [])
  -- The set of the applied targets, read only for membership.
  registrationPass (applied.map (·.2)) thresholds pre

end EthLib.Consensus
