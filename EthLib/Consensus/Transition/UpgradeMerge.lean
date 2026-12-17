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

Then it applies registered pairs followed by pending pairs (57b4de616, fork.md :208–240).

The target must hold a registration for itself (:73–86) and be compounding after the switch.

The larger of the resolved request and the initial effective balance caps each target.

Last, each applied target takes its consolidated balance as its effective balance (:194–203).

The transfers leave the thresholds unchanged.

The upgrade stores the thresholds in the validators it builds.

The registrations and the pending queues stay as they are.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset}

/-- PQ `get_validator_pq_registrations` (57b4de616, fork.md :251–265).

It leaves out a registration that holds a validator's derived key.

A derived key is the XMSS key derived from the BLS key of a validator.

Anyone can compute such a key, so two validators could otherwise share one XMSS key.

The derived keys sit in a search tree, so each registration looks its key up in `O(log V)` steps. -/
def nonLegacyRegistrations (pre : BeaconState preset .hegota) :
    Array ValidatorPQRegistration :=
  let legacy : Std.TreeSet (Vector UInt8 36) :=
    .ofList (pre.validators.data.toList.map fun v => computeLegacyXmssPubkey v.pubkey.bytes)
  (pre.validatorPqRegistrations (by decide)).data.filter fun r =>
    !legacy.contains (pqKey r.pqData)

def upgradeValidatorRegistrations (pre : BeaconState preset .hegota) :
    Array ValidatorPQRegistration :=
  (nonLegacyRegistrations pre).filter fun r => !isConsolidationEntry r

/-- Pair selection after the legacy-key filter, without deduplication. -/
def consolidationPairs (entries : Array ValidatorPQRegistration)
    (queue : List PendingConsolidation) : List (ValidatorIndex × ValidatorIndex) :=
  let registered := entries.filter fun r => !isConsolidationEntry r
  let pairs := entries.toList.filter fun r =>
    isConsolidationEntry r && registered.any (·.validatorIndex == r.targetIndex)
  pairs.map (fun r => (r.validatorIndex, r.targetIndex)) ++
    queue.map fun p => (p.sourceIndex, p.targetIndex)

/-- PQ `get_consolidation_targets` (57b4de616): append the entire queue in FIFO order. -/
def getConsolidationTargets (pre : BeaconState preset .hegota) :
    List (ValidatorIndex × ValidatorIndex) :=
  consolidationPairs (nonLegacyRegistrations pre) (pre.pendingConsolidations (by decide)).data.toList

/-- Local #6013 rule after 57b4de616: move `amount` and cap the source's effective balance
at the rounded remainder. Even a zero remainder leaves both epochs to `compute_validators`. -/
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
  pre.setValidator source { sourceValidator with effectiveBalance := effective }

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
    return (pre, thresholds.insert index.toNat (max threshold validator.effectiveBalance))
  return (pre, thresholds)

/-- The first loop of `process_validator_pq_registrations` (fork.md :168–182).

It runs over the registrations that `get_validator_pq_registrations` keeps. -/
def upgradeCredentials (pre : BeaconState preset .hegota) :
    Except AccessorError (BeaconState preset .hegota × Std.TreeMap Nat Gwei) :=
  (upgradeValidatorRegistrations pre).foldlM upgradeCredentialsStep (pre, ∅)

/-- One pass of the second loop of `process_validator_pq_registrations` (fork.md :185–195).

It skips a consolidation whose target recorded no threshold, so is not compounding.

It checks the source at the upgrade. Heze checks the target at registration.

It skips a target whose actual balance already meets its fixed threshold.

Otherwise the source moves as much as fits in the target up to that cap, in registration order.

It appends the transfer, with its amount, to `applied`. -/
def applyCappedConsolidation (thresholds : Std.TreeMap Nat Gwei)
    (step : BeaconState preset .hegota × List (ValidatorIndex × ValidatorIndex × Gwei))
    (pair : ValidatorIndex × ValidatorIndex) :
    Except AccessorError
      (BeaconState preset .hegota × List (ValidatorIndex × ValidatorIndex × Gwei)) := do
  let (pre, applied) := step
  let source ← getValidator pre pair.1
  if source.activationEpoch > getCurrentEpoch pre || source.slashed then return (pre, applied)
  if !thresholds.contains pair.2.toNat then return (pre, applied)
  -- The balances are those that the earlier passes left, so a target's grows with each source.
  let targetBalance ← getBalance pre pair.2
  let cap := thresholds.getD pair.2.toNat 0
  if targetBalance ≥ cap then return (pre, applied)
  -- The room is positive here, so the subtraction does not wrap.
  let amount := min (← getBalance pre pair.1) (cap - targetBalance)
  -- The spec's `targets` are the targets of the applied transfers.
  let pre ← applyUpgradeConsolidation pre pair.1 pair.2 amount
  return (pre, applied ++ [(pair.1, pair.2, amount)])

/-- One pass of the third loop of `process_validator_pq_registrations` (fork.md :198–204).

It is the pass for the threshold `t` recorded at position `i`.

An applied target first takes its consolidated balance in whole increments as its effective balance.

The original threshold caps that effective balance and stays fixed. -/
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
    let effective := min (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT) threshold
    let pre ← pre.setValidator index { validator with effectiveBalance := effective }
    return (pre, thresholds)
  return (pre, thresholds)

/-- The third loop of `process_validator_pq_registrations` (fork.md :198–204).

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

/-- PQ `process_validator_pq_registrations`, at spec 57b4de616 (fork.md :208–240).

It switches credentials and records thresholds.

It fills each target from its sources, in order, up to its fixed threshold.

Then `raiseThresholds` updates only the effective balances of applied targets.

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
