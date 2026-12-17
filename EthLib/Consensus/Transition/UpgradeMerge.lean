module

public import EthLib.Consensus.Credentials
public import EthLib.Consensus.DepositPubkey
public import EthLib.Consensus.Transition.BuilderRequests
public import EthLib.Consensus.Transition.PqRegistrations
public import EthLib.Consensus.Transition.Requests
import Std.Data.TreeSet

/-!
# The consolidation entries at the Izar fork

Heze lets a validator register a consolidation into a target, which it names by its index.

The upgrade keeps credentials intact and applies registered pairs before pending pairs.

The target must hold a registration for itself with a nonlegacy key.

The larger of the resolved request and the initial effective balance caps each target.

Each transfer raises the target's effective balance to at least its rounded balance.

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

/-- All registered pairs followed by the queue, without deduplication or redirection. -/
def consolidationPairs (entries : Array ValidatorPQRegistration)
    (queue : List PendingConsolidation) : List (ValidatorIndex × ValidatorIndex) :=
  let pairs := entries.toList.filter isConsolidationEntry
  pairs.map (fun r => (r.validatorIndex, r.targetIndex)) ++
    queue.map fun p => (p.sourceIndex, p.targetIndex)

/-- PQ `get_consolidation_targets` (57b4de616): append the entire queue in FIFO order. -/
def getConsolidationTargets (pre : BeaconState preset .hegota) :
    List (ValidatorIndex × ValidatorIndex) :=
  consolidationPairs (pre.validatorPqRegistrations (by decide)).data
    (pre.pendingConsolidations (by decide)).data.toList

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
  let pre ← pre.setValidator source { sourceValidator with effectiveBalance := effective }
  let targetValidator ← getValidator pre target
  let balance ← getBalance pre target
  let raised := max targetValidator.effectiveBalance
    (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT)
  pre.setValidator target { targetValidator with effectiveBalance := raised }

/-- The threshold of a registration in Gwei (60f972c2b, fork.md :172–174).

It is the sweep threshold in increments, or the Heze maximum of the validator when out of range. -/
def registrationThreshold (preset : Preset) (raw : UInt16) (validator : Validator) :
    Except AccessorError Gwei := do
  let threshold ← liftArith (mulChecked raw.toUInt64 preset.EFFECTIVE_BALANCE_INCREMENT)
  if threshold < preset.MIN_ACTIVATION_BALANCE || threshold > preset.MAX_EFFECTIVE_BALANCE_PQ then
    return getMaxEffectiveBalance preset validator
  return threshold

/-- Record a self-registration's threshold without changing the validator. -/
def upgradeCredentialsStep
    (step : BeaconState preset .hegota × Std.TreeMap Nat Gwei)
    (registration : ValidatorPQRegistration) :
    Except AccessorError (BeaconState preset .hegota × Std.TreeMap Nat Gwei) := do
  let (pre, thresholds) := step
  let index := registration.validatorIndex
  let validator ← getValidator pre index
  let threshold ← registrationThreshold preset registration.sweepThreshold validator
  return (pre, thresholds.insert index.toNat (max threshold validator.effectiveBalance))

/-- The first loop of `process_validator_pq_registrations` (fork.md :168–182).

It runs over the registrations that `get_validator_pq_registrations` keeps. -/
def upgradeCredentials (pre : BeaconState preset .hegota) :
    Except AccessorError (BeaconState preset .hegota × Std.TreeMap Nat Gwei) :=
  (upgradeValidatorRegistrations pre).foldlM upgradeCredentialsStep (pre, ∅)

/-- One pass of the second loop of `process_validator_pq_registrations` (fork.md :185–195).

It skips a consolidation whose target recorded no threshold.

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
  let pre ← applyUpgradeConsolidation pre pair.1 pair.2 amount
  return (pre, applied ++ [(pair.1, pair.2, amount)])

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

/-- Fix the thresholds before the first transfer. Each transfer uses the live balances. -/
def processValidatorPqRegistrations (pre : BeaconState preset .hegota) :
    Except AccessorError (BeaconState preset .hegota × Std.TreeMap Nat Gwei) := do
  let (pre, thresholds) ← upgradeCredentials pre
  let (pre, _) ←
    (getConsolidationTargets pre).foldlM (applyCappedConsolidation thresholds) (pre, [])
  return (pre, thresholds)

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
