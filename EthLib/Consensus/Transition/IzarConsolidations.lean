module

public import EthLib.Consensus.Mutators

/-!
# The order and the eligibility of the consolidations at the Izar upgrade

`process_consolidations` collects the consolidations of the Heze state and applies each valid one.

The pending consolidations come first, in queue order.

The consolidations by PQ registration follow, in registration order: each record written at or before the finalized slot that names another validator, whose source has not initiated an exit.

The exit guard applies only to consolidations by PQ registration.

`is_valid_consolidation` checks the source and the target in the upgraded state, and whether the target kept its legacy key, which compares with the key of the Heze state.

The source must have been activated and must not be slashed.

The target must not have initiated an exit, and it must hold a PQ registration for itself.

This module is independent of the validator of the upgraded state.

The caller reads each party into a `ConsolidationParty` and the target's `max_effective_balance`.

`applyConsolidation` moves the balance; `processConsolidations` runs the whole step.

`apply_consolidation` changes only balances, so the fields of a party stay the same through the pairs.

The source is `is_valid_consolidation` and `process_consolidations` in izar/fork.md at ethlabs-org/consensus-specs 1880af939, unchanged from 28bf3801c.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- The fields of a validator of the upgraded state that `is_valid_consolidation` reads. -/
structure ConsolidationParty where
  /-- The epoch from which the validator is active. -/
  activationEpoch : Epoch
  /-- Whether the validator has been slashed. -/
  slashed : Bool
  /-- The epoch at which the validator exits, or `FAR_FUTURE_EPOCH`. -/
  exitEpoch : Epoch
  /-- Whether the upgrade gave the validator its legacy key, so it has no PQ registration for itself.

  This is `is_legacy_validator`: the key of the upgraded state equals `compute_legacy_xmss_pubkey` of the key of the Heze state. -/
  legacy : Bool
  deriving DecidableEq, Repr

/-- Izar `is_valid_consolidation`, on the source and the target read from the upgraded state.

`currentEpoch` is the current epoch of the upgraded state. -/
def isValidConsolidation (currentEpoch : Epoch) (source target : ConsolidationParty) : Bool :=
  -- The source must be activated, and not slashed.
  !(source.activationEpoch > currentEpoch) && !source.slashed &&
  -- The target must not have initiated an exit, and must be a PQ validator.
  target.exitEpoch == FAR_FUTURE_EPOCH && !target.legacy

/-- The pending consolidations of the Heze state, in queue order. -/
def pendingConsolidationPairs (pre : BeaconState preset .hegota) :
    List (ValidatorIndex × ValidatorIndex) :=
  (pre.pendingConsolidations (by decide)).data.toList.map fun p => (p.sourceIndex, p.targetIndex)

/-- The consolidations by PQ registration among `regs`, in registration order.

A record counts when it was written at or before `finalizedSlot` and names another validator.

Its source must not have initiated an exit: `exitEpoch i` is the exit epoch of validator `i` before the upgrade.

The source is read only for such a record, as the specification's `and` does. -/
def pqConsolidationPairsOf (regs : List ValidatorPQRegistration) (finalizedSlot : Nat)
    (exitEpoch : ValidatorIndex → Except AccessorError Epoch) :
    Except AccessorError (List (ValidatorIndex × ValidatorIndex)) :=
  regs.filterMapM fun r =>
    if r.slot.toNat ≤ finalizedSlot ∧ r.validatorIndex ≠ r.targetIndex then do
      let exit ← exitEpoch r.validatorIndex
      return if exit = FAR_FUTURE_EPOCH then some (r.validatorIndex, r.targetIndex) else none
    else return none

/-- The consolidations by PQ registration of the Heze state, in registration order.

The finalized slot is the first slot of the finalized epoch, taken in `Nat`.

This matches the specification only below 2^64: there `compute_start_slot_at_epoch` fails.

The upgrade must check that overflow before it collects the consolidations, as `upgradeToIzar` does for the selection. -/
def pqConsolidationPairs (pre : BeaconState preset .hegota) :
    Except AccessorError (List (ValidatorIndex × ValidatorIndex)) :=
  pqConsolidationPairsOf (pre.validatorPqRegistrations (by decide)).data.toList
    (pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat)
    fun i => return (← getValidator pre i).exitEpoch

/-- The consolidations that `process_consolidations` considers, in order: the pending ones first. -/
def consolidationPairs (pre : BeaconState preset .hegota) :
    Except AccessorError (List (ValidatorIndex × ValidatorIndex)) := do
  return pendingConsolidationPairs pre ++ (← pqConsolidationPairs pre)

/-- Izar `process_consolidations`, for a state `σ` of the upgrade with its own reader and `apply_consolidation`.

`party post i` reads validator `i` of the upgraded state; an absent index is an error.

`apply post source target` is `apply_consolidation`.

Each pair is checked on the state after the pairs before it, as in the specification. -/
def processConsolidationsWith {σ ε : Type} (pairs : List (ValidatorIndex × ValidatorIndex))
    (currentEpoch : Epoch) (party : σ → ValidatorIndex → Except ε ConsolidationParty)
    (apply : σ → ValidatorIndex → ValidatorIndex → Except ε σ) (post : σ) : Except ε σ :=
  pairs.foldlM (init := post) fun post (source, target) => do
    -- `is_valid_consolidation` reads the source and then the target.
    let s ← party post source
    let t ← party post target
    if isValidConsolidation currentEpoch s t then apply post source target else return post

/-- Izar `apply_consolidation`: move the unlocked balance of the source that fits below the target's threshold.

`maxEffective post i` reads `max_effective_balance` of validator `i` of the upgraded state.

The locked balance is Electra `get_pending_balance_to_withdraw` of the source in the Heze state.

The source is lowered first, and then the target is raised from the lowered state.

So a consolidation of a validator into itself keeps its balance.

It changes only balances; the effective balances are updated once, at the end of the upgrade. -/
def applyConsolidation {fork : Fork} (pre : BeaconState preset .hegota)
    (maxEffective : BeaconState preset fork → ValidatorIndex → Except AccessorError Gwei)
    (post : BeaconState preset fork) (source target : ValidatorIndex) :
    Except AccessorError (BeaconState preset fork) := do
  -- The capacity of the target: its threshold less its balance, or 0.
  let capacity := saturatingSub (← maxEffective post target) (← getBalance post target)
  -- The balance of the source less what its pending partial withdrawals hold, or 0.
  let unlocked := saturatingSub (← getBalance post source)
    (← getPendingBalanceToWithdraw pre (by decide) source)
  let moved := min capacity unlocked
  let lowered ← decreaseBalance post source moved
  increaseBalance lowered target moved

/-- Izar `process_consolidations`: the pending consolidations, then those by PQ registration, each
applied when it is valid.

`currentEpoch` is the current epoch of the upgraded state, and `party post i` reads validator `i` of it. -/
def processConsolidations {fork : Fork} (pre : BeaconState preset .hegota) (currentEpoch : Epoch)
    (party : BeaconState preset fork → ValidatorIndex → Except AccessorError ConsolidationParty)
    (maxEffective : BeaconState preset fork → ValidatorIndex → Except AccessorError Gwei)
    (post : BeaconState preset fork) : Except AccessorError (BeaconState preset fork) := do
  processConsolidationsWith (← consolidationPairs pre) currentEpoch party
    (applyConsolidation pre maxEffective) post

end EthLib.Consensus
