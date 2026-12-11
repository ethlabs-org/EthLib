module

public import EthLib.Consensus.Credentials
public import EthLib.Consensus.Transition.BuilderRequests
public import EthLib.Consensus.Transition.PqRegistrations
public import EthLib.Consensus.Transition.Requests

/-!
# The consolidation entries at the PQ fork

Heze lets a validator register, in place of a key, PQ data naming a target by its BLS public key.

The upgrade to PQ consolidates each such validator into its target, with no churn.

It also removes every consolidation entry, as the [fork specification] (fork.md :79–213) states.

It first finds the qualifying target of each entry on the state before any move.

Then it moves each source's balance, then settles each target's effective balance.

[fork specification]: https://github.com/ethlabs-org/consensus-specs/blob/3d396fa7a/specs/_features/pq/fork.md#new-merge_consolidation_registrations
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset}

/-- The position of the last validator with a public key.

`get_consolidation_targets` (fork.md :93–95) builds a dictionary from each key to its index.

It goes in registry order, so a later validator with the same key replaces an earlier one. -/
def findLastValidatorByPubkey (state : BeaconState preset .hegota)
    (pubkey : Cryptography.Bls.BLSPubkey) : Option (Fin state.validators.data.size) :=
  (List.finRange state.validators.data.size).reverse.find?
    (state.validators.data[·].pubkey == pubkey)

/-- `target_of[source] = target`:

A source with a pair takes the new target in its place.

A Python dictionary keeps the position of a key it overwrites, and a new source goes last. -/
def setConsolidationTarget (targetOf : List (ValidatorIndex × ValidatorIndex))
    (source target : ValidatorIndex) : List (ValidatorIndex × ValidatorIndex) :=
  if targetOf.any (·.1 == source) then
    targetOf.map fun p => if p.1 == source then (source, target) else p
  else targetOf ++ [(source, target)]

/-- One pass of the loop of `get_consolidation_targets` (fork.md :84–115).

It reads one consolidation entry: a target that qualifies is recorded for the entry's source. -/
def consolidationTargetStep (pre : BeaconState preset .hegota) (keyHolders : List ValidatorIndex)
    (targetOf : List (ValidatorIndex × ValidatorIndex)) (entry : ValidatorPQRegistration) :
    Except AccessorError (List (ValidatorIndex × ValidatorIndex)) := do
  let some position := findLastValidatorByPubkey pre (pqConsolidationTarget entry.pqData)
    | return targetOf
  let target ← liftArith (ofNatChecked position.val)
  -- The target holds a key.
  if !keyHolders.contains target then return targetOf
  let source := entry.validatorIndex
  let targetValidator ← getValidator pre target
  let sourceValidator ← getValidator pre source
  -- The target has compounding credentials and the source's withdrawal address.
  if !hasCompoundingWithdrawalCredential targetValidator then return targetOf
  if credentialAddress targetValidator.withdrawalCredentials !=
      credentialAddress sourceValidator.withdrawalCredentials then return targetOf
  return setConsolidationTarget targetOf source target

/-- PQ `get_consolidation_targets` (fork.md :84–115):

The qualifying target of each consolidation entry, read on `pre`.

They come as pairs of a source and its target, in the order of the dictionary. -/
def getConsolidationTargets (pre : BeaconState preset .hegota) (keyHolders : List ValidatorIndex)
    (entries : List ValidatorPQRegistration) :
    Except AccessorError (List (ValidatorIndex × ValidatorIndex)) :=
  entries.foldlM (consolidationTargetStep pre keyHolders) []

/-- PQ `apply_upgrade_consolidation` (fork.md :123–136): move `source`'s balance into `target`.

Then exit `source` at the upgrade epoch with no effective balance. -/
def applyUpgradeConsolidation (pre : BeaconState preset .hegota) (source target : ValidatorIndex) :
    Except AccessorError (BeaconState preset .hegota) := do
  -- `heze.get_current_epoch(pre)`, which fails for `SLOTS_PER_EPOCH = 0`.
  let epoch ← liftArith (divChecked pre.slot preset.SLOTS_PER_EPOCH)
  let pre ← increaseBalance pre target (← getBalance pre source)
  let pre ← pre.setBalance source 0
  let sourceValidator ← getValidator pre source
  pre.setValidator source
    { sourceValidator with effectiveBalance := 0, exitEpoch := epoch, withdrawableEpoch := epoch }

/-- PQ `settle_consolidation_target` (fork.md :144–155):

A target's effective balance from its balance, up to `MAX_EFFECTIVE_BALANCE_PQ`.

Above `MAX_EFFECTIVE_BALANCE_ELECTRA` that maximum is stored in its credentials. -/
def settleConsolidationTarget (pre : BeaconState preset .hegota) (target : ValidatorIndex) :
    Except AccessorError (BeaconState preset .hegota) := do
  let balance ← getBalance pre target
  let targetValidator ← getValidator pre target
  -- `balance % EFFECTIVE_BALANCE_INCREMENT` fails for a zero increment.
  if preset.EFFECTIVE_BALANCE_INCREMENT = 0 then throw (.arith .divisionByZero)
  -- The effective balance is the balance in whole increments, up to `MAX_EFFECTIVE_BALANCE_PQ`.
  let effectiveBalance := min (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT)
    preset.MAX_EFFECTIVE_BALANCE_PQ
  let targetValidator := { targetValidator with effectiveBalance }
  -- A target consolidated above the default cap keeps its effective balance.
  if effectiveBalance > preset.MAX_EFFECTIVE_BALANCE_ELECTRA then
    -- `set_max_effective_balance` converts the count of increments to `Uint16`.
    --
    -- That fails from `2^16` on (fork.md :73); the increment is not zero here.
    if 2 ^ 16 ≤ preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT then
      throw (.arith .overflow)
    pre.setValidator target
      (setMaxEffectiveBalance preset targetValidator preset.MAX_EFFECTIVE_BALANCE_PQ)
  else pre.setValidator target targetValidator

/-- The target of a source in `targetOf`, if it has one. -/
def lookupConsolidationTarget (targetOf : List (ValidatorIndex × ValidatorIndex))
    (index : ValidatorIndex) : Option ValidatorIndex :=
  (targetOf.find? (·.1 == index)).map (·.2)

/-- PQ `retarget_pending_operations` (fork.md :163–175):

Pending consolidations into a merged source move to its target.

So do pending partial withdrawals of a merged source. -/
def retargetPendingOperations (pre : BeaconState preset .hegota)
    (targetOf : List (ValidatorIndex × ValidatorIndex)) : BeaconState preset .hegota :=
  let consolidations := (pre.pendingConsolidations (by decide)).data.map fun consolidation =>
    match lookupConsolidationTarget targetOf consolidation.targetIndex with
    | some target => { consolidation with targetIndex := target }
    | none => consolidation
  let withdrawals := (pre.pendingPartialWithdrawals (by decide)).data.map fun withdrawal =>
    match lookupConsolidationTarget targetOf withdrawal.validatorIndex with
    | some target => { withdrawal with validatorIndex := target }
    | none => withdrawal
  { pre with
    pendingConsolidations := fun _ => ⟨consolidations, fun h => absurd h (by decide)⟩
    pendingPartialWithdrawals := fun _ => ⟨withdrawals, fun h => absurd h (by decide)⟩ }

/-- PQ `remove_unfinalized_registrations`, at spec [cf754297d].

It removes each validator registration last written after the finalized slot.

The finalized slot is the first slot of the finalized epoch.

Its validator counts as unregistered, even if an earlier version of the registration was finalized.

Consolidation entries are removed by the same rule.

[cf754297d]: https://github.com/ethlabs-org/consensus-specs/blob/cf754297dd9184bcb7eacfc8e3f7f86096aab3b7/specs/_features/pq/fork.md#new-remove_unfinalized_registrations -/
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

/-- The validators whose registration holds a key, `key_holders` (fork.md :194–201). -/
def mergeKeyHolders (pre : BeaconState preset .hegota) : List ValidatorIndex :=
  ((pre.validatorPqRegistrations (by decide)).data.toList.filter
    (!isPqConsolidation ·.pqData)).map (·.validatorIndex)

/-- The consolidation entries, `consolidation_entries` (fork.md :194–201). -/
def mergeConsolidationEntries (pre : BeaconState preset .hegota) : List ValidatorPQRegistration :=
  (pre.validatorPqRegistrations (by decide)).data.toList.filter (isPqConsolidation ·.pqData)

/-- PQ `merge_consolidation_registrations`, at spec 3d396fa7a (fork.md :188–212):

Consolidate each validator that registered a consolidation entry into a qualifying target.

Then remove every consolidation entry.

Where the specification fails, it is an error.

That is on a generic preset or at an index outside the registry. -/
def mergeConsolidationRegistrations (pre : BeaconState preset .hegota) :
    Except AccessorError (BeaconState preset .hegota) := do
  let targetOf ← getConsolidationTargets pre (mergeKeyHolders pre) (mergeConsolidationEntries pre)
  let pre ← targetOf.foldlM (fun pre p => applyUpgradeConsolidation pre p.1 p.2) pre
  -- Each target once, in any order: `for target in targets`, a set.
  let pre ← (targetOf.map (·.2)).eraseDups.foldlM settleConsolidationTarget pre
  -- Every consolidation entry goes; key entries keep their bytes and their order.
  let kept := (pre.validatorPqRegistrations (by decide)).data.filter (!isPqConsolidation ·.pqData)
  return retargetPendingOperations { pre with validatorPqRegistrations := fun _ => ⟨kept⟩ } targetOf

end EthLib.Consensus
