module

public import EthLib.Consensus.Credentials
public import EthLib.Consensus.Transition.BuilderRequests
public import EthLib.Consensus.Transition.PqRegistrations
public import EthLib.Consensus.Transition.Requests

/-!
# The consolidation entries at the PQ fork

Heze lets a validator register, in place of a key, PQ data that names a target by its BLS public
key. The upgrade to PQ consolidates each such validator into its target, with no churn, and
removes every consolidation entry, as the [fork specification] (fork.md :145–206) states.

[fork specification]: https://github.com/ethlabs-org/consensus-specs/blob/fa80959a1/specs/_features/pq/fork.md#new-merge_consolidation_registrations
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset}

/-- PQ `merge_consolidation_registrations`, at spec fa80959a1 (fork.md :145–206): consolidate
each validator that registered a consolidation entry into its target, and remove every
consolidation entry.

A target qualifies if it holds a key registration, has compounding credentials and the source's
withdrawal address. The target takes the source's balance. The source exits at the upgrade epoch
with no balance and no effective balance. Each target's effective balance is then set from its
balance, up to `MAX_EFFECTIVE_BALANCE_PQ`. A target above `MAX_EFFECTIVE_BALANCE_ELECTRA` stores
`MAX_EFFECTIVE_BALANCE_PQ` as its maximum. Pending consolidations into a source and partial
withdrawals of a source move to its target.

An index outside the registry, where the specification fails, is an error. -/
def mergeConsolidationRegistrations (pre : BeaconState preset .hegota) :
    Except AccessorError (BeaconState preset .hegota) := do
  let epoch := getCurrentEpoch pre
  let registrations := (pre.validatorPqRegistrations (by decide)).data.toList
  -- The validators whose registration holds a key.
  let keyHolders := (registrations.filter (!isPqConsolidation ·.pqData)).map (·.validatorIndex)
  -- `target_of` as (source, target) pairs; a later entry for a source replaces the earlier one.
  let (pre, targetOf) ← registrations.foldlM
      (init := (pre, ([] : List (ValidatorIndex × ValidatorIndex))))
      fun (pre, targetOf) registration => do
    if !isPqConsolidation registration.pqData then return (pre, targetOf)
    -- The first validator with the named key; the merge changes no public key.
    let some position := findValidatorByPubkey pre (pqConsolidationTarget registration.pqData)
      | return (pre, targetOf)
    let target ← liftArith (ofNatChecked position.val)
    let source := registration.validatorIndex
    let targetValidator ← getValidator pre target
    let sourceValidator ← getValidator pre source
    -- The target holds a key, has compounding credentials and the source's address.
    if !keyHolders.contains target then return (pre, targetOf)
    if !hasCompoundingWithdrawalCredential targetValidator then return (pre, targetOf)
    if credentialAddress targetValidator.withdrawalCredentials !=
        credentialAddress sourceValidator.withdrawalCredentials then return (pre, targetOf)
    -- The target takes the source's balance, and the source exits with nothing.
    let pre ← increaseBalance pre target (← getBalance pre source)
    let pre ← pre.setBalance source 0
    let pre ← pre.setValidator source
      { sourceValidator with effectiveBalance := 0, exitEpoch := epoch, withdrawableEpoch := epoch }
    return (pre, targetOf.filter (·.1 != source) ++ [(source, target)])
  -- Each target once, in any order: `for target in set(target_of.values())`.
  let pre ← (targetOf.map (·.2)).eraseDups.foldlM (init := pre) fun pre target => do
    let balance ← getBalance pre target
    let targetValidator ← getValidator pre target
    -- The effective balance is the balance in whole increments, up to `MAX_EFFECTIVE_BALANCE_PQ`.
    let effectiveBalance := min (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT)
      preset.MAX_EFFECTIVE_BALANCE_PQ
    let targetValidator := { targetValidator with effectiveBalance }
    -- A target consolidated above the default cap keeps its effective balance.
    let targetValidator := if effectiveBalance > preset.MAX_EFFECTIVE_BALANCE_ELECTRA then
        setMaxEffectiveBalance preset targetValidator preset.MAX_EFFECTIVE_BALANCE_PQ
      else targetValidator
    pre.setValidator target targetValidator
  let lookup (index : ValidatorIndex) : Option ValidatorIndex :=
    (targetOf.find? (·.1 == index)).map (·.2)
  -- Every consolidation entry goes; key entries keep their bytes.
  let kept := (pre.validatorPqRegistrations (by decide)).data.filter (!isPqConsolidation ·.pqData)
  -- Consolidations into a source and partial withdrawals of a source move to its target.
  let consolidations := (pre.pendingConsolidations (by decide)).data.map fun consolidation =>
    match lookup consolidation.targetIndex with
    | some target => { consolidation with targetIndex := target }
    | none => consolidation
  let withdrawals := (pre.pendingPartialWithdrawals (by decide)).data.map fun withdrawal =>
    match lookup withdrawal.validatorIndex with
    | some target => { withdrawal with validatorIndex := target }
    | none => withdrawal
  return { pre with
    validatorPqRegistrations := fun _ => ⟨kept⟩
    pendingConsolidations := fun _ => ⟨consolidations, fun h => absurd h (by decide)⟩
    pendingPartialWithdrawals := fun _ => ⟨withdrawals, fun h => absurd h (by decide)⟩ }

end EthLib.Consensus
