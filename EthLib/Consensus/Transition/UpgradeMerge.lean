module

public import EthLib.Consensus.Credentials
public import EthLib.Consensus.Transition.BuilderRequests
public import EthLib.Consensus.Transition.PqRegistrations
public import EthLib.Consensus.Transition.Requests

/-!
# The consolidation entries at the PQ fork

In Heze a validator can register a BLS public key as its target instead of a PQ key.

The PQ upgrade consolidates each such validator into its target without churn.

It removes every consolidation entry (see the [fork specification], fork.md :145–206).

[fork specification]: https://github.com/ethlabs-org/consensus-specs/blob/fa80959a1/specs/_features/pq/fork.md#new-merge_consolidation_registrations
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset}

/-- Process one registration in the merge's first loop (fork.md :145–206).

A consolidation entry with a qualifying target moves the source's balance to that target.

It exits the source at `epoch` and records the pair in `target_of`. -/
def mergeConsolidationEntry (epoch : Epoch) (keyHolders : List ValidatorIndex)
    (acc : BeaconState preset .hegota × List (ValidatorIndex × ValidatorIndex))
    (registration : ValidatorPQRegistration) :
    Except AccessorError (BeaconState preset .hegota × List (ValidatorIndex × ValidatorIndex)) := do
  let (pre, targetOf) := acc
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
  -- `target_of[source] = target`: a later entry for a source replaces the earlier one.
  return (pre, targetOf.filter (·.1 != source) ++ [(source, target)])

/-- Set a target's effective balance from its balance in the merge's second loop.

It is capped at `MAX_EFFECTIVE_BALANCE_PQ`.

If the result exceeds the Electra cap, store the PQ cap in the credentials. -/
def setTargetEffectiveBalance (pre : BeaconState preset .hegota) (target : ValidatorIndex) :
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
    -- The spec converts the count to `Uint16` and fails from `2^16` (beacon-chain.md :1582).
    --
    -- The increment is nonzero here.
    if 2 ^ 16 ≤ preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT then
      throw (.arith .overflow)
    pre.setValidator target
      (setMaxEffectiveBalance preset targetValidator preset.MAX_EFFECTIVE_BALANCE_PQ)
  else pre.setValidator target targetValidator

/-- PQ `merge_consolidation_registrations` at spec fa80959a1 (fork.md :145–206).

Consolidate each source with a qualifying target, then remove every consolidation entry.

An invalid preset or an index outside the registry yields an error where the spec fails. -/
def mergeConsolidationRegistrations (pre : BeaconState preset .hegota) :
    Except AccessorError (BeaconState preset .hegota) := do
  -- `heze.get_current_epoch(pre)`, which fails for `SLOTS_PER_EPOCH = 0`.
  let epoch ← liftArith (divChecked pre.slot preset.SLOTS_PER_EPOCH)
  let registrations := (pre.validatorPqRegistrations (by decide)).data.toList
  -- The validators whose registration holds a key.
  let keyHolders := (registrations.filter (!isPqConsolidation ·.pqData)).map (·.validatorIndex)
  let (pre, targetOf) ← registrations.foldlM (mergeConsolidationEntry epoch keyHolders) (pre, [])
  -- Each target once, in any order: `for target in set(target_of.values())`.
  let pre ← (targetOf.map (·.2)).eraseDups.foldlM setTargetEffectiveBalance pre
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
