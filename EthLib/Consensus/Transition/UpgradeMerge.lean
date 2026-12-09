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

/-- One pass of the first loop of `merge_consolidation_registrations` (fork.md :145–206), over
one registration: a consolidation entry with a qualifying target moves the source's balance to
the target, exits the source at `epoch` and records the pair in `target_of`. -/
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

/-- One pass of the second loop of `merge_consolidation_registrations`, over one target: its
effective balance from its balance, up to `MAX_EFFECTIVE_BALANCE_PQ`, and above
`MAX_EFFECTIVE_BALANCE_ELECTRA` that maximum stored in its credentials. -/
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
    -- `set_max_effective_balance` converts the count of increments to `Uint16`, which fails
    -- from `2^16` on (beacon-chain.md :1582); the increment is not zero here.
    if 2 ^ 16 ≤ preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT then
      throw (.arith .overflow)
    pre.setValidator target
      (setMaxEffectiveBalance preset targetValidator preset.MAX_EFFECTIVE_BALANCE_PQ)
  else pre.setValidator target targetValidator

/-- PQ `merge_consolidation_registrations`, at spec fa80959a1 (fork.md :145–206): consolidate
each validator that registered a consolidation entry into a qualifying target, and remove every
consolidation entry. Where the specification fails, on a generic preset or at an index outside the
registry, it is an error. -/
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
