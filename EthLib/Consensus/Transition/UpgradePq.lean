module

public import EthLib.Consensus.Transition.Upgrade
import Std.Data.TreeSet

/-!
# The validator registry at the PQ fork

The [fork specification] keeps BLS identifiers and reads signing keys from Heze's registrations.

[fork specification]: https://github.com/ethlabs-org/consensus-specs/blob/2de2179fd22d56d18ed8d7c6bc4cd2abdef66c14/specs/_features/pq/fork.md#new-compute_validators
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- The validator indices with a key registered before the PQ upgrade. -/
def pqRegisteredIndices (pre : BeaconState preset .hegota) : Std.TreeSet Nat :=
  (pre.validatorPqRegistrations (by decide)).data.foldl
    (fun (keys : Std.TreeSet Nat) r => keys.insert r.validatorIndex.toNat) {}

/-- The registered validators that keep an active place at the upgrade. -/
def pqSignerIndices (maxActive : UInt64) (pre : BeaconState preset .hegota)
    (registered : Std.TreeSet Nat) : Std.TreeSet Nat :=
  -- Only registered validators active at the fork compete for places.
  let candidates := pre.validators.data.toList.zipIdx.filter fun (v, i) =>
    registered.contains i && isActiveValidator v (getCurrentEpoch pre)
  let ranked := candidates.mergeSort fun (a, i) (b, j) =>
    if a.effectiveBalance == b.effectiveBalance then i ≤ j
    else a.effectiveBalance > b.effectiveBalance
  (ranked.take maxActive.toNat).foldl
    (fun (indices : Std.TreeSet Nat) entry => indices.insert entry.2) {}

/-- The epoch assignments for one validator at the PQ upgrade. -/
def upgradePqValidator (epoch withdrawabilityDelay : Epoch) (signer registered : Bool)
    (v : Validator) : Except TransitionError Validator := do
  if signer then return v
  if registered then
    return { v with activationEligibilityEpoch := epoch, activationEpoch := FAR_FUTURE_EPOCH }
  if isActiveValidator v epoch && v.exitEpoch == FAR_FUTURE_EPOCH &&
      hasExecutionWithdrawalCredential v then
    return { v with activationEpoch := FAR_FUTURE_EPOCH }
  let withdrawable ← if v.slashed then pure v.withdrawableEpoch else do
    let late ← liftAccessor (liftArith (addChecked epoch withdrawabilityDelay))
    pure (min late v.withdrawableEpoch)
  return { v with exitEpoch := min v.exitEpoch epoch, withdrawableEpoch := withdrawable }

/-- Select the PQ signers and assign the epochs of validators that do not sign. -/
def computeValidators (maxActive : UInt64) (withdrawabilityDelay : Epoch)
    (pre : BeaconState preset .hegota) : Except TransitionError (Array Validator) := do
  let registered := pqRegisteredIndices pre
  let signers := pqSignerIndices maxActive pre registered
  pre.validators.data.zipIdx.mapM fun (v, i) =>
    upgradePqValidator (getCurrentEpoch pre) withdrawabilityDelay
      (signers.contains i) (registered.contains i) v

end EthLib.Consensus
