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

/-- PQ `compute_validators`: select the signers and set the epochs of validators that do not sign. -/
def computeValidators (maxActive : UInt64) (withdrawabilityDelay : Epoch)
    (pre : BeaconState preset .hegota) : Except TransitionError (Array Validator) := do
  let epoch := getCurrentEpoch pre
  let registered := (pre.validatorPqRegistrations (by decide)).data.foldl
    (fun (keys : Std.TreeSet Nat) r => keys.insert r.validatorIndex.toNat) {}
  -- Only registered validators active at the fork compete for places.
  let candidates := pre.validators.data.toList.zipIdx.filter fun (v, i) =>
    registered.contains i && isActiveValidator v epoch
  let ranked := candidates.mergeSort fun (a, i) (b, j) =>
    if a.effectiveBalance == b.effectiveBalance then i ≤ j else a.effectiveBalance > b.effectiveBalance
  let signers := (ranked.take maxActive.toNat).foldl
    (fun (indices : Std.TreeSet Nat) entry => indices.insert entry.2) {}
  pre.validators.data.mapIdxM fun i v => do
    if signers.contains i then return v
    -- Heze removes the registration on exit or consolidation; slashing initiates an exit.
    if registered.contains i then
      return { v with activationEligibilityEpoch := epoch, activationEpoch := FAR_FUTURE_EPOCH }
    -- Without a registered key the inactive validator keeps its old eligibility epoch.
    if isActiveValidator v epoch && v.exitEpoch == FAR_FUTURE_EPOCH && hasExecutionWithdrawalCredential v then
      return { v with activationEpoch := FAR_FUTURE_EPOCH }
    -- Only an exiting, unslashed validator needs the withdrawal-delay calculation.
    let withdrawable ← if v.slashed then pure v.withdrawableEpoch else do
      let late ← liftAccessor (liftArith (addChecked epoch withdrawabilityDelay))
      pure (min late v.withdrawableEpoch)
    return { v with exitEpoch := min v.exitEpoch epoch, withdrawableEpoch := withdrawable }

end EthLib.Consensus
