module

public import EthLib.Consensus.Transition.Upgrade
import Std.Data.TreeSet

/-!
# The validator registry at the PQ fork

The [fork specification] keeps BLS identifiers and reads signing keys from Heze's registrations.

[fork specification]: https://github.com/ethlabs-org/consensus-specs/blob/b533f09bca0f37ddb4964ae17c583bbc68fb9c42/specs/_features/pq/fork.md#new-compute_validators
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
    let hasKey := registered.contains i
    let updated ← if hasKey then pure v else do
      -- Slashed validators keep their withdrawal delay.
      let withdrawable ← if v.slashed then pure v.withdrawableEpoch else do
        let late ← liftAccessor (liftArith (addChecked epoch withdrawabilityDelay))
        pure (min late v.withdrawableEpoch)
      pure { v with exitEpoch := min v.exitEpoch epoch, withdrawableEpoch := withdrawable }
    -- Test the old exit epoch: an unregistered active validator can still enter the inactive set.
    if v.exitEpoch == FAR_FUTURE_EPOCH && hasExecutionWithdrawalCredential v &&
        (hasKey || isActiveValidator v epoch) && !signers.contains i then
      return { updated with
        activationEligibilityEpoch := if hasKey then epoch else v.activationEligibilityEpoch
        activationEpoch := FAR_FUTURE_EPOCH
        exitEpoch := FAR_FUTURE_EPOCH
        withdrawableEpoch := FAR_FUTURE_EPOCH }
    return updated

end EthLib.Consensus
