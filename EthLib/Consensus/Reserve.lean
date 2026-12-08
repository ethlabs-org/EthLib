module

public import EthLib.Consensus.Accessors

/-!
# PQ reserve validators

The [PQ beacon chain] distinguishes reserve membership from holding a place in the active set.
A validator scheduled to fill a place is in the reserve until activation but already holds its place.

[PQ beacon chain]: https://github.com/ethlabs-org/consensus-specs/blob/d55eeb051a82df83171bd34c51260711545e30a4/specs/_features/pq/beacon-chain.md#new-is_reserve_validator
-/

@[expose] public section

namespace EthLib.Consensus

/-- PQ `is_reserve_validator`: activation ends reserve membership. -/
def isReserveValidator (validator : Validator) (epoch : Epoch) : Bool :=
  if validator.activationEpoch ≤ epoch then false
  -- The epochs are both unassigned until a full reserve exit sets them to the same epoch.
  else epoch < validator.exitEpoch && validator.exitEpoch == validator.withdrawableEpoch

/-- The indices of the validators in the reserve at the given epoch, in registry order. -/
def getReserveValidatorIndices (state : BeaconState preset fork) (epoch : Epoch) :
    Except AccessorError (List ValidatorIndex) :=
  liftArith ((state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
    if isReserveValidator validator epoch then some index else none).mapM Base.Uint64.ofNatChecked)

/-- The reserve's total effective balance in the current epoch, with no minimum increment. -/
def getTotalReserveBalance (state : BeaconState preset fork) : Except AccessorError Gwei := do
  let indices ← getReserveValidatorIndices state (getCurrentEpoch state)
  indices.foldlM (fun sum index => do
    let some validator := state.validators.data[index.toNat]? | throw (.indexOutOfRange index)
    liftArith (Base.Uint64.addChecked sum validator.effectiveBalance)) 0

/-- PQ `is_scheduled_validator`: activation is assigned, but has not arrived. -/
def isScheduledValidator (validator : Validator) (epoch : Epoch) : Bool :=
  epoch < validator.activationEpoch && validator.activationEpoch < FAR_FUTURE_EPOCH

/-- Before exit, a validator holds a seat if it was not replaced and its activation is set. -/
def hasSeatValidator (validator : Validator) (epoch : Epoch) : Bool :=
  if validator.exitEpoch ≤ epoch then false
  else if validator.activationEpoch < validator.activationEligibilityEpoch then false
  else validator.activationEpoch != FAR_FUTURE_EPOCH

/-- The name of `hasSeatValidator` before the PQ deposit changes. -/
abbrev holdsPlace := hasSeatValidator

/-- PQ `is_refill_candidate`: the upgrade marked the validator and its eligibility is finalized. -/
def isRefillCandidate (pqForkEpoch : Epoch) (state : BeaconState preset fork)
    (validator : Validator) : Bool :=
  if validator.exitEpoch != FAR_FUTURE_EPOCH then false
  else isEligibleForActivation state validator && validator.activationEligibilityEpoch == pqForkEpoch

end EthLib.Consensus
