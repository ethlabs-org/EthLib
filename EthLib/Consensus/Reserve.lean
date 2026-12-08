module

public import EthLib.Consensus.Accessors

/-!
# PQ reserve validators

The [PQ beacon chain] puts in the reserve every active validator outside the attesting set.

[PQ beacon chain]: https://github.com/ethlabs-org/consensus-specs/blob/488ade24c61060dcd7c4a395c6e7e74abdfedd82/specs/_features/pq/beacon-chain.md#new-is_reserve_validator
-/

@[expose] public section

namespace EthLib.Consensus

/-- Before exit, a validator holds a seat if it was not replaced and its activation is set. -/
def hasSeatValidator (validator : Validator) (epoch : Epoch) : Bool :=
  if validator.exitEpoch ≤ epoch then false
  else if validator.activationEpoch < validator.activationEligibilityEpoch then false
  else validator.activationEpoch != FAR_FUTURE_EPOCH

/-- PQ `get_reserve_validator_indices`, at spec [488ade24c]: the active validators outside the
attesting set at the epoch, in registry order.

A reserve position of `2^64` or more is an overflow.

[488ade24c]: https://github.com/ethlabs-org/consensus-specs/blob/488ade24c61060dcd7c4a395c6e7e74abdfedd82/specs/_features/pq/beacon-chain.md#new-get_reserve_validator_indices
-/
def getReserveValidatorIndices (state : BeaconState preset fork) (epoch : Epoch) :
    Except AccessorError (List ValidatorIndex) := do
  -- The attesting set at the epoch, marked by position.
  let attesting := markIndices state.validators.data.size (getActiveValidatorIndices state epoch)
  liftArith ((state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
    if isActiveValidator validator epoch && !attesting.getD index false then some index
    else none).mapM Base.Uint64.ofNatChecked)

/-- PQ `get_total_reserve_balance`: the reserve's total effective balance in the current epoch,
with no minimum increment. -/
def getTotalReserveBalance (state : BeaconState preset fork) : Except AccessorError Gwei := do
  let indices ← getReserveValidatorIndices state (getCurrentEpoch state)
  indices.foldlM (fun sum index => do
    let some validator := state.validators.data[index.toNat]? | throw (.indexOutOfRange index)
    liftArith (Base.Uint64.addChecked sum validator.effectiveBalance)) 0

/-- The total that the base reward curve reads: from PQ the attesting set and the reserve together.

Both totals are those of the current epoch.

The configuration is no longer read: from spec 488ade24c the reserve does not depend on
`PQ_FORK_EPOCH`. -/
def getBaseRewardTotal (_config : Config) (state : BeaconState preset fork) :
    Except AccessorError Gwei := do
  let active ← getTotalActiveBalance state
  if .pq ≤ fork then
    let reserve ← getTotalReserveBalance state
    liftArith (Base.Uint64.addChecked active reserve)
  else return active

/-- The name of `hasSeatValidator` before the PQ deposit changes. -/
abbrev holdsPlace := hasSeatValidator

/-- PQ `is_refill_candidate`: the upgrade marked the validator and its eligibility is finalized. -/
def isRefillCandidate (pqForkEpoch : Epoch) (state : BeaconState preset fork)
    (validator : Validator) : Bool :=
  if validator.exitEpoch != FAR_FUTURE_EPOCH then false
  else isEligibleForActivation state validator && validator.activationEligibilityEpoch == pqForkEpoch

end EthLib.Consensus
