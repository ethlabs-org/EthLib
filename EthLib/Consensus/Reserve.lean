module

public import EthLib.Consensus.Accessors

/-!
# PQ reserve validators

The [PQ beacon chain] distinguishes reserve membership from holding a place in the active set.
A validator scheduled to fill a place is in the reserve until activation but already holds its place.

[PQ beacon chain]: https://github.com/ethlabs-org/consensus-specs/blob/e50ac96959bb7833b6728eaf10df9f14a3592026/specs/_features/pq/beacon-chain.md#new-is_reserve_validator
-/

@[expose] public section

namespace EthLib.Consensus

/-- Before exit, a validator holds a seat if it was not replaced and its activation is set. -/
def hasSeatValidator (validator : Validator) (epoch : Epoch) : Bool :=
  if validator.exitEpoch ≤ epoch then false
  else if validator.activationEpoch < validator.activationEligibilityEpoch then false
  else validator.activationEpoch != FAR_FUTURE_EPOCH

/-- PQ `is_reserve_validator`, with `PQ_FORK_EPOCH` of the configuration.

A replaced validator is in the reserve from its handover epoch until its exit epoch.

Otherwise activation ends reserve membership, and a deposit entrant scheduled after the upgrade is
not in it.

The rest are in it while not exiting, or after a full exit request until their exit epoch. -/
def isReserveValidator (pqForkEpoch : Epoch) (validator : Validator) (epoch : Epoch) : Bool :=
  -- Replacement records the handover epoch in the eligibility epoch.
  if validator.activationEpoch < validator.activationEligibilityEpoch then
    validator.activationEligibilityEpoch ≤ epoch && epoch < validator.exitEpoch
  else if validator.activationEpoch ≤ epoch then false
  else if hasSeatValidator validator epoch &&
      pqForkEpoch < validator.activationEligibilityEpoch then false
  -- The epochs are both unassigned until a full reserve exit sets them to the same epoch.
  else epoch < validator.exitEpoch && validator.exitEpoch == validator.withdrawableEpoch

/-- The indices of the validators in the reserve at the given epoch, in registry order. -/
def getReserveValidatorIndices (pqForkEpoch : Epoch) (state : BeaconState preset fork)
    (epoch : Epoch) : Except AccessorError (List ValidatorIndex) :=
  liftArith ((state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
    if isReserveValidator pqForkEpoch validator epoch then some index else none).mapM
      Base.Uint64.ofNatChecked)

/-- The reserve's total effective balance in the current epoch, with no minimum increment. -/
def getTotalReserveBalance (pqForkEpoch : Epoch) (state : BeaconState preset fork) :
    Except AccessorError Gwei := do
  let indices ← getReserveValidatorIndices pqForkEpoch state (getCurrentEpoch state)
  indices.foldlM (fun sum index => do
    let some validator := state.validators.data[index.toNat]? | throw (.indexOutOfRange index)
    liftArith (Base.Uint64.addChecked sum validator.effectiveBalance)) 0

/-- The total that the base reward curve reads: from PQ the active set and the reserve together.

Both totals are those of the current epoch. -/
def getBaseRewardTotal (config : Config) (state : BeaconState preset fork) :
    Except AccessorError Gwei := do
  let active ← getTotalActiveBalance state
  if .pq ≤ fork then
    let reserve ← getTotalReserveBalance config.PQ_FORK_EPOCH state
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
