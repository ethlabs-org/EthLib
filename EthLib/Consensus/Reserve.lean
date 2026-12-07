module

public import EthLib.Consensus.Accessors

/-!
# PQ reserve validators

The [PQ beacon chain] distinguishes reserve membership from holding a place in the active set.
A validator scheduled to fill a place is in the reserve until activation but already holds its place.

[PQ beacon chain]: https://github.com/ethlabs-org/consensus-specs/blob/0a35e0554a0b18d2493e06ba67e2b83f7816ce6e/specs/_features/pq/beacon-chain.md#new-is_reserve_validator
-/

@[expose] public section

namespace EthLib.Consensus

/-- PQ `is_reserve_validator`: activation ends reserve membership. -/
def isReserveValidator (validator : Validator) (epoch : Epoch) : Bool :=
  if validator.activationEpoch ≤ epoch then false
  else if validator.exitEpoch == FAR_FUTURE_EPOCH &&
      validator.withdrawableEpoch == FAR_FUTURE_EPOCH then true
  -- A full exit leaves the validator in the reserve until the assigned epoch.
  else epoch < validator.exitEpoch && validator.exitEpoch == validator.withdrawableEpoch

/-- PQ `is_scheduled_validator`: activation is assigned, but has not arrived. -/
def isScheduledValidator (validator : Validator) (epoch : Epoch) : Bool :=
  epoch < validator.activationEpoch && validator.activationEpoch < FAR_FUTURE_EPOCH

/-- PQ `holds_place`: scheduled validators already count towards the active limit. -/
def holdsPlace (validator : Validator) (epoch : Epoch) : Bool :=
  if validator.exitEpoch ≤ epoch then false
  else isActiveValidator validator epoch || isScheduledValidator validator epoch

/-- PQ `is_refill_candidate`: the upgrade marked the validator and its eligibility is finalized. -/
def isRefillCandidate (pqForkEpoch : Epoch) (state : BeaconState preset fork)
    (validator : Validator) : Bool :=
  if validator.exitEpoch != FAR_FUTURE_EPOCH then false
  else isEligibleForActivation state validator && validator.activationEligibilityEpoch == pqForkEpoch

end EthLib.Consensus
