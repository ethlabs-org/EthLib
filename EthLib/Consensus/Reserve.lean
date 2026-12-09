module

public import EthLib.Consensus.Accessors
public import EthLib.Consensus.Credentials

/-!
# PQ reserve validators

The [PQ beacon chain] puts in the reserve every active validator outside the attesting set.

[PQ beacon chain]: https://github.com/ethlabs-org/consensus-specs/blob/488ade24c61060dcd7c4a395c6e7e74abdfedd82/specs/_features/pq/beacon-chain.md#new-is_reserve_validator
-/

@[expose] public section

namespace EthLib.Consensus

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

/-! ## PQ seat candidates

The seats of the attesting set go each epoch to the seat candidates with the largest effective
balances, as PQ spec [488ade24c] specifies.

[488ade24c]: https://github.com/ethlabs-org/consensus-specs/blob/488ade24c61060dcd7c4a395c6e7e74abdfedd82/specs/_features/pq/beacon-chain.md#new-get_top_seat_candidates
-/

/-- PQ `is_refill_candidate`, at spec 488ade24c: a registered validator of the reserve, not
exiting, with no attester record and a finalized eligibility epoch.

An index outside the registry is not a candidate. -/
def isRefillCandidate (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (index : ValidatorIndex) : Bool :=
  match state.validators.data[index.toNat]? with
  | none => false
  | some validator =>
    validator.exitEpoch == FAR_FUTURE_EPOCH && isRegisteredValidator state pq index &&
      !(getAttesterIndices state pq).contains index &&
      -- Its index exists at the finalized checkpoint.
      validator.activationEligibilityEpoch ≤ state.finalizedCheckpoint.epoch &&
      isActiveValidator validator (getCurrentEpoch state)

/-- PQ `is_seat_candidate`, at spec 488ade24c: whether a validator can compete for a seat.

It is not exiting and holds `MIN_ACTIVATION_BALANCE`.

It holds a seat, is a refill candidate, or is a registered entrant eligible for activation. -/
def isSeatCandidate (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (index : ValidatorIndex) : Bool :=
  match state.validators.data[index.toNat]? with
  | none => false
  | some validator =>
    validator.exitEpoch == FAR_FUTURE_EPOCH &&
      preset.MIN_ACTIVATION_BALANCE ≤ validator.effectiveBalance &&
      (hasSeat state pq index || isRefillCandidate state pq index ||
        (isRegisteredValidator state pq index && isEligibleForActivation state validator))

/-- PQ `get_seat_holders`: the validators of the records that hold a seat, in record order. -/
def getSeatHolders (state : BeaconState preset fork) (pq : .pq ≤ fork) : List ValidatorIndex :=
  (getAttesterIndices state pq).filter (hasSeat state pq)

/-- PQ `get_top_seat_candidates`: the candidates that win the seats not held by exiting holders,
best first.

They rank by effective balance, largest first, then holders before newcomers, then by index. -/
def getTopSeatCandidates (config : Config) (state : BeaconState preset fork) (pq : .pq ≤ fork) :
    List ValidatorIndex :=
  let holders := getSeatHolders state pq
  let effective (index : ValidatorIndex) : Gwei :=
    (state.validators.data[index.toNat]?.map (·.effectiveBalance)).getD 0
  -- An exiting holder keeps its seat until its exit epoch.
  let exiting := holders.countP fun index =>
    (state.validators.data[index.toNat]?.map (·.exitEpoch != FAR_FUTURE_EPOCH)).getD false
  let seats := config.MAX_ACTIVE_VALIDATORS.toNat - min exiting config.MAX_ACTIVE_VALIDATORS.toNat
  let candidates := ((List.range state.validators.data.size).map (·.toUInt64)).filter
    (isSeatCandidate state pq)
  -- The spec sorts by `MAX_EFFECTIVE_BALANCE_PQ - b`, which orders by `b` from the largest.
  let ranked := candidates.mergeSort fun i j =>
    if effective i != effective j then effective j < effective i
    else if holders.contains i != holders.contains j then holders.contains i
    else i ≤ j
  ranked.take seats

/-- PQ `get_replaceable_validator_indices`: the attesting validators of the current epoch that hold
their seat and are not exiting. -/
def getReplaceableValidatorIndices (state : BeaconState preset fork) (pq : .pq ≤ fork) :
    List ValidatorIndex :=
  (getActiveValidatorIndices state (getCurrentEpoch state)).filter fun index =>
    hasSeat state pq index &&
      (state.validators.data[index.toNat]?.map (·.exitEpoch == FAR_FUTURE_EPOCH)).getD false

/-- The body of PQ `get_effective_balance_cap`, at spec [03c95d358], for a validator already read.

The caller passes the validator at `index`.
The active test and the maximum read that validator.
The seat test `hasSeat` still reads the registry at `index` for the validator's exit epoch.

[03c95d358]: https://github.com/ethlabs-org/consensus-specs/blob/03c95d358cae1252f9adb5f071f339b095db0400/specs/_features/pq/beacon-chain.md#new-get_effective_balance_cap
-/
def effectiveBalanceCapOf (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (index : ValidatorIndex) (validator : Validator) : Gwei :=
  if isActiveValidator validator (getCurrentEpoch state) && !hasSeat state pq index then
    validator.effectiveBalance
  else withdrawalMaxEffectiveBalance preset fork validator

/-- PQ `get_effective_balance_cap`, at spec [03c95d358]: the largest effective balance of a
validator, above which the sweep withdraws its balance.

It is the validator's effective balance while it is active without a seat, so that effective
balance can fall but not rise; otherwise it is the maximum effective balance.

An index outside the registry is an error.

[03c95d358]: https://github.com/ethlabs-org/consensus-specs/blob/03c95d358cae1252f9adb5f071f339b095db0400/specs/_features/pq/beacon-chain.md#new-get_effective_balance_cap
-/
def getEffectiveBalanceCap (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (index : ValidatorIndex) : Except AccessorError Gwei := do
  let some validator := state.validators.data[index.toNat]? | throw (.indexOutOfRange index)
  return effectiveBalanceCapOf state pq index validator

end EthLib.Consensus
