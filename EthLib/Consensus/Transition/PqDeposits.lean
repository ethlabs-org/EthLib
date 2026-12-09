module

public import EthLib.Consensus.Credentials
public import EthLib.Consensus.Reserve
public import EthLib.Consensus.Mutators

/-! # PQ seats of the attesting set

A validator takes a seat by an attester record, booked on consolidation churn, as PQ spec
[488ade24c] specifies.

[488ade24c]: https://github.com/ethlabs-org/consensus-specs/blob/488ade24c61060dcd7c4a395c6e7e74abdfedd82/specs/_features/pq/beacon-chain.md#new-move_to_attesting_set
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- PQ `get_seat_effective_balance`, at spec 488ade24c: the effective balance that a validator has
once it takes a seat, which the churn books.

It is the larger of its effective balance and the one its balance gives. -/
def getSeatEffectiveBalance (state : BeaconState preset fork) (index : ValidatorIndex) :
    Except AccessorError Gwei := do
  let validator ← getValidator state index
  let balance ← getBalance state index
  let rounded := balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT
  return max validator.effectiveBalance
    (min rounded (withdrawalMaxEffectiveBalance preset fork validator))

/-- PQ `move_to_attesting_set`, at spec 488ade24c: the state in which a validator joins the
attesting set at the consolidation epoch for an effective balance, and that epoch.

A validator not yet activated is activated as it joins.

The caller ensures that the validator has no record. -/
def moveToAttestingSet (config : Config) (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (index : ValidatorIndex) (effectiveBalance : Gwei) :
    Except AccessorError (BeaconState preset fork × Epoch) := do
  let (state, epoch) ← computeConsolidationEpochAndUpdateChurn config state
    (Nat.le_trans (by decide) pq) effectiveBalance
  -- A record that joins at that epoch and holds a seat.
  let record : AttesterRecord := ⟨index, epoch, FAR_FUTURE_EPOCH⟩
  let state :=
    { state with attesterRecords := fun _ => ⟨(state.attesterRecords pq).data.push record⟩ }
  let validator ← getValidator state index
  if validator.activationEpoch == FAR_FUTURE_EPOCH then
    return (← state.setValidator index { validator with activationEpoch := epoch }, epoch)
  return (state, epoch)

/-- PQ `replace_attesting_validator`, at spec 488ade24c: the state in which a validator joins the
attesting set in place of another, which leaves it when the entering validator joins.

The replaced validator keeps its record until then, with no churn of its own. -/
def replaceAttestingValidator (config : Config) (state : BeaconState preset fork)
    (pq : .pq ≤ fork) (replaced index : ValidatorIndex) (effectiveBalance : Gwei) :
    Except AccessorError (BeaconState preset fork) := do
  let (state, _) ← moveToAttestingSet config state pq index effectiveBalance
  -- The first record of the entering validator gives the handover epoch.
  let some entering := getAttesterRecord? state pq index | throw (.indexOutOfRange index)
  -- The first record of the replaced validator leaves at that epoch.
  let records := (state.attesterRecords pq).data
  let some position := records.findIdx? (·.validatorIndex == replaced)
    | throw (.indexOutOfRange replaced)
  let records := records.modify position fun record =>
    { record with attesterExitEpoch := entering.attesterActivationEpoch }
  return { state with attesterRecords := fun _ => ⟨records⟩ }

/-- PQ `replace_smallest_attesting_validator`, at spec 488ade24c: the state in which a validator
replaces the smallest replaceable attesting validator, if its effective balance is larger, and
whether it did.

Of the smallest, the one with the highest index is replaced, and none while consolidations stop. -/
def replaceSmallestAttestingValidator (config : Config) (state : BeaconState preset fork)
    (pq : .pq ≤ fork) (index : ValidatorIndex) (effectiveBalance : Gwei) :
    Except AccessorError (BeaconState preset fork × Bool) := do
  if (← getConsolidationChurnLimit config state) ≤ preset.MIN_ACTIVATION_BALANCE then
    return (state, false)
  let replaceable ← (getReplaceableValidatorIndices state pq).mapM fun holder => do
    return (holder, (← getValidator state holder).effectiveBalance)
  -- The smallest effective balance, and on a tie the highest index.
  let some (smallest, smallestBalance) := replaceable.foldl (init := none) fun best entry =>
      match best with
      | none => some entry
      | some old =>
        if entry.2 < old.2 || (entry.2 == old.2 && old.1 < entry.1) then some entry else best
    | return (state, false)
  if effectiveBalance ≤ smallestBalance then return (state, false)
  return (← replaceAttestingValidator config state pq smallest index effectiveBalance, true)

/-- PQ `apply_pending_deposit` for a known key, at spec 488ade24c: the top-up is credited, and a
refill candidate replaces the smallest attesting validator if its seat balance is larger. -/
def applyTopUp (config : Config) (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (index : ValidatorIndex) (amount : Gwei) : Except AccessorError (BeaconState preset fork) := do
  let state ← increaseBalance state index amount
  unless isRefillCandidate state pq index do return state
  let seatBalance ← getSeatEffectiveBalance state index
  return (← replaceSmallestAttestingValidator config state pq index seatBalance).1

/-- PQ `increase_frozen_effective_balance`, at spec [dd4341ea7]: the state in which the effective
balance of a reserve validator without a seat rises by an amount, in whole increments, up to its
maximum, since it cannot rise otherwise.

Any other validator keeps its effective balance.
A validator that hands its seat over and still attests is outside the reserve and keeps it.
An overflow of the sum is an error, as in the spec.

[dd4341ea7]: https://github.com/ethlabs-org/consensus-specs/blob/dd4341ea717ab5ec208bd69ca220f9208b1080a1/specs/_features/pq/beacon-chain.md#new-increase_frozen_effective_balance
-/
def increaseFrozenEffectiveBalance (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (index : ValidatorIndex) (amount : Gwei) : Except AccessorError (BeaconState preset fork) := do
  let validator ← getValidator state index
  if !isReserveValidator state pq index (getCurrentEpoch state) then return state
  if hasSeat state pq index then return state
  -- `b + a - a mod EFFECTIVE_BALANCE_INCREMENT`, with the sum checked first, as the spec computes it.
  let sum ← liftArith (addChecked validator.effectiveBalance amount)
  let raised := sum - amount % preset.EFFECTIVE_BALANCE_INCREMENT
  state.setValidator index
    { validator with
      effectiveBalance := min raised (withdrawalMaxEffectiveBalance preset fork validator) }

end EthLib.Consensus
