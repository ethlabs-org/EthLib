module

public import EthLib.Consensus.Credentials
public import EthLib.Consensus.Reserve
public import EthLib.Consensus.Mutators

/-! # PQ validator replacement

The caller supplies the churn limit calculated with the PQ active set. -/

@[expose] public section

namespace EthLib.Consensus.PqDeposits

open Base Uint64

/-- Replacement records the handover in the old signer's eligibility epoch. -/
def replaced (v : Validator) : Bool := v.activationEpoch < v.activationEligibilityEpoch

/-- The old signer stays active up to, but not including, the handover epoch. -/
def active (v : Validator) (epoch : Epoch) : Bool :=
  !(replaced v && v.activationEligibilityEpoch ≤ epoch) && isActiveValidator v epoch

/-- Once replaced, a signer no longer holds a seat, even before the handover. -/
abbrev hasSeatValidator := EthLib.Consensus.hasSeatValidator

/-- A scheduled deposit entrant is not a reserve validator before activation. -/
def reserve (forkEpoch : Epoch) (v : Validator) (epoch : Epoch) : Bool :=
  if replaced v then v.activationEligibilityEpoch ≤ epoch && epoch < v.exitEpoch
  else !(hasSeatValidator v epoch && forkEpoch < v.activationEligibilityEpoch) &&
    isReserveValidator v epoch

/-- Exit an unscheduled reserve validator without churn unless it was replaced. -/
def initiateReserveExit (forkEpoch : Epoch) (s : BeaconState preset fork) (index : ValidatorIndex) :
    Except AccessorError (BeaconState preset fork × Bool) := do
  let v ← getValidator s index
  let epoch := getCurrentEpoch s
  unless reserve forkEpoch v epoch && !hasSeatValidator v epoch && !replaced v do
    return (s, false)
  let next ← liftArith (addChecked epoch 1)
  return (← s.setValidator index { v with exitEpoch := next, withdrawableEpoch := next }, true)

/-- A replaced signer may return only after the handover epoch and before initiating an exit. -/
def refillCandidate (forkEpoch : Epoch) (state : BeaconState preset fork) (v : Validator) : Bool :=
  if replaced v then
    v.exitEpoch == FAR_FUTURE_EPOCH && v.activationEligibilityEpoch < getCurrentEpoch state
  else isRefillCandidate forkEpoch state v

/-- Freeze the cap of unscheduled reserve validators and replaced signers that are not exiting. -/
def effectiveBalanceCap (preset : Preset) (v : Validator) : Gwei :=
  if v.exitEpoch == FAR_FUTURE_EPOCH && (replaced v ||
      (v.activationEligibilityEpoch < FAR_FUTURE_EPOCH && v.activationEpoch == FAR_FUTURE_EPOCH))
  then v.effectiveBalance else getMaxEffectiveBalance preset v

/-- Only an active signer with neither a queued exit nor a replacement can give up its seat. -/
def replaceable (epoch : Epoch) (v : Validator) : Bool :=
  active v epoch && v.exitEpoch == FAR_FUTURE_EPOCH && !replaced v

/-- Choose the smallest active validator that can be replaced, breaking ties by highest index. -/
def getSmallestActiveValidatorIndex (validators : Array Validator) (epoch : Epoch) :
    Option (Validator × Nat) :=
  validators.toList.zipIdx.foldl (init := none) fun best entry =>
    if replaceable epoch entry.1 then
      match best with
      | none => some entry
      | some (old, _) =>
        if entry.1.effectiveBalance ≤ old.effectiveBalance then some entry else best
    else best

/-- The bid must exceed the smallest validator's effective balance. -/
def replacementTarget (validators : Array Validator) (epoch : Epoch) (amount : Gwei) :
    Option (Validator × Nat) := do
  let smallest ← getSmallestActiveValidatorIndex validators epoch
  if smallest.1.effectiveBalance < amount then some smallest else none

/-- Admission of a new validator and return from the reserve use different eligibility markers. -/
inductive Admission where
  | newValidator
  | fromReserve

/-- A new entrant is eligible next epoch. Refill and reserve top-ups restore the fork marker. -/
def Admission.marker (path : Admission) (forkEpoch current : Epoch) : Except ArithError Epoch :=
  match path with
  | .newValidator => addChecked current 1
  | .fromReserve => .ok forkEpoch

/-- A replaced entrant regains the upgrade marker before its new activation takes effect. -/
def moveToActiveValidator (perEpoch : Gwei) (state : BeaconState preset fork) (electra : .pectra ≤ fork)
    (index : ValidatorIndex) (amount : Gwei) (forkEpoch : Epoch) :
    Except AccessorError (BeaconState preset fork × Epoch) := do
  let first ← liftArith (computeActivationExitEpoch preset (getCurrentEpoch state))
  let (epoch, left) ← liftArith (churnQueue (state.earliestConsolidationEpoch electra) first
    perEpoch (state.consolidationBalanceToConsume electra) amount)
  let booked := { state with
    earliestConsolidationEpoch := fun _ => epoch
    consolidationBalanceToConsume := fun _ => left }
  let entrant ← getValidator booked index
  let marker := if replaced entrant then forkEpoch else entrant.activationEligibilityEpoch
  let entered ← booked.setValidator index { entrant with
    activationEpoch := epoch, activationEligibilityEpoch := marker }
  return (entered, epoch)

/-- A new deposit gets the next-epoch marker only after winning admission. -/
def schedule (perEpoch : Gwei) (state : BeaconState preset fork) (electra : .pectra ≤ fork)
    (index : ValidatorIndex) (amount : Gwei) (path : Admission) (forkEpoch : Epoch) :
    Except AccessorError (BeaconState preset fork × Epoch) := do
  let (moved, epoch) ← moveToActiveValidator perEpoch state electra index amount forkEpoch
  match path with
  | .fromReserve => return (moved, epoch)
  | .newValidator =>
    let v ← getValidator moved index
    let marker ← liftArith (addChecked (getCurrentEpoch state) 1)
    return (← moved.setValidator index { v with activationEligibilityEpoch := marker }, epoch)

/-- Refill selects a ranked prefix no longer than the number of open seats. -/
def refillEntries (config : Config) (state : BeaconState preset fork) : List (Validator × Nat) :=
  let epoch := getCurrentEpoch state
  let entries := state.validators.data.toList.zipIdx
  let occupied := entries.countP fun (v, _) => hasSeatValidator v epoch
  if config.MAX_ACTIVE_VALIDATORS.toNat ≤ occupied then [] else
  let candidates := entries.filter fun (v, _) => refillCandidate config.PQ_FORK_EPOCH state v &&
    preset.MIN_ACTIVATION_BALANCE ≤ v.effectiveBalance
  let ranked := candidates.mergeSort fun (v, i) (w, j) =>
    if v.effectiveBalance == w.effectiveBalance then i ≤ j
    else w.effectiveBalance < v.effectiveBalance
  ranked.take (config.MAX_ACTIVE_VALIDATORS.toNat - occupied)

/-- Fill open seats by decreasing effective balance, breaking ties by increasing registry index. -/
def refill (config : Config) (perEpoch : Gwei) (state : BeaconState preset fork)
    (electra : .pectra ≤ fork) : Except AccessorError (BeaconState preset fork) := do
  if perEpoch ≤ preset.MIN_ACTIVATION_BALANCE then return state
  (refillEntries config state).foldlM (init := state) fun s (v, i) => do
    let index ← liftArith (ofNatChecked i)
    return (← moveToActiveValidator perEpoch s electra index v.effectiveBalance
      config.PQ_FORK_EPOCH).1

/-- Book the full amount without changing the outgoing signer's activation epoch. -/
def replaceSmallest (perEpoch : Gwei) (state : BeaconState preset fork) (electra : .pectra ≤ fork)
    (index : ValidatorIndex) (amount : Gwei) (path : Admission) (forkEpoch : Epoch) :
    Except AccessorError (BeaconState preset fork × Bool) := do
  if perEpoch ≤ preset.MIN_ACTIVATION_BALANCE then return (state, false)
  let some (old, i) := replacementTarget state.validators.data (getCurrentEpoch state) amount
    | return (state, false)
  let (entered, epoch) ← schedule perEpoch state electra index amount path forkEpoch
  return (← entered.setValidatorAt i { old with activationEligibilityEpoch := epoch }, true)

/-- Credit the top-up even if no validator can be replaced. -/
def applyTopUp (forkEpoch : Epoch) (churn : BeaconState preset fork → Except AccessorError Gwei)
    (state : BeaconState preset fork) (electra : .pectra ≤ fork) (index : ValidatorIndex)
    (amount : Gwei) : Except AccessorError (BeaconState preset fork) := do
  let credited ← increaseBalance state index amount
  let v ← getValidator credited index
  unless refillCandidate forkEpoch credited v do return credited
  let bid := min (roundToIncrement preset (← getBalance credited index))
    (getMaxEffectiveBalance preset v)
  return (← replaceSmallest (← churn credited) credited electra index bid .fromReserve forkEpoch).1

end EthLib.Consensus.PqDeposits
