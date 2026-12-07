module

public import EthLib.Consensus.Credentials
public import EthLib.Consensus.Reserve
public import EthLib.Consensus.Mutators

/-! # PQ validator replacement

A deposit can book a larger validator into the place of an active validator. The churn
limit supplied by the caller counts only validators active under the PQ rule. -/

@[expose] public section

namespace EthLib.Consensus.PqDeposits

open Base Uint64

/-- Replacement records the handover in the old signer's eligibility epoch. -/
def replaced (v : Validator) : Bool := v.activationEpoch < v.activationEligibilityEpoch

/-- The old signer stays active up to, but not including, the handover epoch. -/
def active (v : Validator) (epoch : Epoch) : Bool :=
  !(replaced v && v.activationEligibilityEpoch ≤ epoch) && isActiveValidator v epoch

/-- A scheduled deposit entrant is not a reserve validator before activation. -/
def reserve (forkEpoch : Epoch) (v : Validator) (epoch : Epoch) : Bool :=
  if replaced v then v.activationEligibilityEpoch ≤ epoch && epoch < v.exitEpoch
  else !(isScheduledValidator v epoch && forkEpoch < v.activationEligibilityEpoch) &&
    isReserveValidator v epoch

/-- Once replaced, a signer no longer holds a seat, even before the handover. -/
def hasSeatValidator (v : Validator) (epoch : Epoch) : Bool := !replaced v && holdsPlace v epoch

/-- Exit an unscheduled reserve validator without churn. A replaced signer stays slashable and
returns false so the request handler can take the queued exit path. -/
def initiateReserveExit (forkEpoch : Epoch) (s : BeaconState preset fork) (index : ValidatorIndex) :
    Except AccessorError (BeaconState preset fork × Bool) := do
  let v ← getValidator s index
  let epoch := getCurrentEpoch s
  unless reserve forkEpoch v epoch && !isScheduledValidator v epoch && !replaced v do return (s, false)
  let next ← liftArith (addChecked epoch 1)
  return (← s.setValidator index { v with exitEpoch := next, withdrawableEpoch := next }, true)

/-- A replaced signer may return only after the handover epoch and before initiating an exit. -/
def refillCandidate (forkEpoch : Epoch) (state : BeaconState preset fork) (v : Validator) : Bool :=
  if replaced v then v.exitEpoch == FAR_FUTURE_EPOCH && v.activationEligibilityEpoch < getCurrentEpoch state
  else isRefillCandidate forkEpoch state v

/-- An unscheduled reserve validator or an unexiting replaced signer keeps its effective balance cap. -/
def effectiveBalanceCap (preset : Preset) (v : Validator) : Gwei :=
  if v.exitEpoch == FAR_FUTURE_EPOCH && (replaced v ||
      (v.activationEligibilityEpoch < FAR_FUTURE_EPOCH && v.activationEpoch == FAR_FUTURE_EPOCH))
  then v.effectiveBalance else getMaxEffectiveBalance preset v

/-- Choose the smallest eligible signer; the last index wins a tie. Return it only for a strict gain. -/
def replacementTarget (validators : Array Validator) (epoch : Epoch) (amount : Gwei) :
    Option (Validator × Nat) := do
  let smallest ← validators.toList.zipIdx.foldl (init := none) fun best (v, i) =>
    if active v epoch && v.exitEpoch == FAR_FUTURE_EPOCH && !replaced v then
      match best with
      | none => some (v, i)
      | some (old, _) => if v.effectiveBalance ≤ old.effectiveBalance then some (v, i) else best
    else best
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

/-- Schedule an entrant on consolidation churn and record how it entered. Refill calls this with
the returning validator's effective balance, after selecting it for a free place. -/
def schedule (perEpoch : Gwei) (state : BeaconState preset fork) (electra : .pectra ≤ fork)
    (index : ValidatorIndex) (amount : Gwei) (path : Admission) (forkEpoch : Epoch) :
    Except AccessorError (BeaconState preset fork × Epoch) := do
  let first ← liftArith (computeActivationExitEpoch preset (getCurrentEpoch state))
  let (epoch, left) ← liftArith (churnQueue (state.earliestConsolidationEpoch electra) first
    perEpoch (state.consolidationBalanceToConsume electra) amount)
  let booked := { state with
    earliestConsolidationEpoch := fun _ => epoch
    consolidationBalanceToConsume := fun _ => left }
  let entrant ← getValidator booked index
  let marker ← liftArith (path.marker forkEpoch (getCurrentEpoch state))
  let entered ← booked.setValidator index { entrant with
    activationEpoch := epoch, activationEligibilityEpoch := marker }
  return (entered, epoch)

/-- After eligibility updates and ejections, fill open seats by decreasing effective balance,
breaking ties by increasing registry index. The reserve marker is restored on every return. -/
def refill (config : Config) (perEpoch : Gwei) (state : BeaconState preset fork)
    (electra : .pectra ≤ fork) : Except AccessorError (BeaconState preset fork) := do
  if perEpoch ≤ preset.MIN_ACTIVATION_BALANCE then return state
  let epoch := getCurrentEpoch state
  let entries := state.validators.data.toList.zipIdx
  let occupied := entries.countP fun (v, _) => hasSeatValidator v epoch
  let candidates := entries.filter fun (v, _) => refillCandidate config.PQ_FORK_EPOCH state v &&
    preset.MIN_ACTIVATION_BALANCE ≤ v.effectiveBalance
  let ranked := candidates.mergeSort fun (v, i) (w, j) =>
    if v.effectiveBalance == w.effectiveBalance then i ≤ j else w.effectiveBalance < v.effectiveBalance
  (ranked.take (config.MAX_ACTIVE_VALIDATORS.toNat - occupied)).foldlM (init := state) fun s (v, i) => do
    let index ← liftArith (ofNatChecked i)
    return (← schedule perEpoch s electra index v.effectiveBalance .fromReserve config.PQ_FORK_EPOCH).1

/-- Book the full amount on the consolidation queue. The replaced signer keeps its activation
epoch for slashing. No eligible signer or insufficient churn leaves the state unchanged. -/
def replaceSmallest (perEpoch : Gwei) (state : BeaconState preset fork) (electra : .pectra ≤ fork)
    (index : ValidatorIndex) (amount : Gwei) (path : Admission) (forkEpoch : Epoch) :
    Except AccessorError (BeaconState preset fork × Bool) := do
  if perEpoch ≤ preset.MIN_ACTIVATION_BALANCE then return (state, false)
  let some (old, i) := replacementTarget state.validators.data (getCurrentEpoch state) amount
    | return (state, false)
  let (entered, epoch) ← schedule perEpoch state electra index amount path forkEpoch
  return (← entered.setValidatorAt i { old with activationEligibilityEpoch := epoch }, true)

/-- Credit the top-up even if no validator can be replaced. The bid uses the credential cap,
not the frozen reserve cap, and does not change the stored effective balance. -/
def applyTopUp (forkEpoch : Epoch) (churn : BeaconState preset fork → Except AccessorError Gwei)
    (state : BeaconState preset fork) (electra : .pectra ≤ fork) (index : ValidatorIndex)
    (amount : Gwei) : Except AccessorError (BeaconState preset fork) := do
  let credited ← increaseBalance state index amount
  let v ← getValidator credited index
  unless refillCandidate forkEpoch credited v do return credited
  let bid := min (roundToIncrement preset (← getBalance credited index)) (getMaxEffectiveBalance preset v)
  return (← replaceSmallest (← churn credited) credited electra index bid .fromReserve forkEpoch).1

end EthLib.Consensus.PqDeposits
