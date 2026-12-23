module

public import EthLib.Consensus.Credentials
public import EthLib.Consensus.Mutators
public import EthLib.Consensus.Transition.BuilderRequests
public import EthLib.Consensus.Transition.ExecutionAddress

/-!
# `Consensus.Transition.Requests`

From Electra: the withdrawals and consolidations that the execution layer requests.

A withdrawal request comes from the withdrawal address of a validator, as [EIP-7002] specifies.

An amount of zero asks for a full exit, which starts only when no partial withdrawal waits.

Any other amount asks for a partial withdrawal from a validator with compounding credentials.

It takes only the balance above the activation balance.

A consolidation request moves the balance of a source validator to a target, as [EIP-7251] says.

The source exits, and its balance moves once it can withdraw.

A request with one key for both source and target switches that validator to compounding instead.

A request that fails a condition changes nothing.

A 64-bit overflow is an error, and so is a known key at a position of `2^64` or more.

[EIP-7002]: https://eips.ethereum.org/EIPS/eip-7002#consensus-layer
[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork}

/-- The position of the first validator with a key in the registry, if any. -/
def findValidatorByPubkey (state : BeaconState preset fork) (pubkey : BLSPubkey) :
    Option (Fin state.validators.data.size) :=
  -- The first position whose validator has the key.
  state.validators.data.findFinIdx? (·.pubkey == pubkey)

/-- Whether a validator may send a request now. -/
def canRequest (config : Config) (state : BeaconState preset fork) (validator : Validator) :
    Except TransitionError Bool := do
  -- The validator is active in the current epoch, and its exit epoch is `FAR_FUTURE_EPOCH`.
  let epoch := getCurrentEpoch state
  if !isActiveValidatorAtFork fork validator epoch || validator.exitEpoch != FAR_FUTURE_EPOCH then
    return false
  -- It has been active for `SHARD_COMMITTEE_PERIOD` epochs at least.
  let eligible ←
    liftAccessor (liftArith (addChecked validator.activationEpoch config.SHARD_COMMITTEE_PERIOD))
  return eligible ≤ epoch

/-- From Electra: the state after a request to withdraw part of a balance. -/
def requestPartialWithdrawal (config : Config) (state : BeaconState preset fork)
    (electra : .pectra ≤ fork) (index : ValidatorIndex) (validator : Validator)
    (amount owed : Gwei) :
    Except TransitionError (BeaconState preset fork) := do
  -- The balance `b` of the validator.
  let balance ← liftAccessor (getBalance state index)
  -- It keeps `k = MIN_ACTIVATION_BALANCE + p`, for the amount `p` that already waits.
  let kept ← liftAccessor (liftArith (addChecked preset.MIN_ACTIVATION_BALANCE owed))
  -- Before Izar it has compounding credentials; Izar drops that check (izar/beacon-chain.md
  -- :4066–4067 at 1880af939).
  --
  -- Its effective balance is at least `MIN_ACTIVATION_BALANCE`, and its balance `b` is above `k`.
  unless (.izar ≤ fork || hasCompoundingWithdrawalCredential validator) &&
      preset.MIN_ACTIVATION_BALANCE ≤ validator.effectiveBalance && kept < balance do
    return state
  -- It withdraws `min(b - k, a)`, for the requested amount `a`.
  let toWithdraw := min (balance - kept) amount
  -- The withdrawal waits in the exit churn, then `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` epochs.
  let (state, exitEpoch) ←
    liftAccessor (computeExitEpochAndUpdateChurn config state electra toWithdraw)
  let withdrawableEpoch ←
    liftAccessor (liftArith (addChecked exitEpoch config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
  -- It joins the pending partial withdrawals.
  let pending ← liftAccessor (appendWithinLimit (state.pendingPartialWithdrawals electra)
    ⟨index, toWithdraw, withdrawableEpoch⟩)
  return { state with pendingPartialWithdrawals := fun _ => pending }

/-- From Electra: the state after a withdrawal request.

A known key at a position of `2^64` or more is an overflow. -/
def processWithdrawalRequest (config : Config) (state : BeaconState preset fork)
    (electra : .pectra ≤ fork) (request : WithdrawalRequest) :
    Except TransitionError (BeaconState preset fork) := do
  -- From Izar a request with a legacy key changes nothing (3d396fa7a beacon-chain.md:2864–2865).
  if .izar ≤ fork && isLegacyPubkey request.validatorPubkey.bytes then return state
  -- An amount of `FULL_EXIT_REQUEST_AMOUNT`, which is 0, asks for a full exit.
  let fullExit := request.amount == FULL_EXIT_REQUEST_AMOUNT
  -- While the pending partial withdrawals are at their limit, only a full exit is taken.
  if (state.pendingPartialWithdrawals electra).data.size ==
      preset.PENDING_PARTIAL_WITHDRAWALS_LIMIT.toNat && !fullExit then
    return state
  -- The key is that of a validator.
  let some position := findValidatorByPubkey state request.validatorPubkey | return state
  let index ← liftAccessor (liftArith (ofNatChecked position.val))
  let validator := state.validators.data[position]
  -- The source address of the request may act for it: from Izar its execution address, and
  -- before Izar the address that its `0x01` or `0x02` credentials name.
  unless isAuthorizedRequestSource fork validator request.sourceAddress do
    return state
  -- It is active, its exit epoch is `FAR_FUTURE_EPOCH`, and it has been active long enough.
  unless ← canRequest config state validator do return state
  -- The amount `p` of its partial withdrawals that already wait.
  let owed ← liftAccessor (getPendingBalanceToWithdraw state electra index)
  -- A full exit starts only when `p = 0`.
  if fullExit then
    if owed = 0 then liftAccessor (initiateValidatorExit config state index) else return state
  -- Any other amount asks for a partial withdrawal.
  else requestPartialWithdrawal config state electra index validator request.amount owed

/-- The credential and activity checks of Electra `is_valid_switch_to_compounding_request`.

PQ keeps these checks at spec d1489dc92. -/
def isValidSwitchToCompoundingRequest (state : BeaconState preset fork)
    (request : ConsolidationRequest) (validator : Validator) : Bool :=
  -- Before Izar, which has no credentials and ignores a request whose source is its target
  -- (izar/beacon-chain.md:4160–4161, :4178–4180 at 1880af939).
  --
  -- The request comes from the address of its credentials, which have the prefix `0x01`.
  --
  -- The validator is active, and its exit epoch is `FAR_FUTURE_EPOCH`.
  (!(.izar ≤ fork) && credentialAddress validator.withdrawalCredentials == request.sourceAddress) &&
    hasEth1WithdrawalCredential validator &&
    isActiveValidatorAtFork fork validator (getCurrentEpoch state) &&
    validator.exitEpoch == FAR_FUTURE_EPOCH

/-- From Electra: the state in which a source validator exits to consolidate into a target. -/
def queueConsolidation (config : Config) (state : BeaconState preset fork)
    (electra : .pectra ≤ fork) (sourceIndex : ValidatorIndex) (source : Validator)
    (targetIndex : ValidatorIndex) : Except TransitionError (BeaconState preset fork) := do
  -- The source exits in the consolidation churn, for its effective balance.
  --
  -- It may withdraw `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` epochs after that.
  let (state, exitEpoch) ← liftAccessor
    (computeConsolidationEpochAndUpdateChurn config state electra source.effectiveBalance)
  let withdrawableEpoch ←
    liftAccessor (liftArith (addChecked exitEpoch config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
  let state ← liftAccessor
    (state.setValidator sourceIndex { source with exitEpoch, withdrawableEpoch })
  -- The consolidation then waits in the queue.
  let pending ← liftAccessor (appendWithinLimit (state.pendingConsolidations electra)
    ⟨sourceIndex, targetIndex⟩)
  -- From Heze the source keeps its PQ registrations.
  return { state with pendingConsolidations := fun _ => pending }

/-- From Electra: the state after a consolidation request.

A known key at a position of `2^64` or more is an overflow. -/
def processConsolidationRequest (config : Config) (state : BeaconState preset fork)
    (electra : .pectra ≤ fork) (request : ConsolidationRequest) :
    Except TransitionError (BeaconState preset fork) := do
  -- From Izar a request with a legacy source or target key changes nothing.
  --
  -- The rule checks this first, before the switch and the churn.
  --
  -- That is 3d396fa7a beacon-chain.md:2976–2979.
  if .izar ≤ fork && (isLegacyPubkey request.sourcePubkey.bytes ||
      isLegacyPubkey request.targetPubkey.bytes) then
    return state
  -- A request with one key for source and target may only switch that validator to compounding.
  --
  -- The rule tests the switch first, then drops any other request with one key.
  --
  -- Here both are one branch.
  if request.sourcePubkey == request.targetPubkey then
    let some position := findValidatorByPubkey state request.sourcePubkey | return state
    let index ← liftAccessor (liftArith (ofNatChecked position.val))
    if isValidSwitchToCompoundingRequest state request state.validators.data[position] then
      liftAccessor (switchToCompoundingValidator state electra index)
    else return state
  else
    -- The request is ignored while the pending consolidations are at their limit.
    if (state.pendingConsolidations electra).data.size ==
        preset.PENDING_CONSOLIDATIONS_LIMIT.toNat then
      return state
    -- It is ignored while the churn of consolidations is at most `MIN_ACTIVATION_BALANCE`.
    if (← liftAccessor (getConsolidationChurnLimit config state)) ≤ preset.MIN_ACTIVATION_BALANCE
    then return state
    -- Both keys are those of validators.
    let some sourcePosition := findValidatorByPubkey state request.sourcePubkey | return state
    let some targetPosition := findValidatorByPubkey state request.targetPubkey | return state
    let sourceIndex ← liftAccessor (liftArith (ofNatChecked sourcePosition.val))
    let targetIndex ← liftAccessor (liftArith (ofNatChecked targetPosition.val))
    let source := state.validators.data[sourcePosition]
    let target := state.validators.data[targetPosition]
    -- The source address of the request may act for the source: from Izar its execution address,
    -- before Izar the address that its `0x01` or `0x02` credentials name.
    unless isAuthorizedRequestSource fork source request.sourceAddress do
      return state
    -- From Izar the consolidated balance is at most the target's largest effective balance plus
    -- one increment (izar/beacon-chain.md:4208–4211 at 1880af939); a sum of 2^64 or more is an
    -- overflow, as in the specification.
    if .izar ≤ fork then
      let consolidated ← liftAccessor (liftArith
        (addChecked (← liftAccessor (getBalance state sourceIndex))
          (← liftAccessor (getBalance state targetIndex))))
      let cap ← liftAccessor (liftArith
        (addChecked target.maxEffectiveBalance preset.EFFECTIVE_BALANCE_INCREMENT))
      if cap < consolidated then return state
    -- Before Izar the target has compounding credentials.
    unless .izar ≤ fork || hasCompoundingWithdrawalCredential target do return state
    -- Both are active in the current epoch, and the exit epoch of each is `FAR_FUTURE_EPOCH`.
    let epoch := getCurrentEpoch state
    unless isActiveValidatorAtFork fork source epoch && isActiveValidatorAtFork fork target epoch do return state
    unless source.exitEpoch == FAR_FUTURE_EPOCH && target.exitEpoch == FAR_FUTURE_EPOCH do
      return state
    -- The source has been active for `SHARD_COMMITTEE_PERIOD` epochs at least.
    let eligible ←
      liftAccessor (liftArith (addChecked source.activationEpoch config.SHARD_COMMITTEE_PERIOD))
    if epoch < eligible then return state
    -- No partial withdrawal of the source waits.
    if 0 < (← liftAccessor (getPendingBalanceToWithdraw state electra sourceIndex)) then
      return state
    -- The source exits to consolidate into the target.
    queueConsolidation config state electra sourceIndex source targetIndex

/-- Izar `process_set_sweep_threshold_request` (izar/beacon-chain.md:4350–4375 at 1880af939).

A request from the validator's execution address sets its largest effective balance.

The validator must not have started to exit, and the new value must differ from the old one.

It must be at least the balance, a whole number of increments, and within
`[MIN_ACTIVATION_BALANCE, MAX_EFFECTIVE_BALANCE_IZAR]`.

A request that fails a condition changes nothing. -/
def processSetSweepThresholdRequest (state : BeaconState preset fork) (_izar : .izar ≤ fork)
    (request : SetSweepThresholdRequest) : Except TransitionError (BeaconState preset fork) := do
  -- The key is the XMSS key of a validator.
  let some position := findValidatorByPubkey state (requestPubkey request.validatorPubkey)
    | return state
  let index ← liftAccessor (liftArith (ofNatChecked position.val))
  let validator := state.validators.data[position]
  -- The request comes from the validator's execution address.
  unless isAuthorizedRequestSource fork validator request.sourceAddress do return state
  -- The validator has not started to exit.
  unless validator.exitEpoch == FAR_FUTURE_EPOCH do return state
  -- The value changes.
  if validator.maxEffectiveBalance == request.threshold then return state
  -- It is at least the balance, so no excess becomes withdrawable at once.
  if request.threshold < (← liftAccessor (getBalance state index)) then return state
  -- `threshold % EFFECTIVE_BALANCE_INCREMENT` fails for a zero increment, as in the specification.
  if preset.EFFECTIVE_BALANCE_INCREMENT = 0 then throw (.accessor (.arith .divisionByZero))
  unless request.threshold % preset.EFFECTIVE_BALANCE_INCREMENT == 0 do return state
  if request.threshold < preset.MIN_ACTIVATION_BALANCE then return state
  if preset.MAX_EFFECTIVE_BALANCE_IZAR < request.threshold then return state
  liftAccessor (state.setValidator index { validator with maxEffectiveBalance := request.threshold })

/-- From Electra: one pass over the pending consolidations from the front, and the number it read.
-/
def passPendingConsolidations (nextEpoch : Epoch) (state : BeaconState preset fork) :
    List PendingConsolidation → Except TransitionError (BeaconState preset fork × Nat)
  | [] => return (state, 0)
  | consolidation :: rest => do
    -- A consolidation from a slashed source is read and dropped.
    let source ← liftAccessor (getValidator state consolidation.sourceIndex)
    if source.slashed then
      let (state, read) ← passPendingConsolidations nextEpoch state rest
      return (state, read + 1)
    -- The pass stops at the first source that cannot yet withdraw in the next epoch.
    if nextEpoch < source.withdrawableEpoch then return (state, 0)
    -- Else `min(b, e)` moves from the source to the target.
    --
    -- Here `b` is the balance of the source and `e` its effective balance.
    let balance ← liftAccessor (getBalance state consolidation.sourceIndex)
    let moved := min balance source.effectiveBalance
    let state ← liftAccessor (decreaseBalance state consolidation.sourceIndex moved)
    let state ← liftAccessor (increaseBalance state consolidation.targetIndex moved)
    let (state, read) ← passPendingConsolidations nextEpoch state rest
    return (state, read + 1)

/-- From Electra: the state after the pending consolidations of an epoch. -/
def processPendingConsolidations (state : BeaconState preset fork) (electra : .pectra ≤ fork) :
    Except TransitionError (BeaconState preset fork) := do
  -- One pass from the front of the queue, against the next epoch.
  let nextEpoch ← liftAccessor (liftArith (addChecked (getCurrentEpoch state) 1))
  let queue := state.pendingConsolidations electra
  let (state, read) ← passPendingConsolidations nextEpoch state queue.data.toList
  -- The queue keeps the consolidations that the pass did not read.
  let left : PendingConsolidations preset fork :=
    ⟨queue.data.extract read, fun before => by
      have bound := queue.bound before
      simp only [Array.size_extract]
      omega⟩
  return { state with pendingConsolidations := fun _ => left }

end EthLib.Consensus
