module

public import EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.ParentPayload
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.Room
public import EthLib.Consensus.Proofs.Transition.Totality.UpgradeIzar1880Run
public import EthLib.Consensus.Transition.Requests
-- The proofs use the private `ExitRoom.of_moves`.
import all EthLib.Consensus.Proofs.Transition.BlockAccepted.Room
-- The proofs use the private bounds on the exit churn and the steps of the two requests.
import all EthLib.Consensus.Proofs.Transition.Totality.ExitsBlock
-- The proofs use the private `exitChurnLimitAtFork_exists_ok`.
import all EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
-- The proofs use the private steps that keep the attesting sets.
import all EthLib.Consensus.Proofs.Transition.SetsKeptBlock
-- The proofs use the private steps that keep the stored maxima.
import all EthLib.Consensus.Proofs.Transition.StoredBound
-- The proofs use the private step of a consolidation request that raises no balance.
import all EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Totality.Consolidations
import EthLib.Consensus.Proofs.Transition.Totality.EffectiveBalances

/-!
# Proofs: the withdrawal and consolidation requests of a block from Gloas succeed

The execution layer makes these requests, and a request that fails a condition changes nothing.

So a request puts no condition on the block: only checked arithmetic can fail.

The room bounds each sum that a request checks.

A withdrawal request moves the exit queue, so the room counts the epochs of the requests to come.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config}
  {state after : BeaconState preset fork} {electra : .pectra ≤ fork}

/-- The room for the requests of a parent payload, with `owed` epochs for those to come. -/
structure ParentRequestsRoom (config : Config) (state : BeaconState preset fork) (owed : Nat) :
    Prop where
  /-- Each exit succeeds, and the exit queue has room for the epochs owed. -/
  exits : ExitRoom config state owed
  /-- Each validator has a balance. -/
  matched : BalancesMatch state
  /-- The epoch has room for the period that a validator must serve. -/
  served : (getCurrentEpoch state).toNat + config.SHARD_COMMITTEE_PERIOD.toNat < 2 ^ 64
  /-- The partial withdrawals that wait for one validator fit with the activation balance. -/
  partials : ∀ (electra : .pectra ≤ fork) (index : ValidatorIndex),
    preset.MIN_ACTIVATION_BALANCE.toNat + queuedPartialSum state electra index < 2 ^ 64
  /-- The balances fit with one churn of exits. -/
  balances : balanceSum state + exitChurnCeiling config state < 2 ^ 64
  /-- The balances of two validators fit. -/
  doubled : 2 * balanceSum state < 2 ^ 64
  /-- From Izar each stored maximum is at most the largest one. -/
  storedBound : .izar ≤ fork → ∀ v ∈ state.validators.data,
    v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR
  /-- That maximum fits with one increment. -/
  capRoom : preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64

/-- The epochs that a withdrawal request can move the exit queue, for balances of at most `cap`. -/
def withdrawalRequestCost (preset : Preset) (cap : Nat) (request : WithdrawalRequest) : Nat :=
  min request.amount.toNat cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1

/-! ## The checks that both requests make -/

/-- A position of the registry converts to an index. -/
private theorem ParentRequestsRoom.index {owed : Nat} (room : ParentRequestsRoom config state owed)
    (position : Fin state.validators.data.size) :
    ofNatChecked position.val = .ok position.val.toUInt64 ∧
      position.val.toUInt64.toNat = position.val := by
  have within := room.exits.within
  unfold BeaconState.RegistryWithinLimit at within
  have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  have inside := position.isLt
  exact ⟨ofNatChecked_of_lt (by omega), by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)⟩

/-- The amount that waits for a validator is read. -/
private theorem ParentRequestsRoom.pending {owed : Nat}
    (room : ParentRequestsRoom config state owed)
    (index : ValidatorIndex) :
    ∃ amount, getPendingBalanceToWithdraw state electra index = .ok amount ∧
      amount.toNat = queuedPartialSum state electra index := by
  have small := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (room.partials electra index)
  have value : (queuedPartialSum state electra index).toUInt64.toNat =
      queuedPartialSum state electra index := by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt small
  refine ⟨(queuedPartialSum state electra index).toUInt64, ?_, value⟩
  rw [getPendingBalanceToWithdraw_ok_iff, value]
  simp only [queuedPartialSum, Base.sum_map_ite_eq_sum_filter
    fun withdrawal : PendingPartialWithdrawal => withdrawal.validatorIndex = index] at small ⊢
  exact ⟨small, trivial⟩

/-- An active validator has a checked end of the period that it must serve. -/
private theorem ParentRequestsRoom.period {owed : Nat} (room : ParentRequestsRoom config state owed)
    {validator : Validator}
    (active : isActiveValidatorAtFork fork validator (getCurrentEpoch state) = true) :
    addChecked validator.activationEpoch config.SHARD_COMMITTEE_PERIOD =
      .ok (validator.activationEpoch + config.SHARD_COMMITTEE_PERIOD) := by
  have served := room.served
  simp only [isActiveValidatorAtFork, isActiveValidator, Bool.and_eq_true,
    decide_eq_true_eq] at active
  have started := UInt64.le_iff_toNat_le.mp active.1
  exact addChecked_of_lt (by omega)

/-- Whether a validator may send a request is read. -/
private theorem ParentRequestsRoom.canRequest {owed : Nat}
    (room : ParentRequestsRoom config state owed)
    (validator : Validator) :
    ∃ allowed, canRequestWithdrawal config state validator = .ok allowed := by
  unfold canRequestWithdrawal
  by_cases active : isActiveValidatorAtFork fork validator (getCurrentEpoch state) = true
  · by_cases stays : validator.exitEpoch = FAR_FUTURE_EPOCH
    · simp only [active, stays, room.period active, liftAccessor, liftArith, Except.mapError,
        bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl⟩
    · exact ⟨false, by simp [stays, pure, Except.pure]⟩
  · have active := Bool.eq_false_iff.mpr active
    exact ⟨false, by simp only [active, Bool.not_false, Bool.true_or, ↓reduceIte, pure,
      Except.pure]⟩

/-! ## Withdrawal requests -/

/-- An amount within the epochs owed is placed in the exit queue, and its withdrawal fits. -/
private theorem ExitRoom.computeExitEpoch_exists_ok (gloas : .glamsterdam ≤ fork) {owed : Nat}
    -- The state has room for exits, with `owed` epochs left.
    (room : ExitRoom config state owed) {amount : Gwei}
    -- The amount plus the exit churn ceiling is below `2^64`.
    (fits : amount.toNat + exitChurnCeiling config state < 2 ^ 64)
    -- The amount in increments, plus one, is at most the epochs owed.
    (cost : amount.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1 ≤ owed) :
    -- The exit epoch is computed, and it sets the churn left and the end of the queue.
    ∃ epoch left, computeExitEpochAndUpdateChurn config state electra amount =
        .ok ({ state with
          exitBalanceToConsume := fun _ => left, earliestExitEpoch := fun _ => epoch }, epoch) ∧
      -- The epoch plus the withdrawal delay is below `2^64`.
      epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 := by
  obtain ⟨bound, first, queues, exits, space⟩ := room.queue
  obtain ⟨queue, consolidations⟩ := queues electra
  obtain ⟨churn, churnOk, lower, upper⟩ := exitChurnLimitAtFork_exists_ok (config := config)
    (by rw [ite_eq_left gloas]; exact room.exitQuotient) room.within (room.summed gloas)
    room.increment room.minimum (fun _ => room.maximum) room.inRange room.held
  have positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    UInt64.lt_iff_toNat_lt.mp room.increment
  let firstEpoch := ((getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat).toUInt64
  have firstValue : firstEpoch.toNat =
      (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat := by
    change (_ % 2 ^ 64) = _
    exact Nat.mod_eq_of_lt (by omega)
  have shares := Nat.div_le_div_left (a := amount.toNat) lower positive
  obtain ⟨epoch, left, placed⟩ := placeInChurnQueue_exists_ok
    (earliestEpoch := state.earliestExitEpoch electra) (firstEpoch := firstEpoch)
    (perEpochChurn := churn) (churnLeft := state.exitBalanceToConsume electra)
    (amount := amount) (by omega) (by rw [UInt64.toNat_max]; omega) (by omega)
  have computed := computeExitEpochAndUpdateChurn_eq_result
    { firstEpoch, firstEpochOk := computeActivationExitEpoch_ok_iff.mpr ⟨by omega, firstValue⟩,
      perEpochChurn := churn, perEpochChurnOk := churnOk, epoch, left, placed }
  obtain ⟨_, -, epochLe, -⟩ := exitChurn_bound room.rates
    (Holds.initial first exits fun _ => ⟨queue, consolidations⟩) computed
  change epoch.toNat ≤ _ at epochLe
  exact ⟨epoch, left, computed, by omega⟩

/-- A list that lost its limit takes one more element. -/
private theorem appendWithinLimit_of_unlimited {switch fork : Base.Fork} {α : Type} {limit : Nat}
    (unlimited : ¬fork < switch) (list : Serialization.Ssz.ForkList switch fork α limit none)
    (item : α) : ∃ longer, appendWithinLimit list item = .ok longer ∧
      longer.data = list.data.push item :=
  ⟨_, appendWithinLimit_of_fits
    (Serialization.Ssz.withinBound_forkLimit_none fun before => absurd before unlimited) item, rfl⟩

/-- **A withdrawal request succeeds**, and keeps room for the partial withdrawals that wait. -/
private theorem processWithdrawalRequest_total (gloas : .glamsterdam ≤ fork) {owed cap : Nat}
    {request : WithdrawalRequest}
    (capped : balanceSum state ≤ cap)
    (room : ParentRequestsRoom config state (withdrawalRequestCost preset cap request + owed)) :
    ∃ after, processWithdrawalRequest config state electra request = .ok after ∧
      ∀ index, preset.MIN_ACTIVATION_BALANCE.toNat +
        queuedPartialSum after electra index < 2 ^ 64 := by
  have same : ∃ after, (Except.ok state : Except TransitionError _) = .ok after ∧
      ∀ index, preset.MIN_ACTIVATION_BALANCE.toNat +
        queuedPartialSum after electra index < 2 ^ 64 := ⟨state, rfl, room.partials electra⟩
  unfold processWithdrawalRequest
  simp only [bind, Except.bind, pure, Except.pure]
  split
  · exact same
  split
  · exact same
  split
  rotate_left
  · exact same
  rename_i position located
  obtain ⟨indexOk, indexValue⟩ := room.index position
  obtain ⟨allowed, allowedOk⟩ := room.canRequest state.validators.data[position]
  obtain ⟨waits, waitsOk, waitsValue⟩ := room.pending (electra := electra) position.val.toUInt64
  have inside : position.val.toUInt64.toNat < state.validators.data.size := by
    rw [indexValue]
    exact position.isLt
  simp only [indexOk, allowedOk, waitsOk, liftAccessor, liftArith, Except.mapError]
  split
  rotate_left
  · exact same
  cases allowed
  · exact same
  simp only [↓reduceIte]
  split
  · -- A full exit starts when nothing waits.
    split
    · obtain ⟨after, exited⟩ := room.exits.initiateValidatorExit_exists_ok gloas inside
      refine ⟨after, by rw [exited], ?_⟩
      have kept : after.pendingPartialWithdrawals = state.pendingPartialWithdrawals := by
        obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok exited
        · rfl
        · obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
          obtain ⟨_, rfl⟩ := setValidator_ok set
          rfl
      simpa only [queuedPartialSum, kept] using room.partials electra
    · exact same
  -- A partial withdrawal takes at most the balance above what already waits.
  have matched := room.matched
  unfold BalancesMatch at matched
  have held : position.val.toUInt64.toNat < state.balances.data.size := by omega
  have balanceOk := getBalance_eq_ok_iff.mpr (Array.getElem?_eq_getElem held)
  have balanceLe := balance_le_balanceSum state held
  generalize state.balances.data[position.val.toUInt64.toNat]'held = balance
    at balanceOk balanceLe
  have waiting := room.partials electra position.val.toUInt64
  have keptOk := addChecked_of_lt (a := preset.MIN_ACTIVATION_BALANCE) (b := waits) (by omega)
  have keptValue := toNat_add_of_lt (a := preset.MIN_ACTIVATION_BALANCE) (b := waits) (by omega)
  unfold requestPartialWithdrawal
  simp only [balanceOk, keptOk, liftAccessor, liftArith, Except.mapError, bind, Except.bind, pure,
    Except.pure]
  split
  rotate_left
  · exact same
  rename_i enough
  simp only [Bool.and_eq_true, decide_eq_true_eq] at enough
  have above := UInt64.lt_iff_toNat_lt.mp enough.2
  have excess : (balance - (preset.MIN_ACTIVATION_BALANCE + waits)).toNat =
      balance.toNat - (preset.MIN_ACTIVATION_BALANCE + waits).toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt enough.2)
  generalize taken : min (balance - (preset.MIN_ACTIVATION_BALANCE + waits)) request.amount =
    amount
  have amountLe : amount.toNat ≤ balance.toNat - (preset.MIN_ACTIVATION_BALANCE + waits).toNat ∧
      amount.toNat ≤ request.amount.toNat := by
    rw [← taken, UInt64.toNat_min]
    omega
  have balances := room.balances
  have share : amount.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤
      min request.amount.toNat cap / preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    Nat.div_le_div_right (by omega)
  obtain ⟨epoch, left, churned, delayed⟩ := room.exits.computeExitEpoch_exists_ok
    (electra := electra) gloas
    (amount := amount) (by omega) (by unfold withdrawalRequestCost; omega)
  obtain ⟨pending, appended, pendingValue⟩ := appendWithinLimit_of_unlimited
    (Nat.not_lt_of_le gloas) (state.pendingPartialWithdrawals electra)
    (⟨position.val.toUInt64, amount, epoch + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY⟩ :
      PendingPartialWithdrawal)
  simp only [churned, addChecked_of_lt delayed, appended]
  refine ⟨_, rfl, fun index => ?_⟩
  have old := room.partials electra index
  unfold queuedPartialSum at waitsValue old ⊢
  simp only [pendingValue, Array.toList_push, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_singleton]
  split
  · rename_i own
    subst own
    have := balance.toNat_lt
    omega
  · simpa using old

/-- An accepted request keeps the room, less the epochs that it can take. -/
private theorem ParentRequestsRoom.withdrawn {owed cap : Nat} {request : WithdrawalRequest}
    (capped : balanceSum state ≤ cap)
    (room : ParentRequestsRoom config state (withdrawalRequestCost preset cap request + owed))
    (ok : processWithdrawalRequest config state electra request = .ok after)
    (partials : ∀ index, preset.MIN_ACTIVATION_BALANCE.toNat +
      queuedPartialSum after electra index < 2 ^ 64) :
    ParentRequestsRoom config after owed := by
  have size := (sameSizes_processWithdrawalRequest ok).1
  have effective := effectiveKept_withdrawalRequest ok
  have frame := (frame_processWithdrawalRequest ok).toFrame
  have summed : balanceSum after = balanceSum state := by
    simp only [balanceSum, processWithdrawalRequest_balances ok]
  have ceiling : exitChurnCeiling config after = exitChurnCeiling config state := by
    simp only [exitChurnCeiling, effectiveBalanceSum_eq_of_effectiveKept size effective]
  exact ⟨room.exits.of_moves
      (fun _ => moves_withdrawalRequest room.exits.rates capped ok) size effective
      (setsSame_processWithdrawalRequest ok).setsKept frame.slot,
    frame.balancesMatch room.matched, by simpa only [getCurrentEpoch, frame.slot] using room.served,
    fun _ => partials, by rw [summed, ceiling]; exact room.balances,
    by rw [summed]; exact room.doubled,
    fun izar =>
      (StoredBound.keeps_processWithdrawalRequest ok).bounded (room.storedBound izar), room.capRoom⟩

/-- **The withdrawal requests of a parent payload succeed**, in a state with room for them. -/
theorem foldlM_processWithdrawalRequest_exists_ok (gloas : .glamsterdam ≤ fork) {owed cap : Nat}
    {requests : List WithdrawalRequest}
    -- The cap is at least the sum of the balances, which the requests keep.
    (capped : balanceSum state ≤ cap)
    (room : ParentRequestsRoom config state
      ((requests.map (withdrawalRequestCost preset cap)).sum + owed)) :
    -- The requests succeed, and the state after them keeps the room for `owed` epochs.
    ∃ after, requests.foldlM (processWithdrawalRequest config · electra ·) state =
      .ok after ∧ ParentRequestsRoom config after owed := by
  induction requests generalizing state with
  | nil => exact ⟨state, rfl, by simpa using room⟩
  | cons first rest ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_assoc] at room
    obtain ⟨middle, firstOk, partials⟩ :=
      processWithdrawalRequest_total (electra := electra) gloas capped room
    have summed : balanceSum middle = balanceSum state := by
      simp only [balanceSum, processWithdrawalRequest_balances firstOk]
    obtain ⟨after, restOk, roomed⟩ :=
      ih (summed ▸ capped) (room.withdrawn capped firstOk partials)
    exact ⟨after, by simp only [List.foldlM_cons, firstOk, bind, Except.bind]; exact restOk,
      roomed⟩

/-! ## Consolidation requests -/

/-- The churn of consolidations is read, and is at most one churn bound of exits. -/
private theorem ExitRoom.consolidationChurn (gloas : .glamsterdam ≤ fork) {owed : Nat}
    (room : ExitRoom config state owed) :
    ∃ churn, getConsolidationChurnLimit config state = .ok churn ∧
      churn.toNat ≤ exitChurnCeiling config state := by
  obtain ⟨total, totalOk, -, -⟩ :=
    getTotalActiveBalance_exists_ok room.within (room.summed gloas) room.inRange room.held
  -- The share of the total rounds down, since the increment is not zero.
  obtain ⟨churn, rounded⟩ : ∃ churn, roundToIncrement preset
      (total / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT) = .ok churn :=
    ⟨_, roundToIncrement_ok_iff.mpr ⟨(UInt64.ne_of_lt room.increment).symm, rfl⟩⟩
  have computed : getConsolidationChurnLimit config state = .ok churn := by
    simp only [getConsolidationChurnLimit, gloas, totalOk, divChecked, room.consolidationQuotient,
      rounded, liftArith, Except.mapError, bind, Except.bind, ↓reduceIte]
  refine ⟨_, computed, (getConsolidationChurnLimit_le_ceiling computed).trans ?_⟩
  unfold consolidationChurnCeiling exitChurnCeiling
  have one := Nat.div_le_self (max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    (effectiveBalanceSum state)) config.CHURN_LIMIT_QUOTIENT.toNat
  have two := Nat.div_le_self (max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    (effectiveBalanceSum state)) config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat
  omega

/-- A source with no exit is queued to consolidate, when the churn is above the least balance. -/
private theorem ExitRoom.queueConsolidation_exists_ok (gloas : .glamsterdam ≤ fork) {owed : Nat}
    -- The state has room for exits, with `owed` epochs left.
    (room : ExitRoom config state owed) {sourceIndex targetIndex : ValidatorIndex}
    -- The source is the validator at its index.
    {source : Validator} (found : state.validators.data[sourceIndex.toNat]? = some source)
    -- The source has no exit epoch.
    (stays : source.exitEpoch = FAR_FUTURE_EPOCH) {churn : Gwei}
    -- The churn of consolidations is `churn`.
    (churnOk : getConsolidationChurnLimit config state = .ok churn)
    -- The churn is above the least balance to activate.
    (above : preset.MIN_ACTIVATION_BALANCE < churn)
    -- The churn is at most the exit churn ceiling.
    (churnLe : churn.toNat ≤ exitChurnCeiling config state) :
    -- The source is queued to consolidate.
    ∃ after, queueConsolidation config state electra sourceIndex source targetIndex =
      .ok after := by
  obtain ⟨bound, first, queues, -, space⟩ := room.queue
  have queue := (queues electra).2
  have carried := room.carried electra
  have positive : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat :=
    UInt64.lt_iff_toNat_lt.mp room.increment
  have activation := UInt64.le_iff_toNat_le.mp room.activation
  have aboveNat := UInt64.lt_iff_toNat_lt.mp above
  have member := Array.mem_of_getElem? found
  -- The source still owes the epochs that its consolidation can take.
  have cost : source.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1 ≤
      exitCost preset state :=
    List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun validator : Validator =>
        validator.effectiveBalance.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat + 1)
      (List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr member, by simpa using stays⟩))
  have amountLe : source.effectiveBalance.toNat ≤ exitChurnCeiling config state := by
    have := effectiveBalance_le_effectiveBalanceSum member
    unfold exitChurnCeiling
    omega
  let firstEpoch := ((getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat).toUInt64
  have firstValue : firstEpoch.toNat =
      (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat := by
    change (_ % 2 ^ 64) = _
    exact Nat.mod_eq_of_lt (by omega)
  have shares := Nat.div_le_div_left (a := source.effectiveBalance.toNat)
    (show preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ churn.toNat by omega) positive
  obtain ⟨epoch, left, placed⟩ := placeInChurnQueue_exists_ok
    (earliestEpoch := state.earliestConsolidationEpoch electra) (firstEpoch := firstEpoch)
    (perEpochChurn := churn) (churnLeft := state.consolidationBalanceToConsume electra)
    (amount := source.effectiveBalance) (by omega) (by rw [UInt64.toNat_max]; omega) (by omega)
  have computed := computeConsolidationEpochAndUpdateChurn_eq_result
    { firstEpoch, firstEpochOk := computeActivationExitEpoch_ok_iff.mpr ⟨by omega, firstValue⟩,
      perEpochChurn := churn, perEpochChurnOk := churnOk, epoch, left, placed }
  have epochLe := consolidationChurn_bound room.activation first queue churnOk above
    computed
  change epoch.toNat ≤ _ at epochLe
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have delayed : epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 := by
    omega
  obtain ⟨pending, appended, -⟩ := appendWithinLimit_of_unlimited (Nat.not_lt_of_le gloas)
    (state.pendingConsolidations electra) (⟨sourceIndex, targetIndex⟩ : PendingConsolidation)
  unfold queueConsolidation
  simp only [computed, addChecked_of_lt delayed, liftAccessor, liftArith, Except.mapError, bind,
    Except.bind, BeaconState.setValidator, inside, ↓reduceDIte, BeaconState.putValidator,
    appended, pure, Except.pure]
  exact ⟨_, rfl⟩

/-- From Gloas a validator of the registry can switch to compounding.

Its excess balance joins the pending deposits, which have no limit. -/
private theorem switchToCompoundingValidator_exists_ok (gloas : .glamsterdam ≤ fork)
    (matched : BalancesMatch state) {index : ValidatorIndex}
    (inside : index.toNat < state.validators.data.size) :
    ∃ after, switchToCompoundingValidator state electra index = .ok after := by
  unfold BalancesMatch at matched
  have held : index.toNat < state.balances.data.size := by omega
  have found := getValidator_eq_ok_iff.mpr (Array.getElem?_eq_getElem inside)
  let switched := state.putValidator index.toNat inside
    { state.validators.data[index.toNat] with
      withdrawalCredentials := (state.validators.data[index.toNat]).withdrawalCredentials.set 0
        COMPOUNDING_WITHDRAWAL_PREFIX[0] }
  have written : state.setValidator index { state.validators.data[index.toNat] with
      withdrawalCredentials := (state.validators.data[index.toNat]).withdrawalCredentials.set 0
        COMPOUNDING_WITHDRAWAL_PREFIX[0] } = .ok switched := by
    simp only [BeaconState.setValidator, inside, ↓reduceDIte, switched]
  have insideAfter : index.toNat < switched.validators.data.size := by
    simpa [switched, BeaconState.putValidator] using inside
  have heldAfter : index.toNat < switched.balances.data.size := held
  have paid := getBalance_eq_ok_iff.mpr (Array.getElem?_eq_getElem heldAfter)
  have read := getValidator_eq_ok_iff.mpr (Array.getElem?_eq_getElem insideAfter)
  generalize switched.balances.data[index.toNat] = balance at paid
  generalize switched.validators.data[index.toNat] = validator at read
  obtain ⟨pending, appended, -⟩ := appendWithinLimit_of_unlimited (Nat.not_lt_of_le gloas)
    (switched.pendingDeposits electra) (⟨validator.pubkey, validator.withdrawalCredentials,
      balance - preset.MIN_ACTIVATION_BALANCE, excessDepositSignature fork, GENESIS_SLOT⟩ :
        PendingDeposit)
  simp only [switchToCompoundingValidator, found, written, bind, Except.bind]
  simp only [queueExcessActiveBalance, paid, read, appended, BeaconState.setBalance, heldAfter,
    ↓reduceDIte, bind, Except.bind, pure, Except.pure]
  split <;> exact ⟨_, rfl⟩

/-- A checked step that succeeds gives its value to the rest. -/
private theorem liftAccessor_bind {α β : Type} (value : α) (rest : α → Except TransitionError β) :
    (liftAccessor (.ok value) >>= rest) = rest value := rfl

/-- The checks of a consolidation request on its two validators succeed, and so its queueing. -/
private theorem consolidationQueued_exists_ok (gloas : .glamsterdam ≤ fork) {owed : Nat}
    -- The state has room for the requests, with `owed` epochs left.
    (room : ParentRequestsRoom config state owed) {sourceIndex targetIndex : ValidatorIndex}
    -- The source is the validator at its index.
    {source target : Validator} (found : state.validators.data[sourceIndex.toNat]? = some source)
    -- The target is the validator at its index.
    (targeted : state.validators.data[targetIndex.toNat]? = some target)
    -- The churn of consolidations is `churn`.
    {churn : Gwei} (churnOk : getConsolidationChurnLimit config state = .ok churn)
    -- The churn is above the least balance to activate.
    (above : preset.MIN_ACTIVATION_BALANCE < churn)
    -- The churn is at most the exit churn ceiling.
    (churnLe : churn.toNat ≤ exitChurnCeiling config state) :
    -- The checks on the two validators and the queueing succeed.
    ∃ after, (do
      if .izar ≤ fork then
        let consolidated ← liftAccessor (liftArith
          (addChecked (← liftAccessor (getBalance state sourceIndex))
            (← liftAccessor (getBalance state targetIndex))))
        let cap ← liftAccessor (liftArith
          (addChecked target.maxEffectiveBalance preset.EFFECTIVE_BALANCE_INCREMENT))
        if cap < consolidated then return state
      unless .izar ≤ fork || hasCompoundingWithdrawalCredential target do return state
      let epoch := getCurrentEpoch state
      unless isActiveValidatorAtFork fork source epoch &&
        isActiveValidatorAtFork fork target epoch do return state
      unless source.exitEpoch == FAR_FUTURE_EPOCH && target.exitEpoch == FAR_FUTURE_EPOCH do
        return state
      let eligible ←
        liftAccessor (liftArith (addChecked source.activationEpoch config.SHARD_COMMITTEE_PERIOD))
      if epoch < eligible then return state
      if 0 < (← liftAccessor (getPendingBalanceToWithdraw state electra sourceIndex)) then
        return state
      queueConsolidation config state electra sourceIndex source targetIndex :
        Except TransitionError (BeaconState preset fork)) = .ok after := by
  -- The last checks read the two validators and what waits for the source.
  have queued : ∃ after, (do
      let epoch := getCurrentEpoch state
      unless isActiveValidatorAtFork fork source epoch &&
        isActiveValidatorAtFork fork target epoch do return state
      unless source.exitEpoch == FAR_FUTURE_EPOCH && target.exitEpoch == FAR_FUTURE_EPOCH do
        return state
      let eligible ←
        liftAccessor (liftArith (addChecked source.activationEpoch config.SHARD_COMMITTEE_PERIOD))
      if epoch < eligible then return state
      if 0 < (← liftAccessor (getPendingBalanceToWithdraw state electra sourceIndex)) then
        return state
      queueConsolidation config state electra sourceIndex source targetIndex :
        Except TransitionError (BeaconState preset fork)) = .ok after := by
    obtain ⟨waits, waitsOk, -⟩ := room.pending (electra := electra) sourceIndex
    dsimp only
    split
    rotate_left
    · exact ⟨_, rfl⟩
    rename_i active
    split
    rotate_left
    · exact ⟨_, rfl⟩
    rename_i stays
    simp only [Bool.and_eq_true] at active
    simp only [Bool.and_eq_true, beq_iff_eq] at stays
    simp only [room.period active.1, waitsOk, liftAccessor, liftArith, Except.mapError, bind,
      Except.bind]
    split
    · exact ⟨_, rfl⟩
    split
    · exact ⟨_, rfl⟩
    exact room.exits.queueConsolidation_exists_ok gloas found stays.1 churnOk above churnLe
  by_cases izar : .izar ≤ fork
  rotate_left
  · -- Before Izar only the credentials of the target count.
    simp only [izar, decide_false, Bool.false_or, ↓reduceIte]
    split
    · exact queued
    · exact ⟨_, rfl⟩
  -- From Izar the two balances fit, and so does the cap of the target.
  have matched := room.matched
  unfold BalancesMatch at matched
  have doubled := room.doubled
  have sourceHeld : sourceIndex.toNat < state.balances.data.size := by
    rw [matched]
    exact (Array.getElem?_eq_some_iff.mp found).1
  have targetHeld : targetIndex.toNat < state.balances.data.size := by
    rw [matched]
    exact (Array.getElem?_eq_some_iff.mp targeted).1
  have sourceLe := balance_le_balanceSum state sourceHeld
  have targetLe := balance_le_balanceSum state targetHeld
  have stored := UInt64.le_iff_toNat_le.mp
    (room.storedBound izar _ (Array.mem_of_getElem? targeted))
  have both := addChecked_of_lt (show (state.balances.data[sourceIndex.toNat]).toNat +
    (state.balances.data[targetIndex.toNat]).toNat < 2 ^ 64 by omega)
  have cap := addChecked_of_lt
    (Nat.lt_of_le_of_lt (Nat.add_le_add_right stored _) room.capRoom)
  simp only [izar, getBalance_eq_ok_iff.mpr (Array.getElem?_eq_getElem sourceHeld),
    getBalance_eq_ok_iff.mpr (Array.getElem?_eq_getElem targetHeld), both, cap, liftArith,
    Except.mapError, liftAccessor_bind, decide_true, Bool.true_or, ↓reduceIte]
  split
  · exact ⟨_, rfl⟩
  exact queued

/-- **A consolidation request succeeds**, in a state with room for its sums. -/
theorem processConsolidationRequest_exists_ok (gloas : .glamsterdam ≤ fork) {owed : Nat}
    (room : ParentRequestsRoom config state owed)
    (request : ConsolidationRequest) :
    ∃ after, processConsolidationRequest config state electra request = .ok after := by
  obtain ⟨churn, churnOk, churnLe⟩ := room.exits.consolidationChurn gloas
  unfold processConsolidationRequest
  split
  · exact ⟨_, rfl⟩
  split
  · -- One key for source and target can only switch its validator to compounding.
    split
    · rename_i position _
      obtain ⟨indexOk, indexValue⟩ := room.index position
      simp only [indexOk, liftArith, Except.mapError, liftAccessor_bind]
      split
      · obtain ⟨after, switched⟩ := switchToCompoundingValidator_exists_ok (electra := electra)
          gloas room.matched (index := position.val.toUInt64)
          (by rw [indexValue]; exact position.isLt)
        exact ⟨after, by rw [switched]; rfl⟩
      · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  simp only [churnOk, liftAccessor_bind]
  split
  · exact ⟨_, rfl⟩
  rename_i above
  split
  rotate_left
  · exact ⟨_, rfl⟩
  rename_i sourcePosition _
  split
  rotate_left
  · exact ⟨_, rfl⟩
  rename_i targetPosition _
  obtain ⟨sourceOk, sourceValue⟩ := room.index sourcePosition
  obtain ⟨targetOk, targetValue⟩ := room.index targetPosition
  simp only [sourceOk, targetOk, liftArith, Except.mapError, liftAccessor_bind]
  split
  rotate_left
  · exact ⟨_, rfl⟩
  exact consolidationQueued_exists_ok gloas room
    (by rw [sourceValue]; exact Array.getElem?_eq_getElem sourcePosition.isLt)
    (by rw [targetValue]; exact Array.getElem?_eq_getElem targetPosition.isLt)
    churnOk (UInt64.not_le.mp above) churnLe

/-- Balances that do not rise have no larger sum. -/
theorem balanceSum_le_of_down (matched : BalancesMatch state) (matchedAfter : BalancesMatch after)
    (size : after.validators.data.size = state.validators.data.size)
    (down : ∀ index, BalanceDown index state after) : balanceSum after ≤ balanceSum state := by
  unfold BalancesMatch at matched matchedAfter
  unfold balanceSum
  refine List.Forall₂.sum_le_sum (List.forall₂_iff_get.mpr ⟨by simp; omega, fun i lt lt' => ?_⟩)
  simp only [List.length_map, Array.length_toList] at lt lt'
  obtain ⟨later, found, le⟩ := down i _ (Array.getElem?_eq_getElem lt')
  rw [Array.getElem?_eq_getElem lt, Option.some.injEq] at found
  simp only [List.get_eq_getElem, List.getElem_map, Array.getElem_toList, found]
  exact UInt64.le_iff_toNat_le.mp le

/-- An accepted consolidation request keeps the room. -/
private theorem ParentRequestsRoom.consolidated {owed : Nat} {request : ConsolidationRequest}
    (room : ParentRequestsRoom config state owed)
    (ok : processConsolidationRequest config state electra request = .ok after) :
    ParentRequestsRoom config after owed := by
  have size := (sameSizes_processConsolidationRequest ok).1
  have effective := effectiveKept_consolidationRequest ok
  have frame := (frame_processConsolidationRequest ok).toFrame
  -- A switch to compounding lowers one balance, and no request writes the partial withdrawals.
  have partials : after.pendingPartialWithdrawals = state.pendingPartialWithdrawals := by
    rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ | ⟨_, _, _, _, _, queued⟩
    · rfl
    · obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps switched
      obtain ⟨_, written⟩ := setValidator_ok run.switchedOk
      obtain ⟨_, queued⟩ := queueExcessActiveBalance_writes run.queuedOk
      show run.queued.pendingPartialWithdrawals = _
      rw [queued, written]
      rfl
    · obtain ⟨run, rfl⟩ := queueConsolidation_steps queued
      obtain ⟨_, written⟩ := setValidator_ok run.writtenOk
      show run.written.pendingPartialWithdrawals = _
      rw [written]
      rfl
  have matched := frame.balancesMatch room.matched
  have summed := balanceSum_le_of_down room.matched matched size
    (down_processConsolidationRequest ok)
  have balances := room.balances
  have doubled := room.doubled
  have ceiling : exitChurnCeiling config after = exitChurnCeiling config state := by
    simp only [exitChurnCeiling, effectiveBalanceSum_eq_of_effectiveKept size effective]
  exact ⟨ExitRoom.of_moves (cost := 0) (by simpa using room.exits)
      (fun _ => moves_consolidationRequest room.exits.rates ok) size effective
      (setsSame_processConsolidationRequest ok).setsKept frame.slot,
    matched, by simpa only [getCurrentEpoch, frame.slot] using room.served,
    by simpa only [queuedPartialSum, partials] using room.partials,
    by omega, by omega, fun izar =>
      (StoredBound.keeps_processConsolidationRequest ok).bounded (room.storedBound izar),
    room.capRoom⟩

/-- **The consolidation requests of a parent payload succeed**, in a state with room for them. -/
theorem foldlM_processConsolidationRequest_exists_ok (gloas : .glamsterdam ≤ fork) {owed : Nat}
    {requests : List ConsolidationRequest} (room : ParentRequestsRoom config state owed) :
    ∃ after, requests.foldlM (processConsolidationRequest config · electra ·) state =
      .ok after ∧ ParentRequestsRoom config after owed := by
  induction requests generalizing state with
  | nil => exact ⟨state, rfl, room⟩
  | cons first rest ih =>
    obtain ⟨middle, firstOk⟩ :=
      processConsolidationRequest_exists_ok (electra := electra) gloas room first
    obtain ⟨after, restOk, roomed⟩ := ih (room.consolidated firstOk)
    exact ⟨after, by simp only [List.foldlM_cons, firstOk, bind, Except.bind]; exact restOk,
      roomed⟩

/-- The deposit requests of a parent payload keep the room. -/
theorem ParentRequestsRoom.foldlM_processDepositRequest {owed : Nat}
    {requests : List DepositRequest}
    (room : ParentRequestsRoom config state owed)
    (ok : requests.foldlM (processDepositRequest · electra ·) state = .ok after) :
    ParentRequestsRoom config after owed :=
  foldlM_ok_invariant (fun s : BeaconState preset fork => ParentRequestsRoom config s owed)
    (fun _ _ _ before ok => by
      obtain ⟨_, _, rfl⟩ := processDepositRequest_fields ok
      exact ⟨⟨before.exits.exitQuotient, before.exits.consolidationQuotient,
        before.exits.increment, before.exits.minimum, before.exits.maximum,
        before.exits.activation, before.exits.delay, before.exits.within, before.exits.inRange,
        before.exits.held, before.exits.carried, before.exits.queue⟩, before.matched,
        before.served, before.partials, before.balances, before.doubled, before.storedBound,
        before.capRoom⟩) room ok

/-- The payment of the parent keeps the room, since it writes only what the builders are owed. -/
private theorem ParentRequestsRoom.settled (gloas : .glamsterdam ≤ fork) {owed : Nat}
    (room : ParentRequestsRoom config state owed)
    (ok : settleParentPayment state gloas = .ok after) :
    ParentRequestsRoom config after owed := by
  rw [settleParentPayment_eq ok]
  exact ⟨⟨room.exits.exitQuotient, room.exits.consolidationQuotient, room.exits.increment,
    room.exits.minimum, room.exits.maximum, room.exits.activation, room.exits.delay,
    room.exits.within, room.exits.inRange, room.exits.held, room.exits.carried,
    room.exits.queue⟩, room.matched, room.served, room.partials, room.balances, room.doubled,
    room.storedBound, room.capRoom⟩

/-! ## All the validator requests of a parent payload -/

/-- The cost of the withdrawal requests of a body is that of its parent payload. -/
private theorem partialExitCost_eq (gloas : .glamsterdam ≤ fork) (cap : Nat)
    (body : BeaconBlockBody preset fork) :
    partialExitCost preset cap body =
      ((body.parentExecutionRequests gloas).withdrawals.data.toList.map
        (withdrawalRequestCost preset cap)).sum := by
  simp only [partialExitCost, blockWithdrawalRequests, gloas, ↓reduceDIte]
  rfl

/-- **The validator requests of a parent payload succeed**, in a state with room before it.

They ask nothing of the block, since a request that fails a condition changes nothing. -/
theorem parentRequestsPass_of_room (gloas : .glamsterdam ≤ fork)
    {body : BeaconBlockBody preset fork} {owed cap : Nat}
    -- The cap is at least the sum of the balances before the block.
    (capped : balanceSum state ≤ cap)
    -- The room covers the epochs that the withdrawal requests can take.
    (room : ParentRequestsRoom config state (partialExitCost preset cap body + owed)) :
    ParentRequestsPass config state gloas body := by
  intro settled deposited settledOk depositedOk
  rw [partialExitCost_eq gloas] at room
  have balances : balanceSum deposited = balanceSum state :=
    (depositRequests_balanceSum depositedOk).trans
      (by rw [settleParentPayment_eq settledOk]; rfl)
  obtain ⟨withdrawn, withdrawnOk, roomed⟩ := foldlM_processWithdrawalRequest_exists_ok gloas
    (balances ▸ capped) ((room.settled gloas settledOk).foldlM_processDepositRequest depositedOk)
  obtain ⟨consolidated, consolidatedOk, -⟩ := foldlM_processConsolidationRequest_exists_ok gloas
    (requests := (body.parentExecutionRequests gloas).consolidations.data.toList) roomed
  exact ⟨withdrawn, withdrawnOk, consolidated, consolidatedOk⟩

/-- The validator requests of a parent payload keep the room, less the epochs they can take. -/
theorem ParentRequestsRoom.requested (gloas : .glamsterdam ≤ fork)
    {body : BeaconBlockBody preset fork} {owed cap : Nat}
    {settled deposited withdrawn consolidated : BeaconState preset fork}
    -- The cap is at least the sum of the balances.
    (capped : balanceSum state ≤ cap)
    -- The state has room for the requests, with the epochs they can take and `owed` more.
    (room : ParentRequestsRoom config state (partialExitCost preset cap body + owed))
    -- Settling the parent payment gives `settled`.
    (settledOk : settleParentPayment state gloas = .ok settled)
    -- The deposit requests take `settled` to `deposited`.
    (depositedOk : (body.parentExecutionRequests gloas).appliedDeposits.toList.foldlM
      (processDepositRequest · electra ·) settled = .ok deposited)
    -- The withdrawal requests take `deposited` to `withdrawn`.
    (withdrawnOk : (body.parentExecutionRequests gloas).withdrawals.data.toList.foldlM
      (processWithdrawalRequest config · electra ·) deposited = .ok withdrawn)
    -- The consolidation requests take `withdrawn` to `consolidated`.
    (consolidatedOk :
      (body.parentExecutionRequests gloas).consolidations.data.toList.foldlM
        (processConsolidationRequest config · electra ·) withdrawn = .ok consolidated) :
    -- The state `consolidated` keeps the room for `owed` epochs.
    ParentRequestsRoom config consolidated owed := by
  rw [partialExitCost_eq gloas] at room
  have balances : balanceSum deposited = balanceSum state :=
    (depositRequests_balanceSum depositedOk).trans
      (by rw [settleParentPayment_eq settledOk]; rfl)
  obtain ⟨_, againWithdrawn, roomed⟩ := foldlM_processWithdrawalRequest_exists_ok gloas
    (balances ▸ capped) ((room.settled gloas settledOk).foldlM_processDepositRequest depositedOk)
  obtain rfl := Except.ok.inj (withdrawnOk.symm.trans againWithdrawn)
  obtain ⟨_, againConsolidated, kept⟩ := foldlM_processConsolidationRequest_exists_ok gloas
    (requests := (body.parentExecutionRequests gloas).consolidations.data.toList) roomed
  obtain rfl := Except.ok.inj (consolidatedOk.symm.trans againConsolidated)
  exact kept

end EthLib.Consensus
