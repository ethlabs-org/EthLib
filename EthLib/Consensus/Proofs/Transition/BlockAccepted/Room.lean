module

public import EthLib.Consensus.Proofs.Transition.Totality.ExitsBlock
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
public import EthLib.Consensus.Proofs.Transition.Totality.SlashedBlock
public import EthLib.Consensus.Proofs.Transition.Totality.SlashValidator
-- The proofs use the private steps `Moves`, with `moves_slash` and the two kinds of request.
import all EthLib.Consensus.Proofs.Transition.Totality.ExitsBlock
-- The proofs use the private `unslashedAt_le` and `slashedBalanceSum_slash`.
import all EthLib.Consensus.Proofs.Transition.Totality.SlashedBlock
-- The proofs use the private `rise_slashValidator`.
import all EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock
import EthLib.Consensus.Proofs.Transition.Totality.PotentialSteps
import EthLib.Consensus.Proofs.Transition.RunAttestingSets
-- The proofs use the private `setsSame_slashValidator`.
import all EthLib.Consensus.Proofs.Transition.SetsKeptBlock

/-!
# Proofs: the room that exits and slashings of a block need, and keep

An exit moves the end of the exit queue by at most the cost that its validator then stops owing.

A slashing moves the effective balance of its validator to the slashed balances.

It pays the proposer at most that balance.

So the room covers any number of exits and slashings, with no count of those still to come.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- The room for exits in a state from Gloas, with `owed` epochs left for later requests. -/
structure ExitRoom (config : Config) (state : BeaconState preset fork) (owed : Nat) : Prop where
  /-- The churn quotient of exits is not zero. -/
  exitQuotient : config.CHURN_LIMIT_QUOTIENT_GLOAS ≠ 0
  /-- So is that of consolidations. -/
  consolidationQuotient : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0
  /-- The increment is positive. -/
  increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT
  /-- It is at most the least churn. -/
  minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
  /-- It is at most the largest churn before Gloas. -/
  maximum : preset.EFFECTIVE_BALANCE_INCREMENT ≤
    config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT
  /-- It is at most the least balance to activate. -/
  activation : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE
  /-- The withdrawal delay is positive. -/
  delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  /-- The registry is within its limit. -/
  within : state.RegistryWithinLimit
  /-- The members of each attesting set are in the registry. -/
  inRange : AttestingSetsInRange state
  /-- The attesting set of the current epoch is held. -/
  held : AttestingSetHeld state (getCurrentEpoch state)
  /-- The churn left for exits, or one churn if that is larger, fits with three churns more. -/
  carried : ∀ electra : .pectra ≤ fork,
    max (state.exitBalanceToConsume electra).toNat (exitChurnCeiling config state) +
      3 * exitChurnCeiling config state < 2 ^ 64
  /-- One bound covers the first epoch of a new exit, both queue ends and each exit epoch.

  The cost of the exits not yet started and the epochs owed fit above it. -/
  queue : ∃ bound, (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ bound ∧
    (∀ electra : .pectra ≤ fork, (state.earliestExitEpoch electra).toNat ≤ bound ∧
      (state.earliestConsolidationEpoch electra).toNat ≤ bound) ∧ ExitsBelow state bound ∧
    bound + exitCost preset state + owed + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64 - 1

/-- The effective balances of a state with room for exits sum below `2^64`. -/
theorem ExitRoom.summed {state : BeaconState preset fork} {owed : Nat}
    (room : ExitRoom config state owed) (gloas : .glamsterdam ≤ fork) :
    effectiveBalanceSum state < 2 ^ 64 := by
  have := room.carried (Nat.le_trans (by decide) gloas)
  unfold exitChurnCeiling at this
  omega

/-- Starting the exit of a validator of the registry succeeds in a state with room. -/
theorem ExitRoom.initiateValidatorExit_exists_ok {state : BeaconState preset fork} {owed : Nat}
    (room : ExitRoom config state owed) (gloas : .glamsterdam ≤ fork) {index : ValidatorIndex}
    (inside : index.toNat < state.validators.data.size) :
    ∃ after, initiateValidatorExit config state index = .ok after := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) gloas
  obtain ⟨bound, first, queues, exits, fits⟩ := room.queue
  have carried := room.carried electra
  have queue := (queues electra).1
  exact initiateValidatorExit_total_of_electra electra
    (by rw [ite_eq_left gloas]; exact room.exitQuotient)
    room.within (room.summed gloas) room.increment room.minimum room.maximum inside first
    queue exits
    (by omega) room.inRange room.held (by omega)

/-- A step that keeps the bounds on the exits keeps the room, less the epochs it spends. -/
private theorem ExitRoom.of_moves {state after : BeaconState preset fork} {cost owed : Nat}
    (room : ExitRoom config state (cost + owed))
    (moves : ∀ ceiling, Moves config state ceiling cost state after)
    (size : after.validators.data.size = state.validators.data.size)
    (effective : EffectiveKept state after) (sets : SetsKept state after)
    (slot : after.slot = state.slot) : ExitRoom config after owed := by
  obtain ⟨bound, first, queues, exits, fits⟩ := room.queue
  obtain ⟨reached, final⟩ := moves bound bound 0
    (Holds.initial first exits queues)
  have sum := effectiveBalanceSum_eq_of_effectiveKept size effective
  have ceiling : exitChurnCeiling config after = exitChurnCeiling config state := by
    simp only [exitChurnCeiling, sum]
  have epoch : getCurrentEpoch after = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  have joined : exitCostFrom preset after state.validators.data.size = 0 := by
    unfold exitCostFrom
    rw [List.drop_eq_nil_of_le (by simp [size])]
    rfl
  have potential := final.potential
  refine ⟨room.exitQuotient, room.consolidationQuotient, room.increment, room.minimum, room.maximum,
    room.activation, room.delay, ?_, room.inRange.of_kept sets (Nat.le_of_eq size.symm), ?_, ?_,
    reached, final.opens,
    fun electra => ⟨final.exitQueue electra, final.consolidationQueue electra⟩,
    fun validator member finite =>
      final.exits _ (List.mem_map_of_mem (Array.mem_toList_iff.mpr member)) finite, by omega⟩
  · unfold BeaconState.RegistryWithinLimit
    rw [size]
    exact room.within
  · intro pq
    rw [epoch, sets.getAttestingSet_eq]
    exact room.held pq
  · intro electra
    have churn := final.churn electra
    have carried := room.carried electra
    rw [ceiling] at churn ⊢
    omega

/-- The parameters of the room are those that the steps of a block read. -/
private theorem ExitRoom.rates {state : BeaconState preset fork} {owed : Nat}
    (room : ExitRoom config state owed) : Rates preset config :=
  ⟨room.increment, room.minimum, room.maximum, room.activation, room.delay⟩

/-- The room for slashings in a state from Gloas.

A slashing removes its validator from the balances not yet slashed, so slashings keep the room. -/
structure SlashingRoom (config : Config) (state : BeaconState preset fork) : Prop where
  /-- Each exit succeeds. -/
  exits : ExitRoom config state 0
  /-- Each validator has a balance. -/
  matched : BalancesMatch state
  /-- The epoch has room for the slashings vector. -/
  window : (getCurrentEpoch state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat < 2 ^ 64
  /-- The slashings vector has a nonzero length. -/
  vector : preset.EPOCHS_PER_SLASHINGS_VECTOR ≠ 0
  /-- The quotient of the first penalty is not zero. -/
  penalty : (parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT ≠ 0
  /-- The whistleblower quotient is at least the weight of the proposer. -/
  reward : PROPOSER_WEIGHT.toNat ≤ (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat
  /-- The slashed balances fit with every effective balance not yet slashed. -/
  slashed : slashedBalanceSum state + unslashedBalanceSum state state.validators.data.size < 2 ^ 64
  /-- So do the balances. -/
  balances : balanceSum state + unslashedBalanceSum state state.validators.data.size < 2 ^ 64
  /-- The proposer of the slot is a validator of the registry. -/
  proposer : ∃ index, getBeaconProposerIndex state = .ok index ∧
    index.toNat < state.validators.data.size

/-- Slashing a validator changes no other validator, and keeps the queue of pending deposits. -/
theorem slashValidator_others {fork : Fork} {state after : BeaconState preset fork}
    {index : ValidatorIndex} {whistleblower : Option ValidatorIndex}
    (ok : slashValidator config state index whistleblower = .ok after) :
    after.pendingDeposits = state.pendingDeposits ∧
      ∀ other, other ≠ index.toNat →
        after.validators.data[other]? = state.validators.data[other]? := by
  obtain ⟨run, done⟩ := slashValidator_ok ok
  obtain ⟨-, -, pending, -, others, -, -⟩ := initiateValidatorExit_facts run.exitedOk 0
  obtain ⟨inside, marked⟩ := setValidator_ok run.markedOk
  have lowered := decreaseBalance_potential run.loweredOk 0
  have raised := increaseBalance_potential run.raisedOk 0
  have last := increaseBalance_potential run.whistleblowerPaidOk 0
  rw [done, run.result_writes]
  refine ⟨?_, fun other apart => ?_⟩
  · show run.whistleblowerPaid.pendingDeposits = _
    rw [last.2.2.1, raised.2.2.1, lowered.2.2.1]
    show run.marked.pendingDeposits = _
    rw [marked]
    exact pending
  · show run.whistleblowerPaid.validators.data[other]? = _
    rw [last.1, raised.1, lowered.1]
    show run.marked.validators.data[other]? = _
    rw [marked, ← others other apart]
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
    exact Array.getElem?_set_ne inside (Ne.symm apart)

/-- The effective balance of a validator not yet slashed is among those not yet slashed. -/
private theorem effectiveBalance_le_unslashed {state : BeaconState preset fork}
    {index : ValidatorIndex} {validator : Validator}
    (found : getValidator state index = .ok validator) (fresh : validator.slashed = false) :
    validator.effectiveBalance.toNat ≤
      unslashedBalanceSum state state.validators.data.size := by
  have read := getValidator_eq_ok_iff.mp found
  have inside := (Array.getElem?_eq_some_iff.mp read).1
  refine List.le_sum_of_mem (List.mem_map.mpr ⟨index.toNat, List.mem_range.mpr inside, ?_⟩)
  simp [read, fresh]

/-- Slashing a validator that is not yet slashed succeeds in a state with room. -/
theorem SlashingRoom.slashValidator_exists_ok {state : BeaconState preset fork}
    (room : SlashingRoom config state) (gloas : .glamsterdam ≤ fork) {index : ValidatorIndex}
    {validator : Validator} (found : getValidator state index = .ok validator)
    (fresh : validator.slashed = false) :
    ∃ after, slashValidator config state index = .ok after := by
  have inside := (Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp found)).1
  have counted := effectiveBalance_le_unslashed found fresh
  have slashed := room.slashed
  have balances := room.balances
  obtain ⟨proposer, proposerOk, proposerInside⟩ := room.proposer
  have matched := room.matched
  unfold BalancesMatch at matched
  have proposerHeld : proposer.toNat < state.balances.data.size := by omega
  have held : index.toNat < state.balances.data.size := by omega
  -- From Gloas the share of the proposer divides by no quotient of its own.
  have divisors : preset.SlashingDivisorsPositive fork :=
    ⟨room.penalty, fun zero => absurd room.reward (by rw [zero]; decide),
      fun early => absurd gloas (Nat.not_le.mpr (Nat.lt_trans early (by decide)))⟩
  refine slashValidator_total_of_room divisors found
    ⟨room.exits.initiateValidatorExit_exists_ok gloas inside, room.window, room.vector, ?_,
      fun _ => ?_, ⟨proposer, _, proposerOk,
        getBalance_eq_ok_iff.mpr (Array.getElem?_eq_getElem proposerHeld),
        ?_⟩, _, getBalance_eq_ok_iff.mpr (Array.getElem?_eq_getElem held)⟩
  · intro amount read
    have entry : amount.toNat ≤ slashedBalanceSum state := by
      unfold readCircular at read
      split at read
      · cases read
      · cases read
        exact List.le_sum_of_mem (List.mem_map_of_mem (Vector.mem_toList_iff.mpr
          (Vector.getElem_mem _)))
    omega
  · rw [UInt64.toNat_div]
    have := Nat.div_mul_le_self validator.effectiveBalance.toNat
      (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat
    have := Nat.mul_le_mul_left (validator.effectiveBalance.toNat /
      (parameters preset fork).WHISTLEBLOWER_REWARD_QUOTIENT.toNat) room.reward
    omega
  · have := balance_le_balanceSum state proposerHeld
    omega

/-- Slashing a validator that is not yet slashed keeps the room. -/
theorem SlashingRoom.slashValidator {state after : BeaconState preset fork}
    (room : SlashingRoom config state) {index : ValidatorIndex} {validator : Validator}
    (found : getValidator state index = .ok validator) (fresh : validator.slashed = false)
    (ok : slashValidator config state index = .ok after) : SlashingRoom config after := by
  have read := getValidator_eq_ok_iff.mp found
  have inside := (Array.getElem?_eq_some_iff.mp read).1
  have size := (sameSizes_slashValidator ok).1
  have effective := effectiveKept_slash ok
  have frame := (frame_slashValidator ok).toFrame
  have pending := (slashValidator_others ok).1
  have raised := slashedBalanceSum_slash ok
  have supplied := (rise_slashValidator ok).2
  have flagged := (slashValidator_slashedFlag ok).1
  -- The slashed validator leaves the balances not yet slashed, and no other one joins them.
  have dropped : unslashedBalanceSum after state.validators.data.size +
      validator.effectiveBalance.toNat ≤
        unslashedBalanceSum state state.validators.data.size := by
    simp only [slashedFlag, getValidator_eq_getValidatorAt, Except.map] at flagged
    rw [unslashedBalanceSum_eq, unslashedBalanceSum_eq]
    refine (Nat.add_comm _ _).trans_le (Nat.le_trans (add_sum_map_range_le (c := 0) inside ?_
      fun j below _ => unslashedAt_le effective frame below) (Nat.le_of_eq (Nat.zero_add _)))
    rw [Nat.zero_add, Nat.add_comm]
    split at flagged <;> simp_all [unslashedAt, getValidatorAt_eq_ok_iff]
  simp only [effectiveAt, read, Option.map_some, Option.getD_some] at raised
  have paid := Nat.div_le_self (slashedBalanceSum after - slashedBalanceSum state)
    (quotient preset fork)
  have deposits : pendingDepositSum after = pendingDepositSum state := by
    simp only [pendingDepositSum, pending]
  unfold supply at supplied
  have slashed := room.slashed
  have balances := room.balances
  obtain ⟨proposer, proposerOk, proposerInside⟩ := room.proposer
  refine ⟨ExitRoom.of_moves (cost := 0) (by simpa using room.exits)
      (fun _ => moves_slash room.exits.rates ok) size effective ?_ frame.slot,
    frame.balancesMatch room.matched, ?_, room.vector, room.penalty, room.reward,
    ?_, ?_, proposer, ?_, ?_⟩
  · exact (setsSame_slashValidator ok).setsKept
  · simpa only [getCurrentEpoch, frame.slot] using room.window
  · rw [size]
    omega
  · rw [size]
    omega
  · rw [getBeaconProposerIndex_of_kept (stepKeeps_slashValidator ok)
      (payloadInputs_slashValidator ok) effective]
    exact proposerOk
  · rw [size]
    exact proposerInside

end EthLib.Consensus
