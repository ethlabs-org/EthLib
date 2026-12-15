module

public import EthLib.Consensus.Proofs.Transition.Totality.CandidateDraws
public import EthLib.Consensus.Proofs.Transition.Totality.ChainBlock
public import EthLib.Consensus.Proofs.Transition.Totality.OrbitScaleRun

/-!
# Proofs: the epoch transition of a run succeeds from PQ

From PQ an epoch reads more than the bounds that hold at every fork.

A run proves all of it but three things:

- the supply premise `PqSupplyFits` and its room;
  - the slack issuance and the smaller orbit bound fit the issuance plus an allowance;
- the horizon of the scores, a condition of the run;
- the availability premises `PqDrawsAvailable`:
  - the proposer draw has a candidate;
  - each slot it draws has a committee member.

The rest comes from the run:

- each flag's numerator fits under the seat bound (`PqFlagNumeratorFits.of_seats`);
- the cap and the load bound the base reward, the candidate count and the scale (`pqHead_of_state`);
- three caps and one exit churn ceiling fit in 64 bits (`movedRoom_of_supply`);
- the ring, the sets and their sizes, which the run keeps.

`processEpoch_exists_ok_of_run` is the epoch of a run.

`PqEpochsOpen.of_run` gives the open inputs of a chain from the same premises.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-! ## The supply premise -/

/-- From PQ, the supply premise of an epoch, at the orbit scale `scale`.

It is `PqIssuanceFits` at the epoch's own reads:

- the candidate count of the previous set;
- the base reward of a validator at the Electra cap, at the reward per increment of the curve.

The slack issuance and the smaller orbit bound then fit the budget's issuance plus `extra`. -/
def PqSupplyFits (config : Config) (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (budget extra scale : Nat) : Prop :=
  ∀ (previous : AttestingSet preset) (total per : Gwei),
    getAttestingSet state pq (getPreviousEpoch state) = .ok previous →
    getBaseRewardTotal config state = .ok total →
    getBaseRewardPerIncrement preset total = .ok per →
    PqIssuanceFits config state pq budget extra scale previous.orbitCandidateCount.toNat
      (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        per.toNat)

/-! ## The head of the epoch -/

/-- The load bounds the registry, so the orbit scale covers each orbit's candidates. -/
theorem RunStart.le_orbitScale_mul (start : RunStart) (seats : 0 < config.ORBIT_SIZE.toNat)
    {size : Nat} (le : size ≤ start.load) :
    size ≤ start.orbitScale config * config.ORBIT_SIZE.toNat := by
  have below := Nat.lt_div_mul_add (a := start.load + config.ORBIT_SIZE.toNat - 1) seats
  have raised := Nat.mul_le_mul_right config.ORBIT_SIZE.toNat
    (le_max_right 1 ((start.load + config.ORBIT_SIZE.toNat - 1) / config.ORBIT_SIZE.toNat))
  unfold RunStart.orbitScale
  omega

/-- From PQ, the facts that the rewards read at the state after the scores, from the run.

- The orbit's candidates are the previous set's count.
- Each base reward is at most that of a validator at the Electra cap.
- The orbit scale of the run covers the previous set (`OrbitSizes.orbitScaleFitAt`).
- The active stake, floored at one increment, fits 64 bits.

The justification and the score updates keep every read of these. -/
theorem pqHead_of_state (pq : .pq ≤ fork) {state : BeaconState preset fork} {start : RunStart}
    {budget : Nat} (budgetLt : budget < 2 ^ 64)
    (summed : effectiveBalanceSum state ≤ budget) (sets : AttestingSetsWellFormed state)
    (sizes : OrbitSizes config state)
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)
    (loaded : state.validators.data.size ≤ start.load)
    (orbitLoad : 0 < config.ORBIT_SIZE.toNat ∧ start.load < 2 ^ 26)
    (weighted :
      preset.baseRewardCeiling preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat * 26 < 2 ^ 38 * 64)
    {previous : AttestingSet preset} {total per : Gwei}
    (previousOk : getAttestingSet state pq (getPreviousEpoch state) = .ok previous)
    (totalOk : getBaseRewardTotal config state = .ok total)
    (perLe : per.toNat ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
      preset.BASE_REWARD_FACTOR.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt)
    (perOk : getBaseRewardPerIncrement preset total = .ok per) :
    ∀ scored, EpochTrace (EpochStage.action config checks) [.justification, .inactivity]
      state scored →
    OrbitHeadFit config scored pq previous.orbitCandidateCount.toNat
        (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
          per.toNat) ∧
      OrbitScaleFit scored pq (start.orbitScale config) ∧ BaseRewardRoom scored := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  -- A base reward at the cap fits 64 bits.
  --
  -- The reward of an increment is at most its value at a total of one increment.
  have fits : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat /
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * per.toNat < 2 ^ 64 := by
    have ceiling := Nat.mul_le_mul_left
      (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) perLe
    unfold Preset.baseRewardCeiling at weighted
    omega
  -- The active stake is at most the effective balances, within the budget.
  have room : BaseRewardRoom state := by
    unfold BaseRewardRoom
    have stake := stakeEffectiveSum_le (state := state) (getCurrentEpoch state)
    have increment := preset.EFFECTIVE_BALANCE_INCREMENT.toNat_lt
    omega
  intro scored trace
  cases trace
  rename_i justified justOk rest
  cases rest
  rename_i inactive inactiveOk tail
  cases tail
  have frame1 := processJustificationAndFinalization_eq justOk
  simp only [EpochStage.action, altair, ↓reduceDIte] at inactiveOk
  have frame2 := processInactivityUpdates_frame inactiveOk
  rw [frame2, frame1]
  refine ⟨⟨⟨sets.nodup, sets.inRange, sets.active, sets.tagged⟩, ?_, ?_⟩, ?_, room⟩
  · intro set again
    obtain rfl := Except.ok.inj (previousOk.symm.trans again)
    exact Nat.le_refl _
  · intro baseTotal base index inside based computed
    obtain rfl := Except.ok.inj (totalOk.symm.trans based)
    obtain ⟨b, ok, le⟩ := getBaseReward_le_mul (state := state)
      (cap := preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) altair perOk fits
      (Array.getElem?_eq_getElem inside) (capped _ (Array.getElem_mem inside))
    obtain rfl := Except.ok.inj (ok.symm.trans computed)
    exact le
  · exact sizes.orbitScaleFitAt pq _ (Nat.lt_of_le_of_lt loaded orbitLoad.2)
      (start.le_orbitScale_mul orbitLoad.1 loaded)

/-! ## The room before the attesting-set update -/

open EpochStage EpochTrace in
/-- Before the attesting-set update, three Electra caps and one exit churn ceiling fit 64 bits.

The supply after the rewards must be below `2^63`.

No stage from the rewards to the effective balances raises it.

The hysteresis then keeps the effective balances within `Q / (Q - D)` times it. -/
theorem movedRoom_of_supply {state moved : BeaconState preset fork} (invariant : Invariant state)
    (aligned : MaxEffectiveBalancesAligned preset)
    (hysteresis :
      preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat < preset.HYSTERESIS_QUOTIENT.toNat)
    (roomy : 3 * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
      config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat +
      2 ^ 63 * preset.HYSTERESIS_QUOTIENT.toNat /
        (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) +
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64)
    (funded : ∀ rewarded, EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state rewarded → balanceSum rewarded + pendingDepositSum rewarded < 2 ^ 63)
    (computed : run (action config checks) (readyStages ++ [.syncCommittees, .proposerLookahead])
      state = .ok moved) :
    3 * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat + exitChurnCeiling config moved < 2 ^ 64 := by
  have trace := run_ok_iff.mp computed
  obtain ⟨before, updated, head, update, tail⟩ := cut.mp (show EpochTrace _
    (stagesBefore .effectiveBalances ++ .effectiveBalances :: [.slashingsReset, .randaoReset,
      .history, .participation, .syncCommittees, .proposerLookahead]) state moved from trace)
  have ratio := effectiveBalanceSum_le_of_stages invariant aligned head update
  obtain ⟨rewarded, paid, throughPayments⟩ := append_iff.mp (show EpochTrace _
    ([.justification, .inactivity, .rewards] ++ stagesBetween .rewards .effectiveBalances) state
      before from head)
  have lowered := throughPayments.transport
    (fun s t => balanceSum t + pendingDepositSum t ≤ balanceSum s + pendingDepositSum s)
    (fun _ => Nat.le_refl _) (fun one two => two.trans one)
    (fun _ mem _ _ ok => supply_le_of_mem_stagesBetween mem ok)
  have issued := funded _ paid
  have updatedLe := supply_le_of_action (by simp) update
  have kept := EpochTrace.records (by decide) tail
  have same : effectiveBalanceSum moved = effectiveBalanceSum updated := by
    unfold effectiveBalanceSum; rw [kept.1]
  -- The effective balances are at most `Q / (Q - D)` times balances below `2^63`.
  have positive : 0 < preset.HYSTERESIS_QUOTIENT.toNat -
      preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat := by omega
  have balances : balanceSum updated < 2 ^ 63 := by omega
  have scaled : effectiveBalanceSum updated *
      (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) ≤
      2 ^ 63 * preset.HYSTERESIS_QUOTIENT.toNat :=
    ratio.trans (Nat.mul_le_mul_right _ balances.le)
  have bounded := (Nat.le_div_iff_mul_le positive).mpr scaled
  unfold exitChurnCeiling
  omega

/-! ## The epoch of a run -/

/-- The supply after the rewards of a PQ epoch rises by at most the issuance and `extra`.

It reads the supply premise at the run's orbit scale, and the head facts that the run proves. -/
private theorem rewardedSupply_le (pq : .pq ≤ fork) {state rewarded : BeaconState preset fork}
    {budget extra scale : Nat} (within : state.RegistryWithinLimit)
    (positive : preset.DivisorsPositive)
    (perIncrement :
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (summedLt : effectiveBalanceSum state < 2 ^ 64)
    (budgeted : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) ≤ budget)
    (shaped : Shaped state) (sets : AttestingSetsWellFormed state)
    (ring : RingHolds state (getCurrentEpoch state).toNat)
    {previous : AttestingSet preset} {per : Gwei}
    (fits : PqIssuanceFits config state pq budget extra scale previous.orbitCandidateCount.toNat
      (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        per.toNat))
    (head : ∀ scored, EpochTrace (EpochStage.action config checks) [.justification, .inactivity]
        state scored →
      OrbitHeadFit config scored pq previous.orbitCandidateCount.toNat
          (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
            per.toNat) ∧
        OrbitScaleFit scored pq scale ∧ BaseRewardRoom scored)
    (trace : EpochTrace (EpochStage.action config checks) [.justification, .inactivity, .rewards]
      state rewarded) :
    balanceSum rewarded + pendingDepositSum rewarded ≤
      balanceSum state + pendingDepositSum state + preset.epochIssuanceBeforeAltair budget +
        extra :=
  measure_le_of_head_pq deltasRaise_supply readsSupply_supply pq within (increment_pos positive)
    perIncrement summedLt budgeted shaped.participationMatches sets.inRange ring fits
    (fun scored scoredTrace => ⟨(head scored scoredTrace).1,
      fun set read => ((head scored scoredTrace).2.1 set read).2.2⟩) trace

/-- From PQ, the inputs of the epoch of a run, from its conditions, its bounds and its sets.

The epoch reads the previous set, the total of the curve and its reward per increment.

The supply premise holds at the run's orbit scale, with room for the allowance `extra`. -/
theorem PqRunInputs.of_run {start : RunStart} {budget epochs lastEpoch elapsed extra : Nat}
    {state : BeaconState preset fork} (pq : .pq ≤ fork)
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed state) (invariant : Invariant state)
    (shaped : Shaped state) (counted : elapsed < epochs)
    (sets : AttestingSetsWellFormed state) (sizes : OrbitSizes config state)
    (sized : AttestingSetsSized config state) (ring : RingHolds state (getCurrentEpoch state).toNat)
    (supply : PqSupplyFits config state pq budget extra (start.orbitScale config))
    (room : start.supply + epochs * preset.epochIssuanceBeforeAltair budget +
      preset.epochIssuanceBeforeAltair budget + extra < 2 ^ 63)
    {previous : AttestingSet preset} {total per : Gwei}
    (previousOk : getAttestingSet state pq (getPreviousEpoch state) = .ok previous)
    (totalOk : getBaseRewardTotal config state = .ok total)
    (perOk : getBaseRewardPerIncrement preset total = .ok per)
    (perLe : per.toNat ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
      preset.BASE_REWARD_FACTOR.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt) :
    PqRunInputs config checks start budget epochs elapsed state pq (start.orbitScale config)
      previous.orbitCandidateCount.toNat
      (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        per.toNat) := by
  have cap := capMaxAt_of_pq (preset := preset) pq
  have within : state.RegistryWithinLimit := holds.size_le.trans conditions.load.1
  have summed := holds.effective_le conditions (Nat.le_of_lt counted)
  have tripled := conditions.tripled
  have perIncrement := (conditions.fit .phase0).perIncrement
  have incPos := increment_pos conditions.positive
  have capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat :=
    fun validator member => by
      have bound := UInt64.le_iff_toNat_le.mp (UInt64.le_trans (shaped.capped validator member)
        (capBoundAt_le_capMaxAt conditions.caps fork validator))
      rwa [cap] at bound
  have head := pqHead_of_state (checks := checks) pq (by omega) summed sets sizes capped
    holds.size_le conditions.orbitLoad conditions.pqWeighted previousOk totalOk perLe perOk
  obtain ⟨slack, participating, fits⟩ := supply previous total per previousOk totalOk perOk
  refine
    { fit := by rw [cap]; exact conditions.fitRoot
      horizon := conditions.horizon fork
      half := conditions.half fork
      orbitRoom := ⟨slack, participating, fun curve read => by
        have := fits curve read
        omega⟩
      inRange := sets.inRange
      nodup := sets.nodup
      ring := ring
      head := head
      numerator := by
        rw [cap]
        exact PqFlagNumeratorFits.of_seats pq (fun zero => by
          rw [zero] at incPos; exact absurd incPos (by decide)) perIncrement sets sized
          ring.held_previous capped conditions.seatNumerator
      rewardsFit := by rw [cap]; exact ⟨conditions.pqWeighted, conditions.pqCeiling⟩
      movedRoom := fun moved computed => movedRoom_of_supply invariant conditions.aligned
        conditions.hysteresis conditions.movedRoom (fun rewarded trace => by
          have raised := rewardedSupply_le pq within conditions.positive perIncrement (by omega)
            (max_le ((le_max_left _ _).trans conditions.effectiveStart) summed) shaped sets ring
            ⟨slack, participating, fits⟩ head trace
          have before := holds.supply
          have issued := Nat.mul_le_mul_right (preset.epochIssuanceBeforeAltair budget)
            (Nat.le_of_lt counted)
          omega) computed }

/-- **The epoch transition of a bounded run succeeds at every fork, PQ included.**

Before PQ it is `processEpoch_exists_ok_of_runInputs`.

From PQ the run proves every input but these premises:

- supply: `PqSupplyFits` at the run's orbit scale, with the allowance `extra`, and its `room`;
- horizon: `RunConditions.horizon`, a condition of the run;
- availability: `PqDrawsAvailable`, a proposer candidate and a member in each slot drawn.

The draws need only end on lists with entries (`EpochDrawsEndOfCandidates`).

A run keeps the facts on the state's sets.

They are well formed and sized, each orbit has the size of its draw, and the ring holds the window.
-/
theorem processEpoch_exists_ok_of_run [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {budget epochs lastEpoch elapsed : Nat}
    {state : BeaconState preset fork}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    -- The state keeps the invariant of the state transition.
    (holds : RunBounded config start budget elapsed state) (invariant : Invariant state)
    -- It keeps the shape and the facts on pending attestations.
    (shaped : Shaped state) (wellFormed : PendingWellFormed state)
    (resolved : PendingResolved state)
    -- From PQ its sets are well formed and sized, and the ring holds the window.
    (sets : AttestingSetsWellFormed state) (sizes : OrbitSizes config state)
    (sized : AttestingSetsSized config state) (ring : RingHolds state (getCurrentEpoch state).toNat)
    -- The state is fewer epochs past the start than the run counts.
    (counted : elapsed < epochs)
    -- Its epoch is before the last one.
    (ended : (getCurrentEpoch state).toNat < lastEpoch)
    -- It is at the end of an epoch of the run.
    (last : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The current epoch plus one plus the longest seed lookahead is at most the exit ceiling.
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
      start.ceilingAt preset budget elapsed)
    -- Before PQ the signers of the epoch hold at most the active balance.
    (signers : fork < .pq → SignersWithinActive state)
    -- The draws end on lists with entries, and from PQ they have entries.
    (draws : EpochDrawsEndOfCandidates config checks state)
    (available : PqDrawsAvailable config checks state)
    -- Before Altair, the epoch is within the epoch limit.
    (limit : fork < .altair → (getCurrentEpoch state).toNat ≤ preset.epochLimitBeforeAltair)
    -- From PQ the supply premise, with the allowance `extra` and its room.
    (extra : Nat)
    (supply : ∀ pq : .pq ≤ fork,
      PqSupplyFits config state pq budget extra (start.orbitScale config))
    (room : .pq ≤ fork → start.supply + epochs * preset.epochIssuanceBeforeAltair budget +
      preset.epochIssuanceBeforeAltair budget + extra < 2 ^ 63) :
    ∃ after, processEpoch config checks state = .ok after := by
  have drawsEnd := EpochDrawsEnd.of_available draws available
  by_cases pq : .pq ≤ fork
  · -- The epoch reads the previous set, the curve and its reward per increment.
    have within : state.RegistryWithinLimit := holds.size_le.trans conditions.load.1
    have summed := holds.effective_le conditions (Nat.le_of_lt counted)
    have tripled := conditions.tripled
    obtain ⟨previous, previousOk⟩ := ring.held_previous pq
    obtain ⟨total, totalOk, low, -⟩ := getTotalActiveStake_exists_ok within (by omega)
    have incPos := increment_pos conditions.positive
    obtain ⟨per, perOk, perLe⟩ := getBaseRewardPerIncrement_le (preset := preset)
      (fun zero => by rw [zero] at incPos; exact absurd incPos (by decide))
      (conditions.fit .phase0).perIncrement low
    have based : getBaseRewardTotal config state = .ok total := by
      simpa only [getBaseRewardTotal, pq, ↓reduceIte] using totalOk
    exact processEpoch_exists_ok_of_runInputs conditions holds invariant shaped wellFormed resolved
      counted ended last first signers drawsEnd limit (start.orbitScale config)
      previous.orbitCandidateCount.toNat
      (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        per.toNat)
      (fun pq' => PqRunInputs.of_run pq' conditions holds invariant shaped counted sets sizes sized
        ring (supply pq') (room pq') previousOk based perOk perLe)
  · exact processEpoch_exists_ok_of_runInputs conditions holds invariant shaped wellFormed resolved
      counted ended last first signers drawsEnd limit 0 0 0 (fun pq' => absurd pq' pq)

/-! ## The open inputs of a chain -/

/-- From PQ, the open inputs of the epoch of a chain, from the chain and the supply premise.

They are at the orbit scale of the chain's top.

They read the epoch's own candidate count and base reward bound. -/
theorem PqEpochOpen.of_run {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch startEpoch blocks : Nat} {state : BeaconState preset fork}
    (pq : .pq ≤ fork)
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (holds : ChainHolds config start step budget startEpoch blocks state)
    (time : (getCurrentEpoch state).toNat ≤ startEpoch + epochs)
    (supply : PqSupplyFits config state pq budget step.epochOrbit
      ((start.chainTop preset step epochs).orbitScale config))
    {previous : AttestingSet preset} {total per : Gwei}
    (previousOk : getAttestingSet state pq (getPreviousEpoch state) = .ok previous)
    (totalOk : getBaseRewardTotal config state = .ok total)
    (perOk : getBaseRewardPerIncrement preset total = .ok per)
    (perLe : per.toNat ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
      preset.BASE_REWARD_FACTOR.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt) :
    PqEpochOpen config checks start step budget epochs state pq
      ((start.chainTop preset step epochs).orbitScale config) previous.orbitCandidateCount.toNat
      (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        per.toNat) := by
  have cap := capMaxAt_of_pq (preset := preset) pq
  have top := conditions.run
  have run := holds.run conditions time
  have elapsedLe : (getCurrentEpoch state).toNat - startEpoch ≤ epochs := by omega
  have within : state.RegistryWithinLimit := holds.bounded.size_le.trans run.load.1
  have summed := holds.bounded.effective_le run elapsedLe
  have tripled := run.tripled
  have perIncrement := (run.fit .phase0).perIncrement
  have incPos := increment_pos run.positive
  have capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat :=
    fun validator member => by
      have bound := UInt64.le_iff_toNat_le.mp
        (UInt64.le_trans (holds.shaped.capped validator member)
          (capBoundAt_le_capMaxAt run.caps fork validator))
      rwa [cap] at bound
  -- The load of the chain's top bounds the registry.
  have loaded : state.validators.data.size ≤ (start.chainTop preset step epochs).load := by
    have size := holds.bounded.size_le
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks]
      at size ⊢
    omega
  -- The supply bound at this epoch is within the chain's top.
  have blocksLe := holds.blocks_le conditions time
  have supplyLe : (start.afterChain step blocks
      ((getCurrentEpoch state).toNat - startEpoch)).supply ≤
      (start.chainTop preset step epochs).supply := by
    have blocksMul := Nat.mul_le_mul_right step.supply blocksLe
    have epochsMul := Nat.mul_le_mul_right (step.rewards + step.epochOrbit)
      (show (getCurrentEpoch state).toNat - startEpoch + 1 ≤ epochs + 1 + 1 by omega)
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks]
    omega
  have head := pqHead_of_state (checks := checks) (start := start.chainTop preset step epochs) pq
    (by omega) summed holds.sets holds.orbitSizes capped loaded top.orbitLoad top.pqWeighted
    previousOk totalOk perLe perOk
  have fits := supply previous total per previousOk totalOk perOk
  refine
    { fit := by rw [cap]; exact top.fitRoot
      horizon := top.horizon fork
      half := top.half fork
      orbitRoom := conditions.pqRoom
      head := head
      fits := fits
      numerator := by
        rw [cap]
        exact PqFlagNumeratorFits.of_seats pq (fun zero => by
          rw [zero] at incPos; exact absurd incPos (by decide)) perIncrement holds.sets
          holds.setsSized holds.ring.held_previous capped top.seatNumerator
      rewardsFit := by rw [cap]; exact ⟨top.pqWeighted, top.pqCeiling⟩
      movedRoom := fun moved computed => movedRoom_of_supply holds.invariant run.aligned
        run.hysteresis run.movedRoom (fun rewarded trace => by
          have raised := rewardedSupply_le pq within run.positive perIncrement (by omega)
            (max_le ((le_max_left _ _).trans run.effectiveStart) summed) holds.shaped holds.sets
            holds.ring fits head trace
          have before := holds.bounded.supply
          have issued := Nat.mul_le_mul_right (preset.epochIssuanceBeforeAltair budget) elapsedLe
          have room := conditions.pqRoom
          omega) computed }

/-- From PQ, the open inputs of the epoch of a chain, from the supply premise. -/
theorem PqEpochOpenAt.of_run {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch startEpoch blocks : Nat} {state : BeaconState preset fork}
    (pq : .pq ≤ fork)
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (holds : ChainHolds config start step budget startEpoch blocks state)
    (time : (getCurrentEpoch state).toNat ≤ startEpoch + epochs)
    (supply : PqSupplyFits config state pq budget step.epochOrbit
      ((start.chainTop preset step epochs).orbitScale config)) :
    PqEpochOpenAt config checks start step budget epochs state pq := by
  have run := holds.run conditions time
  have elapsedLe : (getCurrentEpoch state).toNat - startEpoch ≤ epochs := by omega
  have within : state.RegistryWithinLimit := holds.bounded.size_le.trans run.load.1
  have summed := holds.bounded.effective_le run elapsedLe
  have tripled := run.tripled
  obtain ⟨previous, previousOk⟩ := holds.ring.held_previous pq
  obtain ⟨total, totalOk, low, -⟩ := getTotalActiveStake_exists_ok within (by omega)
  have incPos := increment_pos run.positive
  obtain ⟨per, perOk, perLe⟩ := getBaseRewardPerIncrement_le (preset := preset)
    (fun zero => by rw [zero] at incPos; exact absurd incPos (by decide))
    (run.fit .phase0).perIncrement low
  have based : getBaseRewardTotal config state = .ok total := by
    simpa only [getBaseRewardTotal, pq, ↓reduceIte] using totalOk
  exact ⟨_, _, _, PqEpochOpen.of_run pq conditions holds time supply previousOk based perOk perLe⟩

/-- From PQ, at each epoch end of a run of slots, the supply premise at a scale and an allowance.

Before PQ nothing is assumed. -/
def PqEpochsSupply (config : Config) (checks : SignatureChecks) (budget extra scale : Nat)
    (forked : ForkedBeaconState preset) (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
    ∀ cached, processSlot reached.state = .ok cached → ∀ pq : .pq ≤ reached.fork,
      PqSupplyFits config cached pq budget extra scale

/-- **From a state of a chain, the supply premise at each epoch end gives the open inputs.**

Each epoch end that the run reaches keeps the facts of the chain, by the epochs before it. -/
theorem PqEpochsOpen.of_run {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch startEpoch blocks count : Nat} {forked : ForkedBeaconState preset}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch) (delays : config.UpgradeDelayFits)
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (within : (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤
      startEpoch + epochs)
    (signers : SignersAtEnds config checks forked count)
    (supply : PqEpochsSupply config checks budget step.epochOrbit
      ((start.chainTop preset step epochs).orbitScale config) forked count) :
    PqEpochsOpen config checks start step budget epochs forked count := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro lt reached reachedOk boundary cached cachedOk pq
    have prefixWithin := (Nat.div_le_div_right
      (Nat.add_le_add_left lt.le forked.state.slot.toNat)).trans within
    have prior := ChainHolds.of_advanceSlotsAcross conditions fits i holds prefixWithin
      (fun j below => signers j (below.trans lt))
      (fun j below s so b c co late => (ih j below (below.trans lt) s so b c co late).supplyOpen)
      (fun _ => delays) reachedOk
    have cachedHolds := prior.of_processSlot conditions.run.ring.seedRoom cachedOk
    have time : (getCurrentEpoch cached).toNat ≤ startEpoch + epochs := by
      rw [getCurrentEpoch_toNat, processSlot_slot cachedOk, advanceSlotsAcross_slot i reachedOk]
      exact prefixWithin
    exact PqEpochOpenAt.of_run pq conditions cachedHolds time
      (supply i lt reached reachedOk boundary cached cachedOk pq)

end EthLib.Consensus
