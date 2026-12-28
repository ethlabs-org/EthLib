module

public import EthLib.Consensus.Proofs.Transition.Totality.OrbitScaleRun
public import EthLib.Consensus.Proofs.Transition.Totality.QuietHead
public import EthLib.Consensus.Proofs.Transition.Totality.RunStep

/-!
# Proofs: the PQ inputs of a quiet epoch of a run

From its third epoch, a run of empty slots has no participation flag set (`Quiet`).

Take such an epoch end from PQ.

The run gives the `PqRunInputs` argument of `processEpoch_exists_ok_of_run` there.

That theorem still takes the draws and its other premises.

- `PqRunConditions` holds the arithmetic at Izar's cap, read once for the run.
- The cap and the registry load bound the base reward, the candidate count and the orbit scale.
- With no participant, each flag weighs one increment, so its numerator fits and the slack is 0.
- The first three stages raise no supply (`measure_le_of_head_quiet`).
  So the room before the attesting-set update follows from the supply bound of the run.

`PqIssuanceFits` is not read: no orbit allowance is needed at such an end.

pq-orbit-swarm task 413 records the route.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- The orbit scale of a run: the candidates per orbit seat that its registry load allows.

It is at least one, and it rounds the load over the seats up. -/
def RunStart.orbitScale (start : RunStart) (config : Config) : Nat :=
  max 1 ((start.load + config.ORBIT_SIZE.toNat - 1) / config.ORBIT_SIZE.toNat)

/-- The load bounds the registry, so the orbit scale covers each orbit's candidates. -/
theorem RunStart.le_orbitScale_mul (start : RunStart) (seats : 0 < config.ORBIT_SIZE.toNat)
    {size : Nat} (le : size ≤ start.load) :
    size ≤ start.orbitScale config * config.ORBIT_SIZE.toNat := by
  have below := Nat.lt_div_mul_add (a := start.load + config.ORBIT_SIZE.toNat - 1) seats
  have raised := Nat.mul_le_mul_right config.ORBIT_SIZE.toNat
    (le_max_right 1 ((start.load + config.ORBIT_SIZE.toNat - 1) / config.ORBIT_SIZE.toNat))
  unfold RunStart.orbitScale
  omega

/-- From PQ, the arithmetic that a quiet epoch end of a run reads at Izar's cap.

It reads the start of the run and its number of epochs, not a state.

On mainnet it holds for 562,949 epochs (`pqRunConditions_mainnet`). -/
structure PqRunConditions (preset : Preset) (config : Config) (start : RunStart)
    (budget epochs : Nat) : Prop where
  /-- The flag numerators fit at Izar's cap, at the root of the base reward total, with no slack. -/
  fit : RewardsFitRoot preset config preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat budget start.scores 0
  /-- The run's epochs are within the horizon of its scores at Izar's cap. -/
  horizon : epochs ≤ preset.horizon config start.scores preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat
  /-- The rewards ceiling at Izar's cap fits 63 bits. -/
  half : preset.rewardsCeiling budget preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat < 2 ^ 63
  /-- The weighted base reward and the scaled rewards fit at Izar's cap and the run's scale. -/
  scaled : preset.baseRewardCeiling preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat * 26 < 2 ^ 38 * 64 ∧
    preset.rewardsCeilingPq budget (start.orbitScale config)
      preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat < 2 ^ 64
  /-- The supply after the run and one more epoch fits 63 bits.

  This holds with the orbit's count bound at the load. -/
  room : start.supply + (epochs + 1) * preset.epochIssuanceBeforeAltair budget +
    orbitIssuance start.load (preset.baseRewardCeiling preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) <
      2 ^ 63
  /-- Three Izar caps and one exit churn ceiling fit 64 bits.

  This holds at effective balances below `Q / (Q - D)` times `2^63`. -/
  moved : 3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
    config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat +
    2 ^ 63 * preset.HYSTERESIS_QUOTIENT.toNat /
      (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) +
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64
  /-- The orbit has a seat, and the load is below `2^26`, the bound of the orbit scaling. -/
  seats : 0 < config.ORBIT_SIZE.toNat ∧ start.load < 2 ^ 26
  /-- Izar's cap is a whole number of increments below `2^48`. -/
  aligned : IzarAlignment preset .pq

/-- From PQ, the facts that the rewards read at the state after the scores.

- The orbit's candidates are the previous set's count.
- Each base reward is at most that of a validator at Izar's cap.
- The scale covers the previous set (`OrbitSizes.orbitScaleFitAt`).
- The active stake, floored at one increment, fits 64 bits.

The justification and the score updates keep every read of these. -/
theorem pqHead_of_state (pq : .pq ≤ fork) {state : BeaconState preset fork} {load scale : Nat}
    (summed : effectiveBalanceSum state < 2 ^ 64) (sets : AttestingSetsWellFormed state)
    (sizes : OrbitSizes config state)
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
    (loaded : state.validators.data.size ≤ load) (few : load < 2 ^ 26)
    (seats : load ≤ scale * config.ORBIT_SIZE.toNat)
    (weighted : preset.baseRewardCeiling preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat * 26 < 2 ^ 38 * 64)
    {previous : AttestingSet preset} {total per : Gwei}
    (previousOk : getAttestingSet state pq (getPreviousEpoch state) = .ok previous)
    (totalOk : getBaseRewardTotal config state = .ok total)
    (perLe : per.toNat ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
      preset.BASE_REWARD_FACTOR.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt)
    (perOk : getBaseRewardPerIncrement preset total = .ok per) :
    ∀ scored, EpochTrace (EpochStage.action config checks) [.justification, .inactivity]
      state scored →
    OrbitHeadFit config scored pq previous.orbitCandidateCount.toNat
        (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
          per.toNat) ∧
      OrbitScaleFit scored pq scale ∧ BaseRewardRoom scored := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  -- A base reward at the cap fits 64 bits, since the weighted ceiling does.
  have fits : preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat * per.toNat < 2 ^ 64 := by
    have ceiling := Nat.mul_le_mul_left
      (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) perLe
    unfold Preset.baseRewardCeiling at weighted
    omega
  -- The active stake is at most the effective balances.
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
    -- A base reward is read only with a nonzero increment.
    have nonzero : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 := by
      have steps := computed
      simp only [getBaseReward, altair, ↓reduceIte, bind_ok_iff, liftArith, mapError_ok_iff,
        Uint64.divChecked_ok_iff_div_eq] at steps
      obtain ⟨_, _, _, ⟨positive, _⟩, _⟩ := steps
      exact positive
    obtain ⟨b, ok, le⟩ := getBaseReward_le_mul (state := state)
      (cap := preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) altair nonzero perOk fits
      (Array.getElem?_eq_getElem inside) (capped _ (Array.getElem_mem inside))
    obtain rfl := Except.ok.inj (ok.symm.trans computed)
    exact le
  · exact sizes.orbitScaleFitAt pq _ (Nat.lt_of_le_of_lt loaded few) (loaded.trans seats)

open EpochStage EpochTrace in
/-- Before the attesting-set update, three Izar caps and one exit churn ceiling fit 64 bits.

The supply after the rewards must be below `2^63`.

No stage from the rewards to the effective balances raises it.

The hysteresis then keeps the effective balances within `Q / (Q - D)` times it.

It reads only the successful prefix to `moved`, not the rest of the epoch. -/
theorem movedRoom_of_supply {state moved : BeaconState preset fork} (invariant : Invariant state)
    (aligned : MaxEffectiveBalancesAligned preset) (params : IzarAlignment preset fork)
    (hysteresis :
      preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat < preset.HYSTERESIS_QUOTIENT.toNat)
    (roomy : 3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
      config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat +
      2 ^ 63 * preset.HYSTERESIS_QUOTIENT.toNat /
        (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) +
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64)
    (funded : ∀ rewarded, EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state rewarded → balanceSum rewarded + pendingDepositSum rewarded < 2 ^ 63)
    (computed : run (action config checks) (readyStages ++ [.syncCommittees, .proposerLookahead])
      state = .ok moved) :
    3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat + exitChurnCeiling config moved < 2 ^ 64 := by
  have trace := run_ok_iff.mp computed
  obtain ⟨before, updated, head, update, tail⟩ := cut.mp (show EpochTrace _
    (stagesBefore .effectiveBalances ++ .effectiveBalances :: [.slashingsReset, .randaoReset,
      .history, .participation, .syncCommittees, .proposerLookahead]) state moved from trace)
  have ratio := effectiveBalanceSum_le_of_stages invariant aligned params head update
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

/-- With no participant, the balance of a flag is one increment. -/
private theorem getTotalBalance_nil {state : BeaconState preset fork} {p : Gwei}
    (weighed : getTotalBalance state [] = .ok p) :
    p.toNat = preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  obtain ⟨-, -, rfl⟩ := getTotalBalance_ok_iff.mp weighed
  have zero : sumMarked state.validators.data
      (markIndices state.validators.data.size []) = 0 := by
    rw [sumMarked_eq_sum]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
    simp only [getElem?_markIndices]
    split_ifs <;> simp_all
  rw [zero, UInt64.max_def]
  split
  · rename_i le
    have := UInt64.le_iff_toNat_le.mp le
    have zero : (UInt64.ofNat 0).toNat = 0 := rfl
    simp only [Nat.toUInt64_eq] at this ⊢
    omega
  · rfl

/-- From PQ, the inputs of the epoch of a run at a quiet epoch end.

No flag is set.

So the slack is 0, each numerator reads one increment, and the first three stages raise no supply.

`top` is the start that the run's PQ arithmetic reads; on a run of slots it is the start itself.

It has the same scores as the start, and at least its supply and load. -/
theorem PqRunInputs.of_quiet {start top : RunStart} {budget epochs lastEpoch elapsed : Nat}
    {state : BeaconState preset fork} (pq : .pq ≤ fork)
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (pqRun : PqRunConditions preset config top budget epochs)
    (scores : start.scores = top.scores) (supplyLe : start.supply ≤ top.supply)
    (loadLe : start.load ≤ top.load)
    (holds : RunBounded config start budget elapsed state) (counted : elapsed < epochs)
    (invariant : Invariant state) (shaped : Shaped state) (sets : AttestingSetsWellFormed state)
    (sizes : OrbitSizes config state) (ring : RingHolds state (getCurrentEpoch state).toNat)
    (quiet : Quiet state) :
    ∃ scale count bound,
      PqRunInputs config checks start budget epochs elapsed state pq scale count bound := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have cap := capMaxAt_of_pq (preset := preset) pq
  have within : state.RegistryWithinLimit := holds.size_le.trans conditions.load.1
  have summed := holds.effective_le conditions (Nat.le_of_lt counted)
  have budgetLt : budget < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (conditions.half .phase0 (by decide))
  have incPos := increment_pos conditions.positive
  have incLe : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ budget :=
    (le_max_left _ _).trans conditions.effectiveStart
  have perIncrement := (conditions.fit .phase0 (by decide)).perIncrement
  -- The total of the reward curve is the active stake, at least one increment.
  obtain ⟨total, totalOk, low, totalEq⟩ := getTotalActiveStake_exists_ok within (by omega)
  have based : getBaseRewardTotal config state = .ok total := by
    simpa only [getBaseRewardTotal, pq, ↓reduceIte] using totalOk
  have curveLe : total.toNat ≤ budget := by
    have := stakeEffectiveSum_le (state := state) (getCurrentEpoch state)
    omega
  obtain ⟨per, perOk, perLe⟩ := getBaseRewardPerIncrement_le
    (fun zero => by simp [zero] at incPos) perIncrement low
  obtain ⟨previous, previousOk⟩ := ring.held_previous pq
  have capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat :=
    fun validator member => by
      have bound := UInt64.le_iff_toNat_le.mp (UInt64.le_trans (shaped.capped validator member)
        (capBoundAt_le_capMaxAt conditions.caps fork validator))
      rwa [cap] at bound
  have size := holds.size_le
  have head := pqHead_of_state (checks := checks) pq (by omega) sets sizes capped
    (size.trans loadLe) pqRun.seats.2 (top.le_orbitScale_mul pqRun.seats.1 (Nat.le_refl _))
    pqRun.scaled.1 previousOk based perLe perOk
  -- No validator participates, so each flag weighs one increment.
  have empty : ∀ (flag : Fin PARTICIPATION_FLAG_WEIGHTS.length) {indices : List ValidatorIndex},
      getUnslashedParticipatingIndices state altair flag.val.toUInt64 (getPreviousEpoch state) =
        .ok indices → indices = [] := fun _ _ listed =>
    getUnslashedParticipatingIndices_eq_nil_of_unset altair (quiet.2.2 altair) (quiet.1.2 altair)
      listed
  have participating : ParticipatingWithin config state altair 0 := by
    intro flag indices weight baseTotal listed weighed read
    obtain rfl := empty flag listed
    obtain rfl := Except.ok.inj (based.symm.trans read)
    have one := getTotalBalance_nil weighed
    have := UInt64.le_iff_toNat_le.mp low
    omega
  -- The slack issuance at 0 is at most the budget's issuance, since the curve is.
  have slackLe : preset.pqSlackIssuance total.toNat 0 ≤
      preset.epochIssuanceBeforeAltair budget := by
    unfold Preset.pqSlackIssuance Preset.epochIssuanceBeforeAltair
    have none : (0 + preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1) /
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := Nat.div_eq_of_lt (by omega)
    rw [none, Nat.zero_mul, Nat.add_zero]
    have root := Nat.mul_le_mul_left preset.BASE_REWARD_FACTOR.toNat
      (Nat.add_le_add_right (Nat.sqrt_le_sqrt curveLe) 2)
    omega
  -- The count bound at the run's load bounds the orbit's issuance.
  have orbitLe : orbitIssuance previous.orbitCandidateCount.toNat
      (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        per.toNat) ≤
      orbitIssuance top.load (preset.baseRewardCeiling preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) := by
    unfold orbitIssuance Preset.baseRewardCeiling
    have countLe := ((sizes pq _ previous previousOk).1.trans size).trans loadLe
    have boundLe := Nat.mul_le_mul_left
      (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) perLe
    exact Nat.mul_le_mul countLe (Nat.div_le_div_right (Nat.mul_le_mul_right _ boundLe))
  -- The run's supply bound keeps the supply after the first three stages below `2^63`.
  have funded : ∀ rewarded, EpochTrace (EpochStage.action config checks)
      [.justification, .inactivity, .rewards] state rewarded →
      balanceSum rewarded + pendingDepositSum rewarded < 2 ^ 63 := fun rewarded trace => by
    have raised := measure_le_of_head_quiet deltasRaise_supply readsSupply_supply pq within quiet
      trace
    have bounded := holds.supply
    have elapsedLe := Nat.mul_le_mul_right (preset.epochIssuanceBeforeAltair budget)
      (Nat.le_of_lt counted)
    have room := conditions.supplyRoom
    omega
  refine ⟨top.orbitScale config, previous.orbitCandidateCount.toNat,
    preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * per.toNat,
    { fit := by rw [cap, scores]; exact pqRun.fit
      horizon := by rw [cap, scores]; exact pqRun.horizon
      half := by rw [cap]; exact pqRun.half
      orbitRoom := ⟨0, participating, fun curve read => by
        obtain rfl := Except.ok.inj (based.symm.trans read)
        have least := Nat.min_le_left
          (orbitIssuance previous.orbitCandidateCount.toNat
            (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
              per.toNat))
          (orbitIssuanceRootSlack preset (top.orbitScale config) budget 0 total.toNat)
        have epochsLe := Nat.mul_le_mul_right (preset.epochIssuanceBeforeAltair budget)
          (Nat.le_refl epochs)
        have room := pqRun.room
        rw [Nat.succ_mul] at room
        omega⟩
      inRange := sets.inRange
      nodup := sets.nodup
      ring := ring
      head := head
      numerator := by
        rw [cap]
        have weightLe : ∀ flag : Fin PARTICIPATION_FLAG_WEIGHTS.length,
            (participationFlagWeight fork flag).toNat ≤ 26 := by
          simp only [participationFlagWeight, pq, ↓reduceIte]
          decide
        intro total' per' read rated _ flag indices weight listed weighed
        obtain rfl := Except.ok.inj (based.symm.trans read)
        obtain rfl := Except.ok.inj (perOk.symm.trans rated)
        obtain rfl := empty flag listed
        have one := getTotalBalance_nil weighed
        have increments : (weight / preset.EFFECTIVE_BALANCE_INCREMENT).toNat = 1 := by
          rw [UInt64.toNat_div, one]
          exact Nat.div_self incPos
        have flagLe := weightLe flag
        rw [increments, Nat.mul_one]
        have ceiling := pqRun.scaled.1
        unfold Preset.baseRewardCeiling at ceiling
        have product := Nat.mul_le_mul
          (Nat.mul_le_mul_left
            (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat / preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
            perLe) flagLe
        omega
      rewardsFit := by rw [cap]; exact pqRun.scaled
      movedRoom := fun moved computed =>
        movedRoom_of_supply invariant conditions.aligned (fun _ => pqRun.aligned (by decide))
          conditions.hysteresis pqRun.moved funded computed }⟩

end EthLib.Consensus
