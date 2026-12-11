module

public import EthLib.Consensus.Proofs.Transition.Totality.BuilderPayments
public import EthLib.Consensus.Proofs.Transition.Totality.EpochAltair
public import EthLib.Consensus.Proofs.Transition.Totality.ProposerLookahead
public import EthLib.Consensus.Proofs.Transition.Totality.PtcWindow
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
public import EthLib.Consensus.Proofs.Transition.Totality.Supply
import EthLib.Consensus.Proofs.Transition.ActiveTotal
import EthLib.Consensus.Proofs.Transition.Totality.PendingBalancesPq
import EthLib.Consensus.Proofs.Transition.Totality.PendingDepositsPq
import EthLib.Consensus.Proofs.Transition.Totality.PqDepositPostconditions
import EthLib.Consensus.Proofs.Transition.Totality.RegistryPq

/-!
# Proofs: the epoch transition succeeds from Electra

From Electra the epoch also drains the queues of deposits and consolidations.

From Fulu it moves the lookahead of proposers.

From Gloas it pays builders and moves the window of payload timeliness committees.

From Heze it skips the reset of the deposit votes.

The supply and the size of the registry stay bounded from the start, so the draws can succeed.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 EpochStage EpochTrace

variable {preset : Preset} {fork : Base.Fork} {state : BeaconState preset fork}

/-- The stages of the epoch before the sync committee update. -/
abbrev readyStages : List EpochStage := prefixStages ++ middleStages ++ [.participation]

/-- Deposits applied in order keep each effective balance below a bound that exceeds each amount.

A new validator takes at most the amount of its deposit. -/
private theorem foldlM_applyPendingDeposit_effectiveBalance_lt {config : Config}
    {checks : SignatureChecks} {bound : Nat} :
    ∀ {deposits : List PendingDeposit} {state after : BeaconState preset fork},
      deposits.foldlM (applyPendingDeposit config checks) state = .ok after →
      (∀ validator ∈ state.validators.data, validator.effectiveBalance.toNat < bound) →
      (∀ deposit ∈ deposits, deposit.amount.toNat < bound) →
      ∀ validator ∈ after.validators.data, validator.effectiveBalance.toNat < bound :=
  fun computed old amounts => foldlM_ok_invariant_of_mem
    (fun s : BeaconState preset fork => ∀ v ∈ s.validators.data, v.effectiveBalance.toNat < bound)
    (fun _ deposit _ member held applied => by
      rcases applyPendingDeposit_cases applied with rfl | ⟨_, raised⟩ |
        ⟨_, added, addedOk, same | ⟨_, _, -, same⟩⟩
      · exact held
      · rw [increaseBalance_validators raised]
        exact held
      -- A registration writes only the registrations, so it keeps the validators added.
      all_goals
        rw [same]
        have pushed := addValidatorToRegistry_validators_eq_push addedOk
        intro validator member'
        have inAdded : validator ∈ added.validators.data := member'
        rw [pushed] at inAdded
        rcases Array.mem_push.mp inAdded with member' | rfl
        · exact held validator member'
        · exact Nat.lt_of_le_of_lt
            (UInt64.le_iff_toNat_le.mp (getValidatorFromDeposit_effectiveBalance_le _ _ _))
            (amounts deposit member))
    old computed

/-- From Electra, the pending deposits keep each effective balance below a bound.

The bound must be above each effective balance and above the sum of the queue. -/
private theorem processPendingDeposits_effectiveBalance_lt {config : Config}
    {checks : SignatureChecks} {electra : .pectra ≤ fork} {after : BeaconState preset fork}
    {bound : Nat} (computed : processPendingDeposits config checks state electra = .ok after)
    (old : ∀ validator ∈ state.validators.data, validator.effectiveBalance.toNat < bound)
    (queued : pendingDepositSum state < bound) :
    ∀ validator ∈ after.validators.data, validator.effectiveBalance.toNat < bound := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  refine (foldlM_applyPendingDeposit_effectiveBalance_lt (after := run.next) run.applies old
    fun deposit member => ?_ :)
  have inQueue : deposit ∈ (state.pendingDeposits electra).data.toList := by
    rw [run.split]
    exact List.mem_append_left _ (run.appliedSublist.subset member)
  have le : deposit.amount.toNat ≤ pendingDepositSum state := by
    unfold pendingDepositSum
    simp only [electra, ↓reduceDIte, pendingAmount]
    exact List.le_sum_of_mem (List.mem_map_of_mem inQueue)
  omega

/-- The largest effective balance of a validator is at most the cap of the draws.

The caps of the preset must be ordered. -/
private theorem withdrawalMaxEffectiveBalance_le_drawCap (order : CapOrder preset)
    (validator : Validator) :
    (withdrawalMaxEffectiveBalance preset fork validator).toNat ≤ drawCap preset fork := by
  rw [drawCap_eq_capMaxAt]
  exact UInt64.le_iff_toNat_le.mp (withdrawalMaxEffectiveBalance_le_capMaxAt order fork validator)

/-- The cap law of a validator is at most the cap of the draws. -/
private theorem capBoundAt_le_drawCap (order : CapOrder preset) (validator : Validator) :
    (capBoundAt preset fork validator).toNat ≤ drawCap preset fork := by
  rw [drawCap_eq_capMaxAt]
  exact UInt64.le_iff_toNat_le.mp (capBoundAt_le_capMaxAt order fork validator)

/-- From Electra, the pending deposit stage succeeds, at PQ with the PQ applicator.

At PQ it takes a reserve of the consolidation cursor. -/
private theorem pendingDepositsStage_total {config : Config} {checks : SignatureChecks}
    (s : BeaconState preset fork) (electra : .pectra ≤ fork)
    (configPositive : config.DivisorsPositive)
    (loaded : registryLoad s ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    (matched : BalancesMatch s) (sized : ParticipationMatches s) (scored : InactivityScoresMatch s)
    (capped : EffectiveBalancesCapped s)
    -- The supply bound of the epoch keeps the balances plus the queue below `2^63`.
    (funded : balanceSum s + pendingDepositSum s < 2 ^ 63)
    -- The effective balances plus one increment, times three, fit in 64 bits.
    (tripled : 3 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + effectiveBalanceSum s) < 2 ^ 64)
    (churned : (s.depositBalanceToConsume electra).toNat + depositChurnCap config fork < 2 ^ 64)
    (fits : (getCurrentEpoch s).toNat + 1 < 2 ^ 64)
    (finalized : s.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The first activation epoch plus the withdrawability delay is below `2^64 - 1`.
    (_exitRoom : (getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 - 1) :
    ∃ deposited, action config checks .pendingDeposits s = .ok deposited ∧
      registryLoad deposited ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat ∧
      BalancesMatch deposited ∧ ParticipationMatches deposited ∧
      InactivityScoresMatch deposited ∧ EffectiveBalancesCapped deposited ∧
      MutatorFrame s deposited ∧
      deposited.pendingConsolidations electra = s.pendingConsolidations electra ∧
      -- The step keeps the effective balances below `2^63` and the summaries.
      ((∀ validator ∈ s.validators.data, validator.effectiveBalance.toNat < 2 ^ 63) →
        ∀ validator ∈ deposited.validators.data, validator.effectiveBalance.toNat < 2 ^ 63) ∧
      deposited.historicalSummaries = s.historicalSummaries ∧
      -- The effective balances plus the queue do not grow.
      effectiveBalanceSum deposited + pendingDepositSum deposited ≤
        effectiveBalanceSum s + pendingDepositSum s := by
  by_cases pq : .pq ≤ fork
  · have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
    -- From b002504af a deposit books no consolidation churn, so the cursor needs no room.
    obtain ⟨deposited, ok, loaded', matched', sized', scored', capped', frame, consolidations⟩ :=
      processPendingDepositsPq_total config checks s pq configPositive.churnGloas loaded matched
        sized scored capped (by omega) (by omega) churned fits finalized
    exact ⟨deposited, action_cases.mpr (by simp only [Edge, electra, ↓reduceDIte]; exact ok),
      loaded', matched', sized', scored', capped', frame, congrFun consolidations electra,
      fun old => processPendingDepositsPq_effectiveBalance_lt pq ok old (by omega),
      (processPendingDepositsPq_history pq ok).2.2,
      processPendingDepositsPq_effectiveSupply_le pq ok matched sized scored capped⟩
  · have before : fork < .pq := Nat.lt_of_not_le pq
    obtain ⟨deposited, ok, loaded', matched', -, -, consolidations, -, sized', scored', -,
      capped'⟩ := processPendingDeposits_total config checks s electra
        (by split <;> first | exact configPositive.churnGloas | exact configPositive.churn)
        loaded matched sized scored capped (by omega) (by omega) churned fits finalized
    refine ⟨deposited, action_cases.mpr (by
        simp only [Edge, electra, ↓reduceDIte,
          processPendingDepositsAtFork_of_before _ _ _ _ before]
        exact ok), loaded', matched', sized', scored', capped', frame_processPendingDeposits ok,
      consolidations, fun old => processPendingDeposits_effectiveBalance_lt ok old (by omega),
      (processPendingDeposits_history ok).2.2, processPendingDeposits_effectiveSupply_le ok⟩

/-- The reserve rewards change only the balances, and keep their number. -/
private theorem processReserveRewards_balancesOnly {config : Config} {pq : .pq ≤ fork}
    {after : BeaconState preset fork}
    (computed : processReserveRewards config state pq = .ok after) :
    after = { state with balances := after.balances } ∧
      after.balances.data.size = state.balances.data.size :=
  processReserveRewards_rel (fun a b => b = { a with balances := b.balances } ∧
      b.balances.data.size = a.balances.data.size)
    (fun _ => ⟨rfl, rfl⟩)
    (fun one two => ⟨two.1.trans (by rw [one.1]), two.2.trans one.2⟩)
    (fun raised => by
      obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
      exact ⟨rfl, by simp [BeaconState.putBalance]⟩) computed

/-- From Electra, the cap of the sweep is at most the cap of the draws.

From PQ the cap can be the effective balance itself, which must then be within the cap. -/
private theorem sweepMaxEffectiveBalance_le_drawCap (order : CapOrder preset)
    (validator : Validator) (_own : validator.effectiveBalance.toNat ≤ drawCap preset fork) :
    (sweepMaxEffectiveBalance preset fork validator).toNat ≤ drawCap preset fork := by
  -- The cap of the sweep is the largest effective balance of the fork, at every fork.
  unfold sweepMaxEffectiveBalance
  exact withdrawalMaxEffectiveBalance_le_drawCap order validator

/-- From PQ, the bounds of the seat pass, read at the state after the pending consolidations.

The seat pass books each seat in the consolidation churn.

So the cursor must leave room for the bids.

The effective balances, raised by the deposits and the frozen raises, must also fit. -/
def SeatsReady (config : Config) (checks : SignatureChecks) (state : BeaconState preset fork)
    (pq : .pq ≤ fork) : Prop :=
  ∀ consolidated, run (action config checks) (stagesBefore .seats) state = .ok consolidated →
    3 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + effectiveBalanceSum consolidated) < 2 ^ 64 ∧
    ∀ first, computeActivationExitEpoch preset (getCurrentEpoch consolidated) = .ok first →
      (max (consolidated.earliestConsolidationEpoch (Nat.le_trans (by decide) pq))
        first).toNat + (effectiveBalanceSum consolidated + balanceSum consolidated) /
          (preset.MIN_ACTIVATION_BALANCE.toNat + 1) +
        min config.MAX_ACTIVE_VALIDATORS.toNat consolidated.validators.data.size < 2 ^ 64

/-- From Electra, the epoch transition succeeds under bounds on the state and, from PQ, a reserve.

It is the common proof of the theorems before and from PQ. -/
private theorem processEpoch_total_core {config : Config} {checks : SignatureChecks}
    {cap budget scoreBound ceiling : Nat}
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    (electra : .pectra ≤ fork)
    -- From PQ the reserve rewards divide by a positive quotient.
    (pqInputs : ∀ _ : .pq ≤ fork, config.RESERVE_REWARD_QUOTIENT ≠ 0)
    -- From PQ the seat pass has room after the pending consolidations.
    (seatsReady : ∀ pq : .pq ≤ fork, SeatsReady config checks state pq)
    -- The divisors of the preset and the configuration are positive.
    (positive : preset.DivisorsPositive) (configPositive : config.DivisorsPositive)
    -- The block roots reach the previous epoch, and the hysteresis bands fit.
    (roots : preset.RootsReachPreviousEpoch) (bands : preset.HysteresisBandsBelow)
    -- The rewards fit for the budget and an inactivity bound plus the bias.
    (fit : RewardsFit preset config cap budget
      (scoreBound + config.INACTIVITY_SCORE_BIAS.toNat))
    -- The ceiling on the balances after the rewards is below `2^63`.
    (half : preset.rewardsCeiling budget cap < 2 ^ 63)
    -- The cap bounds the largest effective balance of each validator.
    (capFits : ∀ validator, (withdrawalMaxEffectiveBalance preset fork validator).toNat ≤ cap)
    -- The seed lookahead is shorter than the history of mixes, and a sync committee is not empty.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (members : fork < .pq → preset.SYNC_COMMITTEE_SIZE ≠ 0)
    -- The step runs at the last slot of an epoch.
    (last : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The slot plus the slots of the history of roots fits in 64 bits.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The current epoch plus the seed lookahead, one and the length of the mixes fits in 64 bits.
    (seedRoom : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The first slot of the epoch two past the seed lookahead is at most `2^64`.
    (slotRoom : ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
      preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    -- From Gloas it is below `2^64`, so the window move fits the slot after the drawn epoch.
    (gloasRoom : .glamsterdam ≤ fork →
      ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
        preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The validators plus the pending deposits are within the limit of the registry.
    (loaded : registryLoad state ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- There is one balance, one flag set and one score per validator.
    (matched : BalancesMatch state)
    (sized : ParticipationMatches state) (scoresMatch : InactivityScoresMatch state)
    -- Each effective balance is at most the largest one its credentials allow.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork validator)
    -- The sum of the effective balances is at most the budget.
    (summed : effectiveBalanceSum state ≤ budget)
    -- That sum plus one increment, times three, fits in 64 bits.
    (tripled : 3 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + effectiveBalanceSum state) < 2 ^ 64)
    -- Each balance is at most the budget.
    (funded : ∀ balance ∈ state.balances.data, balance.toNat ≤ budget)
    -- Each inactivity score is at most the bound, and that bound plus the bias fits in 64 bits.
    (scored : ∀ score ∈ (state.inactivityScores (Nat.le_trans (by decide) electra)).data,
      score.toNat ≤ scoreBound)
    (scoreRoom : scoreBound + config.INACTIVITY_SCORE_BIAS.toNat < 2 ^ 64)
    -- The total active balance and the balance behind each flag of the previous epoch are computed.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state (Nat.le_trans (by decide) electra)
          flagIndex.val.toUInt64 (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- No flag of the previous epoch was set by more balance than is active now.
    --
    -- That is an assumption, not a consequence of validity, and the issuance bound needs it.
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    -- The balances plus the pending deposits plus the issuance bound are below `2^63`.
    (supply : balanceSum state + pendingDepositSum state + preset.epochIssuance total.toNat +
      preset.reserveIssuanceAt config state < 2 ^ 63)
    -- The checkpoints are in order, and the current justified epoch is at most the previous epoch.
    (ordered : CheckpointsOrdered state) (settled : JustifiedSettled state)
    -- An epoch bounds the first activation epoch.
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    -- It also bounds the end of the exit queue.
    (queued : (state.earliestExitEpoch electra).toNat ≤ ceiling)
    -- It also bounds every finite exit epoch.
    (exits : ∀ validator ∈ state.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ ceiling)
    -- Add to that epoch the cost of the exits not yet started and the withdrawability delay.
    --
    -- The sum is below `2^64 - 1`.
    (exitRoom : ceiling + exitCost preset state +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 - 1)
    -- The least churn and the largest shared churn are each at least one increment.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    -- The churn carried for exits plus three times its ceiling fits in 64 bits.
    (exitCarried : (state.exitBalanceToConsume electra).toNat + 3 * exitChurnCeiling config state <
      2 ^ 64)
    -- The churn carried for deposits plus its cap fits in 64 bits.
    (depositCarried :
      (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork < 2 ^ 64)
    -- Both indices of every queued consolidation are in the registry.
    (inside : ∀ consolidation ∈ (state.pendingConsolidations electra).data,
      consolidation.sourceIndex.toNat < state.validators.data.size ∧
        consolidation.targetIndex.toNat < state.validators.data.size)
    -- The slashed balances fit, and so does their sum times the multiplier.
    (slashedFits : slashedBalanceSum state < 2 ^ 64)
    (slashedProduct : slashedBalanceSum state *
      (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat < 2 ^ 64)
    -- The current epoch plus half the length of the vector of slashed balances fits too.
    (halfway : (getCurrentEpoch state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      2 ^ 64)
    -- The list of history summaries has room for one more.
    (summariesRoom : (state.historicalSummaries (Nat.le_trans (by decide) electra)).data.size <
      preset.HISTORICAL_ROOTS_LIMIT.toNat)
    -- From Gloas an epoch has at least six slots.
    (slots : .glamsterdam ≤ fork → 6 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The caps of the preset are ordered.
    (order : CapOrder preset)
    -- The validators plus the pending deposits number at most `2^40`.
    (few : registryLoad state ≤ 2 ^ 40)
    -- That number times the size of a sync committee fits in 64 bits.
    (syncRoom : fork < .pq → preset.SYNC_COMMITTEE_SIZE.toNat * registryLoad state < 2 ^ 64)
    -- From Gloas, so does that number times the size of a payload committee.
    --
    -- From Gloas, so does it times the committees per slot plus one, times the slots of an epoch.
    (ptcRoom : .glamsterdam ≤ fork → (ptcSize preset fork).toNat * registryLoad state < 2 ^ 64 ∧
      registryLoad state * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- When the next epoch starts a sync committee period, take the state reached before that draw.
    --
    -- Every key of that state must pass validation.
    (keys : fork < .pq → (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0 →
      ∀ ready, run (action config checks) readyStages state = .ok ready →
        ∀ validator ∈ ready.validators.data,
          ∃ point, Cryptography.Bls.G1.keyValidatePoint validator.pubkey.bytes = .ok point)
    -- Each draw must end on the state it reads, under the bounds of the draw.
    --
    -- No bound on the state makes a draw end, so that is assumed.
    --
    -- Each draw also needs a validator at its cap, which the steps take as an assumption.
    (syncEnds : fork < .pq →
      (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0 →
      ∀ ready, run (action config checks) readyStages state = .ok ready →
        (∀ validator ∈ ready.validators.data,
          validator.effectiveBalance.toNat ≤ drawCap preset fork) →
        ready.validators.data.size ≤ 2 ^ 40 →
        preset.SYNC_COMMITTEE_SIZE.toNat * ready.validators.data.size < 2 ^ 64 →
        SyncDrawEnds ready (getCurrentEpoch state + 1))
    -- The other two draws are for the epoch one past the seed lookahead, from Fulu and from Gloas.
    (proposersEnd : .fusaka ≤ fork → ∀ synced,
      run (action config checks) (readyStages ++ [.syncCommittees]) state = .ok synced →
        (∀ validator ∈ synced.validators.data,
          validator.effectiveBalance.toNat ≤ drawCap preset fork) →
        synced.validators.data.size ≤ 2 ^ 40 →
        ProposersDrawEnd synced (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1))
    (ptcEnd : .glamsterdam ≤ fork → ∀ moved,
      run (action config checks) (readyStages ++ [.syncCommittees, .proposerLookahead]) state =
          .ok moved →
        (∀ validator ∈ moved.validators.data,
          validator.effectiveBalance.toNat ≤ drawCap preset fork) →
        moved.validators.data.size ≤ 2 ^ 40 →
        (ptcSize preset fork).toNat * moved.validators.data.size < 2 ^ 64 →
        PtcDrawsEnd moved (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1))
    -- From Gloas the payload committees read the attester records, one per validator there.
    (ptcUnique : .glamsterdam ≤ fork → ∀ moved,
      run (action config checks) (readyStages ++ [.syncCommittees, .proposerLookahead]) state =
          .ok moved → moved.AttesterRecordsUnique)
    -- From PQ the attester records are unique, and each follows the activation of its validator.
    (holds : ∀ pq : .pq ≤ fork, RecordsKept state pq)
    -- From PQ the frozen raise writes at most the largest effective balance, below `2^63`.
    (raiseRoom : .pq ≤ fork → (capMaxAt preset .pq).toNat < 2 ^ 63)
 :
    ∃ after, processEpoch config checks state = .ok after := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) electra
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) electra
  have notBefore : ¬fork < .pectra := Nat.not_lt.mpr electra
  have next : state.slot.toNat + 1 < 2 ^ 64 := by
    have := roots.reach
    have := roots.twoSlots
    omega
  have epochNext : (getCurrentEpoch state).toNat + 1 < 2 ^ 64 := by
    have := getCurrentEpoch_toNat_le_slot state
    omega
  have within : state.RegistryWithinLimit := by
    unfold registryLoad at loaded
    exact Nat.le_trans (Nat.le_add_right _ _) loaded
  have budgetBelow : budget < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) half
  have effectiveSupply : effectiveBalanceSum state + pendingDepositSum state < 2 ^ 64 := by
    omega
  have largest : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance.toNat ≤ cap := fun validator member =>
    Nat.le_trans (UInt64.le_iff_toNat_le.mp (capped validator member)) (capFits validator)
  -- Justification and finalization change only the checkpoints and their bits.
  obtain ⟨justified, justifiedOk⟩ := processJustificationAndFinalization_total roots last room
    within ordered settled tripled sized (fun early => absurd altair (Nat.not_le_of_lt early))
  have frame1 := processJustificationAndFinalization_eq justifiedOk
  have finalized1 :=
    processJustificationAndFinalization_finalizedSettled ordered settled justifiedOk
  -- The update of the scores changes only the scores, each by at most the bias.
  obtain ⟨inactive, inactiveOk⟩ := processInactivityUpdates_total config altair
    (by rw [frame1]; exact within) finalized1 (by rw [frame1]; exact scoresMatch)
    (by rw [frame1]; exact sized) (fun score member => by
      rw [frame1] at member
      have := scored score member
      omega)
  have frame2 := processInactivityUpdates_frame inactiveOk
  have scored2 := processInactivityUpdates_scoreBound inactiveOk (by rw [frame1]; exact scored)
  have scoresSize2 := (processInactivityUpdates_sizes inactiveOk).2
  -- The rewards and penalties change only the balances, each to at most the ceiling.
  obtain ⟨rewarded, rewardedOk, ceiled⟩ := processRewardsAndPenalties_total altair positive
    configPositive fit (by rw [frame2, frame1]; exact within)
    (by rw [frame2, frame1]; exact matched) (by rw [frame2, frame1]; exact largest)
    (by unfold effectiveBalanceSum; rw [frame2, frame1]; exact summed)
    (by rw [frame2, frame1]; exact funded) scored2 (by rw [frame2]; exact finalized1)
    (fun altair => by rw [scoresSize2, frame2, frame1]; exact scoresMatch altair)
    (by rw [frame2, frame1]; exact sized)
    -- The rewards read the registry of the state, which justification and the scores keep.
    --
    -- So the room at PQ is at most the increment plus the sum of the effective balances.
    (fun _ => BaseRewardRoom.of_deficit (by
      have same : effectiveBalanceSum inactive = effectiveBalanceSum state := by
        unfold effectiveBalanceSum
        rw [frame2, frame1]
      rw [same]
      omega))
  have frame3 := processRewardsAndPenalties_frame rewardedOk
  have matched3 : BalancesMatch rewarded :=
    (frame_processRewardsAndPenalties rewardedOk).balancesMatch
      (by rw [frame2, frame1]; exact matched)
  have head : EpochTrace (action config checks) [.justification, .inactivity, .rewards]
      state rewarded :=
    .cons (action_cases.mpr justifiedOk)
      (.cons (action_cases.mpr (by simp only [Edge, altair, ↓reduceDIte]; exact inactiveOk))
      (.cons (action_cases.mpr rewardedOk) .nil))
  have supply3 := supply_le_of_head altair within
    (Nat.pos_of_ne_zero fun zero => positive.increment (UInt64.toNat_inj.mp zero))
    fit.perIncrement active weighed kept head
  -- From PQ the reserve validators earn rewards, which change only the balances.
  have validatorsRewarded : rewarded.validators = state.validators := by
    rw [frame3, frame2, frame1]
  obtain ⟨reserved, reservedOk, frameReserve, sizeReserve⟩ : ∃ reserved,
      action config checks .reserveRewards rewarded = .ok reserved ∧
        reserved = { rewarded with balances := reserved.balances } ∧
        reserved.balances.data.size = rewarded.balances.data.size := by
    by_cases pq : .pq ≤ fork
    · obtain ⟨reserved, ok, -⟩ := processReserveRewards_total (pq := pq) positive fit
        (pqInputs pq)
        (by unfold BeaconState.RegistryWithinLimit; rw [validatorsRewarded]; exact within)
        matched3 (by rw [validatorsRewarded]; exact largest)
        (by unfold effectiveBalanceSum; rw [validatorsRewarded]; exact summed) ceiled
        (by
          -- The reserve credits are at most the flag rewards that the ceiling already adds.
          have weights : (PARTICIPATION_FLAG_WEIGHTS.map (·.toNat)).sum = 54 := by decide
          have denominator : WEIGHT_DENOMINATOR.toNat = 64 := by decide
          unfold Preset.rewardsCeiling at half ⊢
          unfold Preset.reserveCreditCeiling
          rw [weights, denominator] at half ⊢
          omega)
        (by rw [frame3, frame2]; exact finalized1) (by rw [frame3, frame2, frame1]; exact sized)
        (BaseRewardRoom.of_deficit (by
          have same : effectiveBalanceSum rewarded = effectiveBalanceSum state := by
            unfold effectiveBalanceSum
            rw [validatorsRewarded]
          rw [same]
          omega))
      obtain ⟨same, size⟩ := processReserveRewards_balancesOnly ok
      exact ⟨reserved, action_cases.mpr (by simp only [Edge, pq, ↓reduceDIte]; exact ok), same,
        size⟩
    · exact ⟨rewarded, action_cases.mpr (by simp only [Edge, pq, ↓reduceDIte]), rfl, rfl⟩
  -- The reserve credits are at most the reserve issuance of the state.
  have supplyReserve := (reserveRewards_balanceSum_le_of_head altair active
    (signed_of_weighed altair weighed kept)
    (Nat.pos_of_ne_zero fun zero => positive.increment (UInt64.toNat_inj.mp zero))
    fit.perIncrement head (action_cases.mp reservedOk)).2.2
  have pendingReserve : pendingDepositSum reserved = pendingDepositSum rewarded := by
    rw [frameReserve]
    rfl
  have frame3R : reserved = { inactive with balances := reserved.balances } := by
    rw [frameReserve]
    conv_lhs => rw [frame3]
  have matchedR : BalancesMatch reserved := by
    unfold BalancesMatch at matched3 ⊢
    rw [sizeReserve, frameReserve]
    exact matched3
  have validators3 : reserved.validators = state.validators := by
    rw [frame3R, frame2, frame1]
  have slot3 : reserved.slot = state.slot := by rw [frame3R, frame2, frame1]
  have currentEpoch3 : getCurrentEpoch reserved = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot3]
  have effectiveSum3 : effectiveBalanceSum reserved = effectiveBalanceSum state := by
    unfold effectiveBalanceSum
    rw [validators3]
  have summedBelow : effectiveBalanceSum state < 2 ^ 64 := by omega
  -- The registry updates keep the balances and the effective balances.
  --
  -- From PQ they also refill the seats, and leave the cursor room for the deposits.
  have withinReserved : reserved.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit; rw [validators3]; exact within
  have firstReserved : (getCurrentEpoch reserved).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
      ceiling := by rw [currentEpoch3]; exact first
  have queuedReserved : (reserved.earliestExitEpoch electra).toNat ≤ ceiling := by
    rw [frame3R, frame2, frame1]; exact queued
  have exitsReserved : ∀ validator ∈ reserved.validators.data,
      validator.exitEpoch ≠ FAR_FUTURE_EPOCH → validator.exitEpoch.toNat ≤ ceiling := by
    rw [validators3]; exact exits
  have roomReserved : ceiling + exitCost preset reserved +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 - 1 := by
    have same : exitCost preset reserved = exitCost preset state := by
      unfold exitCost
      rw [validators3]
    rw [same]
    exact exitRoom
  have carriedReserved : (reserved.exitBalanceToConsume electra).toNat +
      3 * exitChurnCeiling config reserved < 2 ^ 64 := by
    have same : exitChurnCeiling config reserved = exitChurnCeiling config state := by
      unfold exitChurnCeiling
      rw [effectiveSum3]
    rw [same, frame3R, frame2, frame1]
    exact exitCarried
  have cursorReserved : reserved.earliestConsolidationEpoch = state.earliestConsolidationEpoch := by
    rw [frame3R, frame2, frame1]
  obtain ⟨registered, registeredOk, slot4, balances4, effective4⟩ : ∃ registered,
      processRegistryUpdates config reserved = .ok registered ∧
        registered.slot = reserved.slot ∧ registered.balances = reserved.balances ∧
        registered.validators.data.map (·.effectiveBalance) =
          reserved.validators.data.map (·.effectiveBalance) := by
    by_cases pq : .pq ≤ fork
    · -- From PQ the registry updates are the Electra pass alone; the seats follow later.
      obtain ⟨registered, ok, slot, balances, effective, -⟩ :=
        processRegistryUpdates_total_of_pq reserved pq configPositive.churnGloas withinReserved
          (UInt64.pos_iff_ne_zero.mpr positive.increment) minimum maximum ceiling firstReserved
          queuedReserved exitsReserved roomReserved carriedReserved
          (by rw [effectiveSum3]; exact summedBelow)
      exact ⟨registered, ok, slot, balances, effective⟩
    · obtain ⟨registered, ok, -, -, -, slot, balances, effective⟩ :=
        processRegistryUpdates_total_of_electra (config := config) reserved electra
          (Nat.lt_of_not_le pq) configPositive.exitQuotient withinReserved
          (by rw [effectiveSum3]; exact summedBelow)
          (UInt64.pos_iff_ne_zero.mpr positive.increment) minimum maximum ceiling firstReserved
          queuedReserved exitsReserved roomReserved carriedReserved
      exact ⟨registered, ok, slot, balances, effective⟩
  have registeredAction : action config checks .registry reserved = .ok registered :=
    action_cases.mpr registeredOk
  have fields4 := processRegistryUpdates_fields registeredOk
  have load4 : LoadKept reserved registered := loadKeptLaws.epochEdge (by simp) registeredAction
  have frame4 := frame_processRegistryUpdates registeredOk
  obtain ⟨kept4, consolidations4⟩ := processRegistryUpdates_kept registeredOk
  have matched4 := frame4.balancesMatch matchedR
  rw [validators3] at effective4
  have sum4 : effectiveBalanceSum registered = effectiveBalanceSum state :=
    effectiveBalanceSum_eq_of_map effective4
  have size4 : registered.validators.data.size = state.validators.data.size := by
    simpa using congrArg Array.size effective4
  have currentEpoch4 : getCurrentEpoch registered = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot4, slot3]
  have below4 : ∀ validator ∈ registered.validators.data,
      validator.effectiveBalance.toNat < 2 ^ 63 := fun validator member => by
    obtain ⟨old, oldMember, same⟩ := exists_effectiveBalance_of_map effective4 member
    have := effectiveBalance_le_effectiveBalanceSum oldMember
    rw [same] at this
    omega
  have slashings4 : registered.slashings = state.slashings := by
    rw [fields4.1, frame3R, frame2, frame1]
  -- The slashing penalties only lower balances.
  obtain ⟨slashed, slashedOk⟩ := processSlashings_total positive
    (by unfold BeaconState.RegistryWithinLimit; rw [size4]; exact within) matched4
    (by rw [sum4]; exact summedBelow) below4
    (by unfold slashedBalanceSum; rw [slashings4]; exact slashedFits)
    (by unfold slashedBalanceSum; rw [slashings4]; exact slashedProduct)
    (by rw [currentEpoch4]; exact halfway)
    (fun before => absurd electra (Nat.not_le_of_lt before))
  have slashedAction : action config checks .slashings registered = .ok slashed :=
    action_cases.mpr slashedOk
  have frame5 := processSlashings_frame slashedOk
  have matched5 := (frame_processSlashings slashedOk).balancesMatch matched4
  -- The reset of the deposit votes changes only those votes, and Heze skips it.
  obtain ⟨reset, resetOk, frame6⟩ : ∃ reset,
      action config checks .eth1Reset slashed = .ok reset ∧
        reset = { slashed with eth1DataVotes := reset.eth1DataVotes } := by
    by_cases hegota : fork < .hegota
    · obtain ⟨reset, ok⟩ := processEth1DataReset_total (state := slashed) hegota
        (by rw [frame5, slot4, slot3]; exact next)
      exact ⟨reset, action_cases.mpr (by simp only [Edge, hegota, ↓reduceDIte]; exact ok),
        processEth1DataReset_frame ok⟩
    · exact ⟨slashed, action_cases.mpr (by simp only [Edge, hegota, ↓reduceDIte]), rfl⟩
  have supply6 : balanceSum reset + pendingDepositSum reset ≤
      balanceSum reserved + pendingDepositSum reserved := by
    have registry := supply_le_of_action (by simp) registeredAction
    have slashings := supply_le_of_action (by simp) slashedAction
    have votes := supply_le_of_action (by simp) resetOk
    omega
  -- Up to the queues, the registry keeps its size, its effective balances and its credentials.
  have validators6 : reset.validators = registered.validators := by rw [frame6, frame5]
  have size6 : reset.validators.data.size = state.validators.data.size := by
    rw [validators6, size4]
  have currentEpoch6 : getCurrentEpoch reset = getCurrentEpoch state := by
    rw [frame6, frame5]
    exact currentEpoch4
  have sum6 : effectiveBalanceSum reset = effectiveBalanceSum state := by
    unfold effectiveBalanceSum
    rw [validators6]
    exact sum4
  have pending6 : pendingDepositSum reset = pendingDepositSum state := by
    have pending : reset.pendingDeposits = state.pendingDeposits := by
      rw [frame6, frame5]
      exact load4.2.trans (by rw [frame3R, frame2, frame1])
    unfold pendingDepositSum
    rw [pending]
  have finalizedRoom : justified.finalizedCheckpoint.epoch.toNat *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
    have settled1 := UInt64.le_iff_toNat_le.mp
      (UInt64.le_trans finalized1 (getPreviousEpoch_le justified))
    have currentEpoch1 : getCurrentEpoch justified = getCurrentEpoch state := by
      rw [frame1]
      rfl
    rw [currentEpoch1] at settled1
    have perEpoch : 0 < preset.SLOTS_PER_EPOCH.toNat :=
      Nat.pos_of_ne_zero fun zero => positive.slotsPerEpoch (UInt64.toNat_inj.mp zero)
    calc justified.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat
        < (justified.finalizedCheckpoint.epoch.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat := by
          rw [Nat.succ_mul]
          omega
      _ ≤ ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
          preset.SLOTS_PER_EPOCH.toNat := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 ^ 64 := slotRoom
  -- The pending deposits move amounts from the queue to the balances or drop them.
  have load6 : registryLoad reset = registryLoad state := by
    rw [frame6, frame5]
    exact load4.registryLoad_eq.trans (by rw [frame3R, frame2, frame1]; rfl)
  have cursor6 : reset.earliestConsolidationEpoch = registered.earliestConsolidationEpoch := by
    rw [frame6, frame5]
  obtain ⟨deposited, depositedAction, loaded7, matched7, -, -, capped7, frame7, consolidations7,
    effective7, summaries7, effectiveSupply7⟩ :=
    pendingDepositsStage_total reset electra configPositive
    (by rw [load6]; exact loaded)
    (by rw [frame6]; exact matched5)
    (fun altair => by
      rw [frame6, frame5]
      show (registered.previousEpochParticipation altair).data.size = _ ∧
        (registered.currentEpochParticipation altair).data.size = _
      rw [fields4.2.1, fields4.2.2.1, load4.1, frame3R, frame2, frame1]
      exact sized altair)
    (fun altair => by
      rw [frame6, frame5]
      show (registered.inactivityScores altair).data.size = _
      rw [fields4.2.2.2.1, load4.1, frame3R, scoresSize2, frame2, frame1]
      exact scoresMatch altair)
    (by
      unfold EffectiveBalancesCapped
      rw [validators6]
      intro validator member
      obtain ⟨old, oldMember, -, same, credentials, -⟩ :=
        kept4.exists_of_mem (Nat.le_of_eq load4.1) member
      rw [validators3] at oldMember
      have := capped old oldMember
      -- The registry keeps the credentials, so it keeps the cap law.
      rw [same, capBoundAt_congr (v := old)
        (by
          unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance
            hasCompoundingWithdrawalCredential
          rw [credentials])
        (by unfold hasCompoundingWithdrawalCredential; rw [credentials])]
      exact UInt64.le_trans this (withdrawalMaxEffectiveBalance_le_capBoundAt old))
    (by omega) (by rw [sum6]; exact tripled)
    (by
      rw [frame6, frame5]
      show (registered.depositBalanceToConsume electra).toNat + _ < _
      rw [fields4.2.2.2.2.2.2, frame3R, frame2, frame1]
      exact depositCarried)
    (by rw [currentEpoch6]; exact epochNext)
    (by
      rw [frame6, frame5]
      show registered.finalizedCheckpoint.epoch.toNat * _ < _
      rw [frame4.finalized, frame3R, frame2]
      exact finalizedRoom)
    (by rw [currentEpoch6]; omega)
  have effective7 := effective7 (by rw [validators6]; exact below4)
  have supply7 := supply_le_of_action (by simp) depositedAction
  have size7 := frame7.registryGrows
  have epoch7 : getCurrentEpoch deposited = getCurrentEpoch reset := by
    simp only [getCurrentEpoch, frame7.slot]
  have size7Load : deposited.validators.data.size ≤ registryLoad state := by
    have edge := action_cases.mp depositedAction
    simp only [Edge, electra, ↓reduceDIte] at edge
    exact Nat.le_trans (Nat.le_add_right _ _)
      ((processPendingDepositsAtFork_registryLoad_le edge).trans (Nat.le_of_eq load6))
  -- The pending consolidations move balances between validators of the registry.
  obtain ⟨consolidated, consolidatedOk⟩ := processPendingConsolidations_total deposited electra
    matched7 (by omega)
    (by
      rw [consolidations7, frame6, frame5]
      intro consolidation member
      change consolidation ∈ (registered.pendingConsolidations electra).data at member
      rw [consolidations4, frame3R, frame2, frame1] at member
      have := inside consolidation member
      omega)
    (by rw [epoch7, currentEpoch6]; exact epochNext)
    (fun pq validator member => by
      -- From PQ each cap law is at most the PQ cap, below `2^63` (`raiseRoom`).
      refine ⟨capped7 validator member, ?_⟩
      have maxLe : (capBoundAt preset fork validator).toNat ≤
          (capMaxAt preset .pq).toNat := by
        have := UInt64.le_iff_toNat_le.mp
          (capBoundAt_le_capMaxAt order fork validator)
        have self : Fork.pq ≤ Fork.pq := by decide
        simpa only [capMaxAt, pq, self, ↓reduceIte] using this
      have := raiseRoom pq
      omega)
  have consolidatedAction :
      action config checks .pendingConsolidations deposited = .ok consolidated :=
    action_cases.mpr (by simp only [Edge, electra, ↓reduceDIte]; exact consolidatedOk)
  have fields8 := processPendingConsolidations_fields consolidatedOk
  have kept8 := processPendingConsolidations_kept consolidatedOk
  have effectiveSupply8 := processPendingConsolidations_effectiveSupply_eq consolidatedOk
  have frame8 := frame_processPendingConsolidations consolidatedOk
  have summaries8 := fields8.2.2.2.2.2.2.1
  -- The pass keeps each effective balance within its largest one, and the size of the registry.
  have capped8 : EffectiveBalancesCapped consolidated :=
    capped_processPendingConsolidations electra consolidatedOk capped7
  have size8 : consolidated.validators.data.size = deposited.validators.data.size := by
    have same := fields8.1.2.2
    rcases Nat.lt_trichotomy consolidated.validators.data.size
      deposited.validators.data.size with lt | eq | gt
    · have := same consolidated.validators.data.size
      simp [Array.getElem?_eq_getElem lt] at this
    · exact eq
    · have := same deposited.validators.data.size
      simp [Array.getElem?_eq_getElem gt] at this
  -- From PQ the seat pass follows: the prune, the seat updates and the exits of unseated entrants.
  --
  -- It keeps the balances, each validator's key, effective balance and credentials, and the size.
  obtain ⟨seated, seatedAction, matchedS, balancesS, sizeS, cappedS, slotS, summariesS, earlyS⟩ :
      ∃ seated, action config checks .seats consolidated = .ok seated ∧ BalancesMatch seated ∧
        seated.balances = consolidated.balances ∧
        seated.validators.data.size = consolidated.validators.data.size ∧
        EffectiveBalancesCapped seated ∧ seated.slot = consolidated.slot ∧
        seated.historicalSummaries = consolidated.historicalSummaries ∧
        (fork < .pq → seated = consolidated) := by
    by_cases pq : Fork.pq ≤ fork
    · have trace : EpochTrace (action config checks) (stagesBefore .seats) state consolidated :=
        .cons (action_cases.mpr justifiedOk)
          (.cons (action_cases.mpr (by simp only [Edge, altair, ↓reduceDIte]; exact inactiveOk))
          (.cons (action_cases.mpr rewardedOk) (.cons reservedOk
          (.cons registeredAction (.cons slashedAction
          (.cons resetOk (.cons depositedAction (.cons consolidatedAction .nil))))))))
      have ran := run_ok_iff.mpr trace
      obtain ⟨ready, room⟩ := seatsReady pq consolidated ran
      have live : getCurrentEpoch state < FAR_FUTURE_EPOCH := by
        rw [UInt64.lt_iff_toNat_lt]
        change _ < 18446744073709551615
        omega
      have held := (RecordsKept.of_prefix pq (holds pq) within.indexable live (by decide) ran).2
      have epochC : getCurrentEpoch consolidated = getCurrentEpoch state := by
        unfold getCurrentEpoch
        rw [frame8.slot, frame7.slot, frame6, frame5, slot4, slot3]
      obtain ⟨firstEpoch, start⟩ : ∃ firstEpoch,
          computeActivationExitEpoch preset (getCurrentEpoch consolidated) = .ok firstEpoch :=
        ⟨((getCurrentEpoch consolidated).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat).toUInt64,
          computeActivationExitEpoch_ok_iff.mpr ⟨by rw [epochC]; omega, by
            change (_ % 2 ^ 64) = _
            rw [epochC]
            exact Nat.mod_eq_of_lt (by omega)⟩⟩
      have withinC : consolidated.RegistryWithinLimit := by
        unfold registryLoad at loaded7
        unfold BeaconState.RegistryWithinLimit
        rw [size8]
        omega
      have matched8 := frame8.balancesMatch matched7
      have fundedC : balanceSum consolidated < 2 ^ 63 := by
        have := kept8.2
        omega
      obtain ⟨pruned, between, after, prunedOk, betweenOk, afterOk, slot, -, -, -⟩ :=
        seatPass_total_of_pq consolidated pq configPositive.consolidationChurn withinC ready
          (by rw [epochC]; omega) (by rw [epochC]; exact live) held matched8 fundedC start
          (remaining := 0) (by have := room firstEpoch start; omega)
      obtain ⟨kept, balances, -⟩ := seatPass_kept prunedOk betweenOk afterOk
      have sizes := sameSizes_seatPass prunedOk betweenOk afterOk
      have summaries := (seatPass_fields prunedOk betweenOk afterOk).2.2.2.2.2.1
      refine ⟨after, action_cases.mpr (by
          simp only [Edge, pq, ↓reduceDIte]
          exact ⟨pruned, between, prunedOk, betweenOk, afterOk⟩),
        ?_, balances, sizes.1, ?_, slot, summaries,
        fun early => absurd pq (Nat.not_le_of_lt early)⟩
      · unfold BalancesMatch at matched8 ⊢
        rw [balances, sizes.1]
        exact matched8
      · intro validator member
        obtain ⟨old, oldMember, same⟩ :=
          kept.exists_of_mem (Nat.le_of_eq sizes.1) member
        obtain ⟨-, effective, credentials, -⟩ := same
        have := capped8 old oldMember
        -- The seat pass keeps the credentials, so it keeps the cap law.
        rw [effective, capBoundAt_congr (v := old)
          (by
            unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance
              hasCompoundingWithdrawalCredential
            rw [credentials])
          (by unfold hasCompoundingWithdrawalCredential; rw [credentials])]
        exact this
    · refine ⟨consolidated, action_cases.mpr (by simp only [Edge, pq, ↓reduceDIte]),
        frame8.balancesMatch matched7, rfl, rfl, capped8, rfl, rfl, fun _ => rfl⟩
  -- From Gloas the payments to builders change only their own queues.
  obtain ⟨paid, paidAction, validators9, balances9, slot9, summaries9⟩ : ∃ paid,
      action config checks .payments seated = .ok paid ∧
        paid.validators = seated.validators ∧ paid.balances = seated.balances ∧
        paid.slot = seated.slot ∧
        paid.historicalSummaries = seated.historicalSummaries := by
    by_cases gloas : Fork.glamsterdam ≤ fork
    · -- The quorum reads the total active balance of the state the pass reaches.
      obtain ⟨paidTotal, paidTotalOk⟩ : ∃ paidTotal,
          getTotalActiveBalance seated = .ok paidTotal := by
        by_cases pq : Fork.pq ≤ fork
        · -- From PQ the steps before the payments keep the total active balance.
          have trace : EpochTrace (action config checks) prefixStages state seated :=
            .cons (action_cases.mpr justifiedOk)
              (.cons (action_cases.mpr (by simp only [Edge, altair, ↓reduceDIte]; exact inactiveOk))
              (.cons (action_cases.mpr rewardedOk) (.cons reservedOk
              (.cons registeredAction (.cons slashedAction
              (.cons resetOk (.cons depositedAction (.cons consolidatedAction
              (.cons seatedAction .nil)))))))))
          exact ⟨total, (EpochTrace.totalActive_eq_of_pq (holds pq) within.indexable (by decide)
            trace).trans active⟩
        · -- Before PQ the pass keeps the sum of the effective balances.
          have summed : effectiveBalanceSum seated < 2 ^ 64 := by
            rw [earlyS (Nat.lt_of_not_le pq), effectiveSupply8.1.1 (Nat.lt_of_not_le pq)]
            omega
          obtain ⟨paidTotal, paidTotalOk, -, -⟩ := getTotalActiveBalance_exists_ok
            (by
              unfold registryLoad at loaded7
              unfold BeaconState.RegistryWithinLimit
              rw [sizeS, size8]
              omega)
            summed
          exact ⟨paidTotal, paidTotalOk⟩
      obtain ⟨paid, ok⟩ : ∃ paid, processBuilderPendingPayments seated gloas = .ok paid := by
        -- At least six slots per epoch make the quorum multiplication fit in 64 bits.
        have quorum := getBuilderPaymentQuorumThreshold_of_total paidTotalOk (slots gloas)
        simp only [processBuilderPendingPayments, quorum, bind, Except.bind, pure, Except.pure]
        exact ⟨_, rfl⟩
      have same := processBuilderPendingPayments_eq ok
      refine ⟨paid, action_cases.mpr (by simp only [Edge, gloas, ↓reduceDIte]; exact ok),
        ?_, ?_, ?_, ?_⟩ <;> rw [same]
    · exact ⟨seated, action_cases.mpr (by simp only [Edge, gloas, ↓reduceDIte]),
        rfl, rfl, rfl, rfl⟩
  -- The effective balances move toward the balances, which stay below the supply.
  have matched9 : BalancesMatch paid := by
    unfold BalancesMatch
    rw [balances9, validators9]
    exact matchedS
  obtain ⟨updated, updatedOk⟩ := processEffectiveBalanceUpdates_total bands matched9
    (by
      rw [balances9]
      intro balance member
      obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
      have := balance_le_balanceSum seated inside
      have := kept8.2
      have : balanceSum seated = balanceSum consolidated := by
        unfold balanceSum
        rw [balancesS]
      omega)
    (by
      rw [validators9]
      intro validator member
      by_cases pq : Fork.pq ≤ fork
      · -- From PQ each effective balance is within the largest one, below `2^63`.
        have := Nat.le_trans (UInt64.le_iff_toNat_le.mp (cappedS validator member))
          (capBoundAt_le_drawCap order validator)
        have room := raiseRoom pq
        have self : Fork.pq ≤ Fork.pq := by decide
        simp only [drawCap_eq_capMaxAt, capMaxAt, pq, self, ↓reduceIte] at this room ⊢
        omega
      · rw [earlyS (Nat.lt_of_not_le pq), fields8.1.1 (Nat.lt_of_not_le pq)] at member
        exact effective7 validator member)
  have frame10 := processEffectiveBalanceUpdates_frame updatedOk
  -- Each effective balance stays or moves to at most its largest one, so to the cap of the draws.
  have capped10 : ∀ validator ∈ updated.validators.data,
      validator.effectiveBalance.toNat ≤ drawCap preset fork := by
    intro validator member
    obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
    have insidePaid : i < paid.validators.data.size := by
      rw [← (sameSizes_processEffectiveBalanceUpdates updatedOk).1]
      exact inside
    obtain ⟨cap, effectiveBalance, capCases, -, read, computed⟩ :=
      processEffectiveBalanceUpdates_effectiveBalance_eq_cap updatedOk
        (Array.getElem?_eq_getElem insidePaid)
        (Array.getElem?_eq_getElem (by rw [matched9]; exact insidePaid))
    rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at read
    rw [read]
    have old := Nat.le_trans (UInt64.le_iff_toNat_le.mp (cappedS paid.validators.data[i] (by
        rw [← validators9]
        exact Array.getElem_mem insidePaid)))
      (capBoundAt_le_drawCap order paid.validators.data[i])
    rcases updatedEffectiveBalance_eq_or_le computed with same | ⟨-, le⟩
    · rw [same]
      exact old
    · -- From PQ a frozen cap is the old effective balance; otherwise the largest one.
      rcases capCases with frozen | largest
      · rw [frozen] at le
        exact Nat.le_trans (UInt64.le_iff_toNat_le.mp le) old
      · rw [largest] at le
        exact Nat.le_trans (UInt64.le_iff_toNat_le.mp le)
          (withdrawalMaxEffectiveBalance_le_drawCap order _)
  have size10 : updated.validators.data.size ≤ registryLoad state := by
    rw [(sameSizes_processEffectiveBalanceUpdates updatedOk).1, validators9, sizeS, size8]
    exact size7Load
  have slot10 : updated.slot = state.slot := by
    rw [frame10, slot9, slotS, frame8.slot, frame7.slot, frame6, frame5, slot4, slot3]
  have summaries10 : updated.historicalSummaries = state.historicalSummaries := by
    rw [frame10, summaries9, summariesS, summaries8, summaries7, frame6, frame5]
    show registered.historicalSummaries = _
    rw [fields4.2.2.2.2.2.1, frame3R, frame2, frame1]
  -- The resets and the update of the summaries need only a next slot.
  obtain ⟨cleared, clearedOk⟩ := processSlashingsReset_total (state := updated)
    (by rw [slot10]; exact next)
  obtain ⟨_, _, _, _, frame11⟩ := processSlashingsReset_eq clearedOk
  obtain ⟨mixed, mixedOk⟩ := processRandaoMixesReset_total (state := cleared)
    (by rw [frame11]; exact slot10 ▸ next)
  obtain ⟨_, _, _, _, _, _, frame12⟩ := processRandaoMixesReset_eq mixedOk
  obtain ⟨rooted, rootedOk⟩ := processHistoricalSummariesUpdate_total (state := mixed) capella
    (by rw [frame12, frame11]; exact slot10 ▸ next)
    (by rw [frame12, frame11, summaries10]; exact summariesRoom)
  obtain ⟨slot13, validators13⟩ : rooted.slot = state.slot ∧
      rooted.validators = updated.validators := by
    obtain ⟨-, kept⟩ := processHistoricalSummariesUpdate_eq rootedOk
    split at kept
    · obtain ⟨_, _, _, _, _, rest⟩ := kept
      have slot : rooted.slot = mixed.slot := by rw [← rest]
      have validators : rooted.validators = mixed.validators := by rw [← rest]
      rw [slot, validators, frame12, frame11, slot10]
      exact ⟨rfl, rfl⟩
    · rw [kept, frame12, frame11, slot10]
      exact ⟨rfl, rfl⟩
  -- The rotation of the flags keeps the slot, which the draws then read.
  let flagged := processParticipationFlagUpdates rooted altair
  have currentEpochFlagged : getCurrentEpoch flagged = getCurrentEpoch state := by
    simp only [getCurrentEpoch, show flagged.slot = rooted.slot from rfl, slot13]
  have readyTrace : EpochTrace (action config checks) readyStages state flagged :=
    .cons (action_cases.mpr justifiedOk)
      (.cons (action_cases.mpr (by simp only [Edge, altair, ↓reduceDIte]; exact inactiveOk))
      (.cons (action_cases.mpr rewardedOk) (.cons reservedOk
      (.cons registeredAction (.cons slashedAction
      (.cons resetOk (.cons depositedAction (.cons consolidatedAction
      (.cons seatedAction (.cons paidAction
      (.cons (action_cases.mpr updatedOk) (.cons (action_cases.mpr clearedOk)
      (.cons (action_cases.mpr mixedOk)
      (.cons (action_cases.mpr (by simp only [Edge, capella, ↓reduceDIte]; exact rootedOk))
      (.cons (action_cases.mpr (by simp only [Edge, altair, ↓reduceDIte, flagged]))
        .nil)))))))))))))))
  -- The sync committee is drawn at the end of a period, from the state the steps reach.
  have validatorsFlagged : flagged.validators = updated.validators := validators13
  -- Before PQ the sync committee is drawn at the end of a period; from PQ the step is skipped.
  obtain ⟨synced, syncedOk, validatorsSyncedFlagged, slotSynced⟩ : ∃ synced,
      action config checks .syncCommittees flagged = .ok synced ∧
        synced.validators = flagged.validators ∧ synced.slot = flagged.slot := by
    by_cases during : .altair ≤ fork ∧ fork < .pq
    · obtain ⟨synced, ok⟩ := processSyncCommitteeUpdates_ok during
        (by rw [currentEpochFlagged]; omega) lookahead (members during.2)
        (fun boundary => by
          have boundary :
              (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0 := by
            rw [← currentEpochFlagged]; exact boundary
          have ran := run_ok_iff.mpr readyTrace
          have fewFlagged : flagged.validators.data.size ≤ 2 ^ 40 := by
            rw [validatorsFlagged]
            omega
          refine ⟨keys during.2 boundary flagged ran, fewFlagged, ?_⟩
          rw [currentEpochFlagged]
          exact syncEnds during.2 boundary flagged ran (by rw [validatorsFlagged]; exact capped10)
            fewFlagged
            (by
              rw [validatorsFlagged]
              exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ size10) (syncRoom during.2)))
      refine ⟨synced,
        action_cases.mpr (by simp only [Edge, during, and_self, ↓reduceDIte]; exact ok), ?_⟩
      unfold processSyncCommitteeUpdates at ok
      simp only [bind, Except.bind, pure, Except.pure] at ok
      repeat' (split at ok <;> try cases ok)
      all_goals exact ⟨rfl, rfl⟩
    · exact ⟨flagged, action_cases.mpr (by simp only [Edge, during, ↓reduceDIte]), rfl, rfl⟩
  have validatorsSynced : synced.validators = updated.validators := by
    rw [validatorsSyncedFlagged, validatorsFlagged]
  have syncedTrace : EpochTrace (action config checks) (readyStages ++ [.syncCommittees])
      state synced :=
    append_iff.mpr ⟨flagged, readyTrace, .cons syncedOk .nil⟩
  have currentEpochSynced : getCurrentEpoch synced = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slotSynced]
    exact currentEpochFlagged
  -- From Fulu the lookahead of the proposers moves by one epoch.
  obtain ⟨moved, movedOk, slotMoved, validatorsMoved⟩ : ∃ moved,
      action config checks .proposerLookahead synced = .ok moved ∧ moved.slot = synced.slot ∧
        moved.validators = synced.validators := by
    by_cases fulu : Fork.fusaka ≤ fork
    · have fewSynced : synced.validators.data.size ≤ 2 ^ 40 := by
        rw [validatorsSynced]
        omega
      obtain ⟨moved, ok, same⟩ := processProposerLookahead_ok fulu
        (by rw [currentEpochSynced]; exact seedRoom) lookahead
        (by rw [currentEpochSynced]; exact slotRoom)
        (by
          rw [currentEpochSynced]
          exact ⟨fewSynced, proposersEnd fulu synced (run_ok_iff.mpr syncedTrace)
            (by rw [validatorsSynced]; exact capped10) fewSynced⟩)
      exact ⟨moved, action_cases.mpr (by simp only [Edge, fulu, ↓reduceDIte]; exact ok),
        by rw [same], by rw [same]⟩
    · exact ⟨synced, action_cases.mpr (by simp only [Edge, fulu, ↓reduceDIte]), rfl, rfl⟩
  have movedTrace : EpochTrace (action config checks)
      (readyStages ++ [.syncCommittees, .proposerLookahead]) state moved := by
    obtain ⟨middle, ready, last⟩ := append_iff.mp syncedTrace
    exact append_iff.mpr ⟨middle, ready, by
      obtain _ | ⟨first, rest⟩ := last
      cases rest
      exact .cons first (.cons movedOk .nil)⟩
  have currentEpochMoved : getCurrentEpoch moved = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slotMoved]
    exact currentEpochSynced
  -- From Gloas the window of the payload committees moves by one epoch.
  obtain ⟨windowed, windowedOk⟩ : ∃ windowed,
      action config checks .ptcWindow moved = .ok windowed := by
    by_cases gloas : Fork.glamsterdam ≤ fork
    · obtain ⟨windowed, ok, -⟩ := processPtcWindow_ok gloas
        (by rw [currentEpochMoved]; exact seedRoom) lookahead
        (by rw [currentEpochMoved]; exact gloasRoom gloas) positive.slotsPerEpoch
        (by
          rw [currentEpochMoved]
          have size : moved.validators.data.size ≤ registryLoad state := by
            rw [validatorsMoved, validatorsSynced]
            exact size10
          obtain ⟨ptcFits, committeeFits⟩ := ptcRoom gloas
          have fewMoved : moved.validators.data.size ≤ 2 ^ 40 := by omega
          refine ⟨ptcEnd gloas moved (run_ok_iff.mpr movedTrace) ?_ fewMoved
            (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ size) ptcFits),
            ptcUnique gloas moved (run_ok_iff.mpr movedTrace), fewMoved,
            Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ size))
              committeeFits⟩
          rw [validatorsMoved, validatorsSynced]
          exact capped10)
      exact ⟨windowed, action_cases.mpr (by simp only [Edge, gloas, ↓reduceDIte]; exact ok)⟩
    · exact ⟨moved, action_cases.mpr (by simp only [Edge, gloas, ↓reduceDIte])⟩
  -- From PQ the expired preregistrations are dropped; before PQ the stage keeps the state.
  obtain ⟨expired, expiredOk⟩ : ∃ expired,
      action config checks .preregistrationExpiry windowed = .ok expired := by
    by_cases pq : Fork.pq ≤ fork
    · exact ⟨processPreregistrationExpiry windowed pq,
        action_cases.mpr (by simp only [Edge, pq, ↓reduceDIte])⟩
    · exact ⟨windowed, action_cases.mpr (by simp only [Edge, pq, ↓reduceDIte])⟩
  refine ⟨expired, ?_⟩
  have whole : epochStages = readyStages ++
      [.syncCommittees, .proposerLookahead, .ptcWindow, .preregistrationExpiry] := rfl
  rw [processEpoch_eq_run, whole]
  obtain ⟨middle, ready, last⟩ := append_iff.mp movedTrace
  obtain _ | ⟨first, rest⟩ := last
  obtain _ | ⟨second, rest⟩ := rest
  cases rest
  exact run_ok_iff.mpr (append_iff.mpr ⟨middle, ready,
    .cons first (.cons second (.cons windowedOk (.cons expiredOk .nil)))⟩)

/-- From Electra, the epoch transition succeeds under bounds on the state.

The vectors of slashed balances and of mixes are not empty. -/
theorem processEpoch_total_of_electra {config : Config} {checks : SignatureChecks}
    {cap budget scoreBound ceiling : Nat}
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    (electra : .pectra ≤ fork) (beforePq : fork < .pq)
    -- The divisors of the preset and the configuration are positive.
    (positive : preset.DivisorsPositive) (configPositive : config.DivisorsPositive)
    -- The block roots reach the previous epoch, and the hysteresis bands fit.
    (roots : preset.RootsReachPreviousEpoch) (bands : preset.HysteresisBandsBelow)
    -- The rewards fit for the budget and an inactivity bound plus the bias.
    (fit : RewardsFit preset config cap budget
      (scoreBound + config.INACTIVITY_SCORE_BIAS.toNat))
    -- The ceiling on the balances after the rewards is below `2^63`.
    (half : preset.rewardsCeiling budget cap < 2 ^ 63)
    -- The cap bounds the largest effective balance of each validator.
    (capFits : ∀ validator, (withdrawalMaxEffectiveBalance preset fork validator).toNat ≤ cap)
    -- The seed lookahead is shorter than the history of mixes, and a sync committee is not empty.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (members : preset.SYNC_COMMITTEE_SIZE ≠ 0)
    -- The step runs at the last slot of an epoch.
    (last : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The slot plus the slots of the history of roots fits in 64 bits.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The current epoch plus the seed lookahead, one and the length of the mixes fits in 64 bits.
    (seedRoom : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The first slot of the epoch two past the seed lookahead is at most `2^64`.
    (slotRoom : ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
      preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    -- From Gloas it is below `2^64`, so the window move fits the slot after the drawn epoch.
    (gloasRoom : .glamsterdam ≤ fork →
      ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
        preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The validators plus the pending deposits are within the limit of the registry.
    (loaded : registryLoad state ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- There is one balance, one flag set and one score per validator.
    (matched : BalancesMatch state)
    (sized : ParticipationMatches state) (scoresMatch : InactivityScoresMatch state)
    -- Each effective balance is at most the largest one its credentials allow.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork validator)
    -- The sum of the effective balances is at most the budget.
    (summed : effectiveBalanceSum state ≤ budget)
    -- That sum plus one increment, times three, fits in 64 bits.
    (tripled : 3 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + effectiveBalanceSum state) < 2 ^ 64)
    -- Each balance is at most the budget.
    (funded : ∀ balance ∈ state.balances.data, balance.toNat ≤ budget)
    -- Each inactivity score is at most the bound, and that bound plus the bias fits in 64 bits.
    (scored : ∀ score ∈ (state.inactivityScores (Nat.le_trans (by decide) electra)).data,
      score.toNat ≤ scoreBound)
    (scoreRoom : scoreBound + config.INACTIVITY_SCORE_BIAS.toNat < 2 ^ 64)
    -- The total active balance and the balance behind each flag of the previous epoch are computed.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state (Nat.le_trans (by decide) electra)
          flagIndex.val.toUInt64 (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- No flag of the previous epoch was set by more balance than is active now.
    --
    -- That is an assumption, not a consequence of validity, and the issuance bound needs it.
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    -- The balances plus the pending deposits plus the issuance bound are below `2^63`.
    (supply : balanceSum state + pendingDepositSum state + preset.epochIssuance total.toNat <
      2 ^ 63)
    -- The checkpoints are in order, and the current justified epoch is at most the previous epoch.
    (ordered : CheckpointsOrdered state) (settled : JustifiedSettled state)
    -- An epoch bounds the first activation epoch.
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    -- It also bounds the end of the exit queue.
    (queued : (state.earliestExitEpoch electra).toNat ≤ ceiling)
    -- It also bounds every finite exit epoch.
    (exits : ∀ validator ∈ state.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ ceiling)
    -- Add to that epoch the cost of the exits not yet started and the withdrawability delay.
    --
    -- The sum is below `2^64 - 1`.
    (exitRoom : ceiling + exitCost preset state +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 - 1)
    -- The least churn and the largest shared churn are each at least one increment.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    -- The churn carried for exits plus three times its ceiling fits in 64 bits.
    (exitCarried : (state.exitBalanceToConsume electra).toNat + 3 * exitChurnCeiling config state <
      2 ^ 64)
    -- The churn carried for deposits plus its cap fits in 64 bits.
    (depositCarried :
      (state.depositBalanceToConsume electra).toNat + depositChurnCap config fork < 2 ^ 64)
    -- Both indices of every queued consolidation are in the registry.
    (inside : ∀ consolidation ∈ (state.pendingConsolidations electra).data,
      consolidation.sourceIndex.toNat < state.validators.data.size ∧
        consolidation.targetIndex.toNat < state.validators.data.size)
    -- The slashed balances fit, and so does their sum times the multiplier.
    (slashedFits : slashedBalanceSum state < 2 ^ 64)
    (slashedProduct : slashedBalanceSum state *
      (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat < 2 ^ 64)
    -- The current epoch plus half the length of the vector of slashed balances fits too.
    (halfway : (getCurrentEpoch state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      2 ^ 64)
    -- The list of history summaries has room for one more.
    (summariesRoom : (state.historicalSummaries (Nat.le_trans (by decide) electra)).data.size <
      preset.HISTORICAL_ROOTS_LIMIT.toNat)
    -- From Gloas an epoch has at least six slots.
    (slots : .glamsterdam ≤ fork → 6 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The caps of the preset are ordered.
    (order : CapOrder preset)
    -- The validators plus the pending deposits number at most `2^40`.
    (few : registryLoad state ≤ 2 ^ 40)
    -- That number times the size of a sync committee fits in 64 bits.
    (syncRoom : preset.SYNC_COMMITTEE_SIZE.toNat * registryLoad state < 2 ^ 64)
    -- From Gloas, so does that number times the size of a payload committee at the fork.
    --
    -- From Gloas, so does it times the committees per slot plus one, times the slots of an epoch.
    (ptcRoom : .glamsterdam ≤ fork →
      (ptcSize preset fork).toNat * registryLoad state < 2 ^ 64 ∧
      registryLoad state * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- When the next epoch starts a sync committee period, take the state reached before that draw.
    --
    -- Every key of that state must pass validation.
    (keys : (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0 →
      ∀ ready, run (action config checks) readyStages state = .ok ready →
        ∀ validator ∈ ready.validators.data,
          ∃ point, Cryptography.Bls.G1.keyValidatePoint validator.pubkey.bytes = .ok point)
    -- Each draw must end on the state it reads, under the bounds of the draw.
    --
    -- No bound on the state makes a draw end, so that is assumed.
    --
    -- Each draw also needs a validator at its cap, which the steps take as an assumption.
    --
    -- The sync committees, which PQ removes, are drawn only before PQ.
    (syncEnds : fork < .pq →
      (getCurrentEpoch state + 1) % preset.EPOCHS_PER_SYNC_COMMITTEE_PERIOD = 0 →
      ∀ ready, run (action config checks) readyStages state = .ok ready →
        (∀ validator ∈ ready.validators.data,
          validator.effectiveBalance.toNat ≤ drawCap preset fork) →
        ready.validators.data.size ≤ 2 ^ 40 →
        preset.SYNC_COMMITTEE_SIZE.toNat * ready.validators.data.size < 2 ^ 64 →
        SyncDrawEnds ready (getCurrentEpoch state + 1))
    -- The other two draws are for the epoch one past the seed lookahead, from Fulu and from Gloas.
    (proposersEnd : .fusaka ≤ fork → ∀ synced,
      run (action config checks) (readyStages ++ [.syncCommittees]) state = .ok synced →
        (∀ validator ∈ synced.validators.data,
          validator.effectiveBalance.toNat ≤ drawCap preset fork) →
        synced.validators.data.size ≤ 2 ^ 40 →
        ProposersDrawEnd synced (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1))
    (ptcEnd : .glamsterdam ≤ fork → ∀ moved,
      run (action config checks) (readyStages ++ [.syncCommittees, .proposerLookahead]) state =
          .ok moved →
        (∀ validator ∈ moved.validators.data,
          validator.effectiveBalance.toNat ≤ drawCap preset fork) →
        moved.validators.data.size ≤ 2 ^ 40 →
        (ptcSize preset fork).toNat * moved.validators.data.size < 2 ^ 64 →
        PtcDrawsEnd moved (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1)) :
    ∃ after, processEpoch config checks state = .ok after := by
  apply processEpoch_total_core electra (fun pq => absurd pq (Nat.not_le_of_lt beforePq))
    (seatsReady := fun pq => absurd pq (Nat.not_le_of_lt beforePq))
    (supply := by
      have := reserveIssuanceAt_of_lt_pq (preset := preset) (config := config) (state := state)
        beforePq
      omega)
    (active := active) (weighed := weighed) (keys := fun _ => keys)
    (syncEnds := fun _ => syncEnds beforePq) (members := fun _ => members)
    (syncRoom := fun _ => syncRoom)
    (ptcUnique := fun _ moved _ => moved.attesterRecordsUnique_of_lt beforePq)
    (holds := fun pq => absurd pq (Nat.not_le_of_lt beforePq))
    (raiseRoom := fun pq => absurd pq (Nat.not_le_of_lt beforePq))
  all_goals assumption

/-- From PQ, the epoch transition succeeds under bounds on the state and the room of the seat pass.

The bounds are those of `processEpoch_total_of_electra`, without the draws of the sync committee.

The supply bound adds the reserve issuance, and `SeatsReady` gives the seat pass its room.

The payload committees read unique attester records, which `RecordsKept.of_prefix` gives. -/
theorem processEpoch_total_of_pq_records {config : Config} {checks : SignatureChecks}
    {budget scoreBound ceiling : Nat}
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    (pq : .pq ≤ fork)
    -- The divisors of the preset and the configuration are positive.
    (positive : preset.DivisorsPositive) (configPositive : config.DivisorsPositive)
    -- The block roots reach the previous epoch, and the hysteresis bands fit.
    (roots : preset.RootsReachPreviousEpoch) (bands : preset.HysteresisBandsBelow)
    -- The rewards fit for the budget and an inactivity bound plus the bias.
    (fit : RewardsFit preset config preset.largestEffectiveBalance budget
      (scoreBound + config.INACTIVITY_SCORE_BIAS.toNat))
    -- The ceiling on the balances after the rewards is below `2^63`.
    (half : preset.rewardsCeiling budget < 2 ^ 63)
    -- The seed lookahead is shorter than the history of mixes.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The step runs at the last slot of an epoch.
    (last : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The slot plus the slots of the history of roots fits in 64 bits.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The current epoch plus the seed lookahead, one and the length of the mixes fits in 64 bits.
    (seedRoom : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The first slot of the epoch two past the seed lookahead is below `2^64`.
    (slotRoom : ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The validators plus the pending deposits are within the limit of the registry.
    (loaded : registryLoad state ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- There is one balance, one flag set and one score per validator.
    (matched : BalancesMatch state)
    (sized : ParticipationMatches state) (scoresMatch : InactivityScoresMatch state)
    -- Each effective balance is at most the largest one its credentials allow.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork validator)
    -- The sum of the effective balances is at most the budget.
    (summed : effectiveBalanceSum state ≤ budget)
    -- That sum plus one increment, times three, fits in 64 bits.
    (tripled : 3 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + effectiveBalanceSum state) < 2 ^ 64)
    -- Each balance is at most the budget.
    (funded : ∀ balance ∈ state.balances.data, balance.toNat ≤ budget)
    -- Each inactivity score is at most the bound, and that bound plus the bias fits in 64 bits.
    (scored : ∀ score ∈ (state.inactivityScores (Nat.le_trans (by decide) pq)).data,
      score.toNat ≤ scoreBound)
    (scoreRoom : scoreBound + config.INACTIVITY_SCORE_BIAS.toNat < 2 ^ 64)
    -- The total active balance and the balance behind each flag of the previous epoch are computed.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state (Nat.le_trans (by decide) pq)
          flagIndex.val.toUInt64 (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- No flag of the previous epoch was set by more balance than is active now.
    --
    -- That is an assumption, not a consequence of validity, and the issuance bound needs it.
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    -- The balances plus the pending deposits plus the issuance bound are below `2^63`.
    --
    -- From PQ the reserve issuance is added to that bound.
    (supply : balanceSum state + pendingDepositSum state + preset.epochIssuance total.toNat +
      preset.reserveIssuanceAt config state < 2 ^ 63)
    -- The checkpoints are in order, and the current justified epoch is at most the previous epoch.
    (ordered : CheckpointsOrdered state) (settled : JustifiedSettled state)
    -- An epoch bounds the first activation epoch.
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    -- It also bounds the end of the exit queue.
    (queued : (state.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat ≤ ceiling)
    -- It also bounds every finite exit epoch.
    (exits : ∀ validator ∈ state.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ ceiling)
    -- Add to that epoch the cost of the exits not yet started and the withdrawability delay.
    --
    -- The sum is below `2^64 - 1`.
    (exitRoom : ceiling + exitCost preset state +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 - 1)
    -- The least churn and the largest shared churn are each at least one increment.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    -- The churn carried for exits plus three times its ceiling fits in 64 bits.
    (exitCarried : (state.exitBalanceToConsume (Nat.le_trans (by decide) pq)).toNat +
      3 * exitChurnCeiling config state <
      2 ^ 64)
    -- The churn carried for deposits plus its cap fits in 64 bits.
    (depositCarried :
      (state.depositBalanceToConsume (Nat.le_trans (by decide) pq)).toNat +
        depositChurnCap config fork < 2 ^ 64)
    -- Both indices of every queued consolidation are in the registry.
    (inside : ∀ consolidation ∈ (state.pendingConsolidations (Nat.le_trans (by decide) pq)).data,
      consolidation.sourceIndex.toNat < state.validators.data.size ∧
        consolidation.targetIndex.toNat < state.validators.data.size)
    -- The slashed balances fit, and so does their sum times the multiplier.
    (slashedFits : slashedBalanceSum state < 2 ^ 64)
    (slashedProduct : slashedBalanceSum state *
      (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat < 2 ^ 64)
    -- The current epoch plus half the length of the vector of slashed balances fits too.
    (halfway : (getCurrentEpoch state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      2 ^ 64)
    -- The list of history summaries has room for one more.
    (summariesRoom : (state.historicalSummaries (Nat.le_trans (by decide) pq)).data.size <
      preset.HISTORICAL_ROOTS_LIMIT.toNat)
    -- From Gloas an epoch has at least six slots.
    (slots : .glamsterdam ≤ fork → 6 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The caps of the preset are ordered.
    (order : CapOrder preset)
    -- The validators plus the pending deposits number at most `2^40`.
    (few : registryLoad state ≤ 2 ^ 40)
    -- From Gloas, so does that number times the size of a payload committee.
    --
    -- From Gloas, so does it times the committees per slot plus one, times the slots of an epoch.
    (ptcRoom : .glamsterdam ≤ fork → (ptcSize preset fork).toNat * registryLoad state < 2 ^ 64 ∧
      registryLoad state * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The other two draws are for the epoch one past the seed lookahead, from Fulu and from Gloas.
    (proposersEnd : .fusaka ≤ fork → ∀ synced,
      run (action config checks) (readyStages ++ [.syncCommittees]) state = .ok synced →
        (∀ validator ∈ synced.validators.data,
          validator.effectiveBalance.toNat ≤ drawCap preset fork) →
        synced.validators.data.size ≤ 2 ^ 40 →
        ProposersDrawEnd synced (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1))
    (ptcEnd : .glamsterdam ≤ fork → ∀ moved,
      run (action config checks) (readyStages ++ [.syncCommittees, .proposerLookahead]) state =
          .ok moved →
        (∀ validator ∈ moved.validators.data,
          validator.effectiveBalance.toNat ≤ drawCap preset fork) →
        moved.validators.data.size ≤ 2 ^ 40 →
        (ptcSize preset fork).toNat * moved.validators.data.size < 2 ^ 64 →
        PtcDrawsEnd moved (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1))
    -- The attester records are unique, and each follows the activation of its validator.
    (holds : RecordsKept state pq)
    -- The largest effective balance, which the frozen raise of a target can write, is below `2^63`.
    (raiseRoom : (capMaxAt preset .pq).toNat < 2 ^ 63)
    -- The reserve rewards divide by a positive quotient.
    (reserveQuotient : config.RESERVE_REWARD_QUOTIENT ≠ 0)
    -- After the pending consolidations, the seat pass has room for its bookings.
    --
    -- The caller checks this on the run; the deposits book no consolidation churn.
    (seatsReady : SeatsReady config checks state pq) :
    ∃ after, processEpoch config checks state = .ok after := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  apply processEpoch_total_core electra
    (slotRoom := slotRoom.le) (gloasRoom := fun _ => slotRoom)
    (fun _ => reserveQuotient) (seatsReady := fun _ => seatsReady) (active := active)
    (capFits := withdrawalMaxEffectiveBalance_le_largestEffectiveBalance preset fork)
    (weighed := weighed) (supply := supply)
    (keys := fun before => absurd pq (Nat.not_le_of_lt before))
    (syncEnds := fun before => absurd pq (Nat.not_le_of_lt before))
    (members := fun before => absurd pq (Nat.not_le_of_lt before))
    (syncRoom := fun before => absurd pq (Nat.not_le_of_lt before))
    (holds := fun _ => holds) (raiseRoom := fun _ => raiseRoom)
    -- The records stay unique through the prefix before the payload committees.
    (ptcUnique := fun _ moved ok pq' => (RecordsKept.of_prefix pq holds
      (by
        unfold BeaconState.RegistryIndexable
        unfold registryLoad at few
        omega)
      (by
        rw [UInt64.lt_iff_toNat_lt]
        change _ < 18446744073709551615
        omega)
      (by decide) ok).1 pq')
  all_goals assumption


-- `ptcUnique` stays so that existing readers keep their arguments, named ones included.
set_option linter.unusedVariables false in
/-- From PQ, the epoch transition succeeds under bounds on the state and the room of the seat pass.

This is `processEpoch_total_of_pq_records`; its premise `ptcUnique` follows from `holds`. -/
theorem processEpoch_total_of_pq {config : Config} {checks : SignatureChecks}
    {budget scoreBound ceiling : Nat}
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    (pq : .pq ≤ fork)
    -- The divisors of the preset and the configuration are positive.
    (positive : preset.DivisorsPositive) (configPositive : config.DivisorsPositive)
    -- The block roots reach the previous epoch, and the hysteresis bands fit.
    (roots : preset.RootsReachPreviousEpoch) (bands : preset.HysteresisBandsBelow)
    -- The rewards fit for the budget and an inactivity bound plus the bias.
    (fit : RewardsFit preset config preset.largestEffectiveBalance budget
      (scoreBound + config.INACTIVITY_SCORE_BIAS.toNat))
    -- The ceiling on the balances after the rewards is below `2^63`.
    (half : preset.rewardsCeiling budget < 2 ^ 63)
    -- The seed lookahead is shorter than the history of mixes.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The step runs at the last slot of an epoch.
    (last : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- The slot plus the slots of the history of roots fits in 64 bits.
    (room : state.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    -- The current epoch plus the seed lookahead, one and the length of the mixes fits in 64 bits.
    (seedRoom : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    -- The first slot of the epoch two past the seed lookahead is below `2^64`.
    (slotRoom : ((getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 2) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The validators plus the pending deposits are within the limit of the registry.
    (loaded : registryLoad state ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- There is one balance, one flag set and one score per validator.
    (matched : BalancesMatch state)
    (sized : ParticipationMatches state) (scoresMatch : InactivityScoresMatch state)
    -- Each effective balance is at most the largest one its credentials allow.
    (capped : ∀ validator ∈ state.validators.data,
      validator.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork validator)
    -- The sum of the effective balances is at most the budget.
    (summed : effectiveBalanceSum state ≤ budget)
    -- That sum plus one increment, times three, fits in 64 bits.
    (tripled : 3 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + effectiveBalanceSum state) < 2 ^ 64)
    -- Each balance is at most the budget.
    (funded : ∀ balance ∈ state.balances.data, balance.toNat ≤ budget)
    -- Each inactivity score is at most the bound, and that bound plus the bias fits in 64 bits.
    (scored : ∀ score ∈ (state.inactivityScores (Nat.le_trans (by decide) pq)).data,
      score.toNat ≤ scoreBound)
    (scoreRoom : scoreBound + config.INACTIVITY_SCORE_BIAS.toNat < 2 ^ 64)
    -- The total active balance and the balance behind each flag of the previous epoch are computed.
    {total : Gwei} (active : getTotalActiveBalance state = .ok total)
    {participatingBalance : Fin PARTICIPATION_FLAG_WEIGHTS.length → Gwei}
    (weighed : ∀ flagIndex, ∃ indices,
      getUnslashedParticipatingIndices state (Nat.le_trans (by decide) pq)
          flagIndex.val.toUInt64 (getPreviousEpoch state) = .ok indices ∧
        getTotalBalance state indices = .ok (participatingBalance flagIndex))
    -- No flag of the previous epoch was set by more balance than is active now.
    --
    -- That is an assumption, not a consequence of validity, and the issuance bound needs it.
    (kept : ∀ flagIndex, participatingBalance flagIndex ≤ total)
    -- The balances plus the pending deposits plus the issuance bound are below `2^63`.
    --
    -- From PQ the reserve issuance is added to that bound.
    (supply : balanceSum state + pendingDepositSum state + preset.epochIssuance total.toNat +
      preset.reserveIssuanceAt config state < 2 ^ 63)
    -- The checkpoints are in order, and the current justified epoch is at most the previous epoch.
    (ordered : CheckpointsOrdered state) (settled : JustifiedSettled state)
    -- An epoch bounds the first activation epoch.
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    -- It also bounds the end of the exit queue.
    (queued : (state.earliestExitEpoch (Nat.le_trans (by decide) pq)).toNat ≤ ceiling)
    -- It also bounds every finite exit epoch.
    (exits : ∀ validator ∈ state.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ ceiling)
    -- Add to that epoch the cost of the exits not yet started and the withdrawability delay.
    --
    -- The sum is below `2^64 - 1`.
    (exitRoom : ceiling + exitCost preset state +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 - 1)
    -- The least churn and the largest shared churn are each at least one increment.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    -- The churn carried for exits plus three times its ceiling fits in 64 bits.
    (exitCarried : (state.exitBalanceToConsume (Nat.le_trans (by decide) pq)).toNat +
      3 * exitChurnCeiling config state <
      2 ^ 64)
    -- The churn carried for deposits plus its cap fits in 64 bits.
    (depositCarried :
      (state.depositBalanceToConsume (Nat.le_trans (by decide) pq)).toNat +
        depositChurnCap config fork < 2 ^ 64)
    -- Both indices of every queued consolidation are in the registry.
    (inside : ∀ consolidation ∈ (state.pendingConsolidations (Nat.le_trans (by decide) pq)).data,
      consolidation.sourceIndex.toNat < state.validators.data.size ∧
        consolidation.targetIndex.toNat < state.validators.data.size)
    -- The slashed balances fit, and so does their sum times the multiplier.
    (slashedFits : slashedBalanceSum state < 2 ^ 64)
    (slashedProduct : slashedBalanceSum state *
      (parameters preset fork).PROPORTIONAL_SLASHING_MULTIPLIER.toNat < 2 ^ 64)
    -- The current epoch plus half the length of the vector of slashed balances fits too.
    (halfway : (getCurrentEpoch state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      2 ^ 64)
    -- The list of history summaries has room for one more.
    (summariesRoom : (state.historicalSummaries (Nat.le_trans (by decide) pq)).data.size <
      preset.HISTORICAL_ROOTS_LIMIT.toNat)
    -- From Gloas an epoch has at least six slots.
    (slots : .glamsterdam ≤ fork → 6 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The caps of the preset are ordered.
    (order : CapOrder preset)
    -- The validators plus the pending deposits number at most `2^40`.
    (few : registryLoad state ≤ 2 ^ 40)
    -- From Gloas, so does that number times the size of a payload committee.
    --
    -- From Gloas, so does it times the committees per slot plus one, times the slots of an epoch.
    (ptcRoom : .glamsterdam ≤ fork → (ptcSize preset fork).toNat * registryLoad state < 2 ^ 64 ∧
      registryLoad state * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- The other two draws are for the epoch one past the seed lookahead, from Fulu and from Gloas.
    (proposersEnd : .fusaka ≤ fork → ∀ synced,
      run (action config checks) (readyStages ++ [.syncCommittees]) state = .ok synced →
        (∀ validator ∈ synced.validators.data,
          validator.effectiveBalance.toNat ≤ drawCap preset fork) →
        synced.validators.data.size ≤ 2 ^ 40 →
        ProposersDrawEnd synced (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1))
    (ptcEnd : .glamsterdam ≤ fork → ∀ moved,
      run (action config checks) (readyStages ++ [.syncCommittees, .proposerLookahead]) state =
          .ok moved →
        (∀ validator ∈ moved.validators.data,
          validator.effectiveBalance.toNat ≤ drawCap preset fork) →
        moved.validators.data.size ≤ 2 ^ 40 →
        (ptcSize preset fork).toNat * moved.validators.data.size < 2 ^ 64 →
        PtcDrawsEnd moved (getCurrentEpoch state + preset.MIN_SEED_LOOKAHEAD + 1))
    -- The payload committees read the attester records, one per validator there.
    (ptcUnique : .glamsterdam ≤ fork → ∀ moved,
      run (action config checks) (readyStages ++ [.syncCommittees, .proposerLookahead]) state =
          .ok moved → moved.AttesterRecordsUnique)
    -- The attester records are unique, and each follows the activation of its validator.
    (holds : RecordsKept state pq)
    -- The largest effective balance, which the frozen raise of a target can write, is below `2^63`.
    (raiseRoom : (capMaxAt preset .pq).toNat < 2 ^ 63)
    -- The reserve rewards divide by a positive quotient.
    (reserveQuotient : config.RESERVE_REWARD_QUOTIENT ≠ 0)
    -- After the pending consolidations, the seat pass has room for its bookings.
    --
    -- The caller checks this on the run; the deposits book no consolidation churn.
    (seatsReady : SeatsReady config checks state pq) :
    ∃ after, processEpoch config checks state = .ok after := by
  apply processEpoch_total_of_pq_records pq
  all_goals assumption

end EthLib.Consensus
