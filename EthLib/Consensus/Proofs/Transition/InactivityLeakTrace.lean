module

public import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
public import EthLib.Consensus.Proofs.Transition.InactivityLeak
public import EthLib.Consensus.Proofs.Transition.InactivityLeakEpoch
import EthLib.Consensus.Proofs.Transition.BuilderPayments
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.EpochRewards
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.ValidatorKeys

/-!
# Proofs: one epoch of a leak for one validator, in the form of the trace bound

The trace bound of an inactivity leak follows one validator from epoch to epoch.

This module derives one step of that trace from one epoch transition, from Altair.

The blocks and slots before the next epoch are not covered here.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- The update of the effective balances reads a balance at each position of the registry.

So it succeeds only when each validator has a balance. -/
private theorem balance_of_processEffectiveBalanceUpdates
    (computed : processEffectiveBalanceUpdates state = .ok after) {index : Nat}
    (inside : index < state.validators.data.size) :
    ∃ balance, state.balances.data[index]? = some balance :=
  processEffectiveBalanceUpdates_owned computed (Array.getElem?_eq_getElem inside)

private theorem stored_setValidatorAt {pos i : Nat} {old new : Validator}
    (set : state.setValidatorAt pos new = .ok after) (read : getValidatorAt state pos = .ok old)
    (same : new.maxEffectiveBalance = old.maxEffectiveBalance) :
    (after.validators.data[i]?).map Validator.maxEffectiveBalance =
      (state.validators.data[i]?).map Validator.maxEffectiveBalance := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set]
  split
  · subst i
    rw [getValidatorAt_eq_ok_iff.mp read]
    exact congrArg some same
  · rfl

/-- Registry updates write activation and exit dates, leaving stored maxima alone. -/
theorem stored_registryUpdates (electra : .pectra ≤ fork)
    (ok : processRegistryUpdates config state = .ok after) (i : Nat) :
    (after.validators.data[i]?).map Validator.maxEffectiveBalance =
      (state.validators.data[i]?).map Validator.maxEffectiveBalance := by
  refine processRegistryUpdates_invariant_of_electra electra
    (fun s => (s.validators.data[i]?).map Validator.maxEffectiveBalance =
      (state.validators.data[i]?).map Validator.maxEffectiveBalance) ?_ rfl ok
  intro _ _ s _ t held step
  refine Eq.trans ?_ held
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at step
  obtain ⟨_, read, step⟩ := step
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, set⟩ := step
    exact stored_setValidatorAt set read rfl
  split at step
  · simp only [bind_ok_iff, liftAccessor_ok] at step
    obtain ⟨_, _, exit⟩ := step
    obtain ⟨v, found, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok exit
    · rfl
    obtain ⟨_, _, rfl⟩ := exitEpochAndUpdateChurnAtFork_eq queue
    rw [setValidator_eq_setValidatorAt] at set
    rw [getValidator_eq_getValidatorAt] at found
    have kept := stored_setValidatorAt (i := i) (old := v) set (by exact found) rfl
    exact kept
  split at step
  · exact stored_setValidatorAt (liftAccessor_ok.mp step) read rfl
  · cases step; rfl

/-- An epoch keeps each existing stored maximum. -/
theorem stored_epoch {altair : .altair ≤ fork}
    (ok : processEpochAltair config checks state altair = .ok after)
    {i : Nat} {v w : Validator} (found : state.validators.data[i]? = some v)
    (later : after.validators.data[i]? = some w) (izar : .izar ≤ fork) :
    w.maxEffectiveBalance = v.maxEffectiveBalance := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) izar
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) izar
  have late : ¬ fork < .hegota := Nat.not_lt.mpr (Nat.le_trans (by decide) izar)
  rw [processEpochAltair_eq_run] at ok
  obtain ⟨run⟩ := (EpochTrace.run_ok_iff.mp ok).through_payments
  match run with
  | { justified, justifiedOk, scored, scoredOk, rewarded, rewardedOk, registered, registeredOk,
      slashed, slashedOk, reset, resetOk, deposited, depositedOk, consolidated, consolidatedOk,
      paid, paidOk, settled, settledOk, updated, updatedOk, laterOk, .. } =>
    have scores := EpochStage.action_cases.mp scoredOk
    have resetEq := EpochStage.action_cases.mp resetOk
    have deposits := EpochStage.action_cases.mp depositedOk
    have moves := EpochStage.action_cases.mp consolidatedOk
    have payments := EpochStage.action_cases.mp paidOk
    simp only [EpochStage.Edge, altair, late, electra, gloas, ↓reduceDIte]
      at scores resetEq deposits moves payments
    have justifiedSame := (processJustificationAndFinalization_keeps
      (EpochStage.action_cases.mp justifiedOk)).2.2.2.2.2.1
    have atRewards : rewarded.validators.data[i]? = some v := by
      rw [processRewardsAndPenalties_frame (EpochStage.action_cases.mp rewardedOk)]
      change scored.validators.data[i]? = _
      rw [processInactivityUpdates_frame scores]
      change justified.validators.data[i]? = _
      rwa [justifiedSame]
    have caps := stored_registryUpdates electra (EpochStage.action_cases.mp registeredOk) i
    rw [atRewards] at caps
    obtain ⟨entry, atEntry, same⟩ := Option.map_eq_some_iff.mp caps
    have atReset : reset.validators.data[i]? = some entry := by
      rw [← resetEq, processSlashings_frame (EpochStage.action_cases.mp slashedOk)]
      exact atEntry
    have atDeposit : deposited.validators.data[i]? = some entry := by
      unfold processPendingDepositsAtFork at deposits
      split at deposits
      · exact ((processPendingDepositsIzar_frame deposits).getElem?
          (Array.getElem?_eq_some_iff.mp atReset).1).trans atReset
      · exact processPendingDeposits_getElem? deposits i entry atReset
    have kept := (processPendingConsolidations_kept moves).1.2.2 i
    rw [atDeposit] at kept
    obtain ⟨current, atCurrent, fields⟩ := Option.map_eq_some_iff.mp kept
    have atSettled : settled.validators.data[i]? = some current := by
      rw [(sameBalancesRegistryScores_between settledOk).2.1,
        processBuilderPendingPayments_eq payments]
      exact atCurrent
    have update : processEffectiveBalanceUpdates settled = .ok updated :=
      EpochStage.action_cases.mp updatedOk
    obtain ⟨_, owned⟩ := processEffectiveBalanceUpdates_owned update atSettled
    obtain ⟨_, written, -⟩ := processEffectiveBalanceUpdates_effectiveBalance update atSettled owned
    rw [(sameBalancesRegistryScores_tail altair laterOk).2.1, written, Option.some.injEq] at later
    subst w
    exact (congrArg Validator.maxEffectiveBalance fields).trans same

/-- One leak epoch of a validator, from Altair: its balance does not rise. -/
theorem leakEpoch_processEpoch
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The epoch transition succeeds.
    (computed : processEpoch config checks state = .ok after)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The state before the epoch leaks.
    (leak : isInInactivityLeak state = .ok true)
    -- The epoch transition does not raise the finalized epoch.
    (stalled : after.finalizedCheckpoint.epoch ≤ state.finalizedCheckpoint.epoch)
    -- Before the epoch, the registry holds `validator` at `index`.
    {index : Nat} {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- From Electra, no pending deposit carries the key of the validator.
    (unnamed : ∀ electra : .pectra ≤ fork, ∀ deposit ∈ (state.pendingDeposits electra).data,
      validatorDepositRecordPubkey fork deposit.pubkey deposit.withdrawalCredentials ≠
          validator.pubkey)
    -- From Electra, no pending consolidation targets the validator.
    (untargeted : ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ (state.pendingConsolidations electra).data,
        consolidation.targetIndex.toNat ≠ index) :
    -- The step is the state after the epoch: its balance, its effective balance and its score.
    ∃ balance settled effective now,
      -- The trace bound reads its balance `balance`, score and effective balance before the epoch.
      state.balances.data[index]? = some balance ∧
      -- After the epoch it is `settled`, the balance the trace bound reads at the effective update.
      after.balances.data[index]? = some settled ∧
      -- In a leak the balance does not rise, for any validator: after the epoch it is no higher.
      settled ≤ balance ∧
      -- From Izar the largest effective balance is the stored maximum.
      --
      -- From PQ it is instead its own effective balance while it is active without a seat.
      (∃ cap, (cap = validator.effectiveBalance ∨
          cap = maxEffectiveBalanceAtFork preset fork validator) ∧
        (fork < .pq → cap = maxEffectiveBalanceAtFork preset fork validator) ∧
        -- From that balance, the update takes the old effective balance to `effective`.
        updatedEffectiveBalance preset cap settled validator.effectiveBalance = .ok effective) ∧
      -- After the epoch the validator is `now`, with effective balance `effective`.
      after.validators.data[index]? = some now ∧ now.effectiveBalance = effective ∧
      -- It keeps its key and its withdrawal credentials.
      now.pubkey = validator.pubkey ∧
      now.withdrawalCredentials = validator.withdrawalCredentials ∧
      -- Suppose also that it is eligible.
      (eligibleAtPosition state validator index = true →
        -- Suppose also that its flags of the previous epoch lack the timely target.
        (∀ flags, (state.previousEpochParticipation altair).data[index]? = some flags →
          hasFlag flags TIMELY_TARGET_FLAG_INDEX = false) →
        -- Its score is `score` before the epoch and `score'` after it.
        ∃ score score',
          (state.inactivityScores altair).data[index]? = some score ∧
          (after.inactivityScores altair).data[index]? = some score' ∧
          -- Then its score gains the score bias.
          score'.toNat = score.toNat + config.INACTIVITY_SCORE_BIAS.toNat ∧
          -- Its balance falls by at least its old effective balance times the new score.
          settled.toNat ≤ balance.toNat - validator.effectiveBalance.toNat * score'.toNat /
            -- That product is divided by the score bias times the penalty quotient, rounding down.
            (config.INACTIVITY_SCORE_BIAS.toNat *
              -- The penalty quotient is that of the fork, and the subtraction stops at zero.
              (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)) := by
  have altairRun : processEpochAltair config checks state altair = .ok after := by
    rwa [← processEpoch_of_altair altair]
  obtain ⟨justified, scored, rewarded, settledState, updated, kept, justifiedOk,
    sameBalances, sameValidators, scoredOk, rewardedOk, raised, atKept, keptEffective,
    keptCredentials, updatedOk, afterBalances, afterValidators, scoreKept⟩ :=
    balanceNotRaised_processEpochAltair altairRun found unnamed untargeted
  -- Finality does not advance, so the state after justification leaks.
  obtain ⟨justified', justifiedOk', advanced⟩ :=
    processEpoch_finalized_lt_or_isInInactivityLeak leak computed
  have sameJustified : justified' = justified :=
    Except.ok.inj (justifiedOk'.symm.trans justifiedOk)
  rw [sameJustified] at advanced
  have leaking : isInInactivityLeak justified = .ok true :=
    advanced.resolve_left fun lt => absurd stalled (UInt64.not_le.mpr lt)
  -- The state after justification has the same slot, registry, balances and flags.
  have keeps := processJustificationAndFinalization_keeps justifiedOk
  have previousEq : getPreviousEpoch justified = getPreviousEpoch state := by
    unfold getPreviousEpoch getCurrentEpoch
    rw [processJustificationAndFinalization_slot justifiedOk]
  have withinJustified : justified.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit
    rw [sameValidators]
    exact within
  have inside : index < state.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
  have insideJustified : index < justified.validators.data.size := by
    rw [sameValidators]
    exact inside
  have atJustified : justified.validators.data[index] = validator := by
    have foundJustified := found
    rw [← sameValidators] at foundJustified
    exact (Array.getElem?_eq_some_iff.mp foundJustified).2
  obtain ⟨total, source, target, -, -, targetOk, facts⟩ :=
    processRewardsAndPenalties_of_leak altair withinJustified leaking scoredOk rewardedOk
  obtain ⟨isEligible, eligibleOk, notEligible, active⟩ := facts index insideJustified
  -- Justification writes only checkpoints, which eligibility does not read.
  have eligibleSame : eligibleAtPosition justified validator index =
      eligibleAtPosition state validator index := by
    rw [processJustificationAndFinalization_eq justifiedOk]
    rfl
  rw [atJustified, eligibleSame] at eligibleOk
  -- The later steps raise no balance, and the update of the effective balances keeps them.
  obtain ⟨settled, owned⟩ := balance_of_processEffectiveBalanceUpdates updatedOk
    (Array.getElem?_eq_some_iff.mp atKept).1
  obtain ⟨earlier, atEarlier, lower⟩ := raised settled owned
  -- In a leak the rewards raise no balance either.
  have rewardsLower : ∃ balance, justified.balances.data[index]? = some balance ∧
      earlier ≤ balance := by
    cases isEligible with
    | false =>
      refine ⟨earlier, ?_, UInt64.le_refl _⟩
      rw [← (notEligible rfl).1]
      exact atEarlier
    | true =>
      obtain ⟨base, balance, balance', score, score', -, atBalance, atBalance', -, -, -,
        balanceEq⟩ := active rfl
      rw [atBalance', Option.some.injEq] at atEarlier
      subst atEarlier
      refine ⟨balance, atBalance, ?_⟩
      rw [UInt64.le_iff_toNat_le, balanceEq]
      exact Nat.sub_le _ _
  obtain ⟨balance, atBalance, earlierLower⟩ := rewardsLower
  -- The update reads the cap of the validator as it enters the pass.
  obtain ⟨cap, effective, capCases, capEarly, atUpdated, effectiveOk⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance_eq_cap updatedOk atKept owned
  -- The update writes only the effective balance. Its input and output share the stored cap.
  have written := atUpdated
  rw [← afterValidators] at written
  have stored := stored_epoch altairRun found written
  have capSame := maxEffectiveBalanceAtFork_of_credentials (preset := preset) (fork := fork)
    keptCredentials stored
  rw [keptEffective, capSame] at capCases
  rw [capSame] at capEarly
  rw [keptEffective] at effectiveOk
  -- The key of the validator stays at its position through the epoch.
  obtain ⟨justified'', justifiedOk'', frame⟩ := processEpoch_frame computed
  have sameJustified' : justified'' = justified :=
    Except.ok.inj (justifiedOk''.symm.trans justifiedOk)
  rw [sameJustified'] at frame
  have foundJustified := found
  rw [← sameValidators] at foundJustified
  obtain ⟨current, atCurrent, currentKey⟩ :=
    validators_getElem?_of_validatorKeys_prefix frame.pubkeysPrefix foundJustified
  rw [afterValidators, atUpdated, Option.some.injEq] at atCurrent
  subst atCurrent
  refine ⟨balance, settled, effective, { kept with effectiveBalance := effective }, ?_, ?_,
    UInt64.le_trans lower earlierLower, ?_, ?_, rfl, currentKey, keptCredentials, ?_⟩
  · rw [← sameBalances]
    exact atBalance
  · rw [afterBalances, processEffectiveBalanceUpdates_balances updatedOk]
    exact owned
  · exact ⟨cap, capCases, capEarly, effectiveOk⟩
  · rw [afterValidators]
    exact atUpdated
  intro eligible untimely
  rw [eligible] at eligibleOk
  obtain ⟨base, balance', rewardedBalance, score, score', -, atBalance', atRewarded, atScore,
    atScore', scoreEq, balanceEq⟩ := active eligibleOk.symm
  obtain rfl : balance' = balance := Option.some.inj (atBalance'.symm.trans atBalance)
  rw [atRewarded, Option.some.injEq] at atEarlier
  subst atEarlier
  -- The validator is not in the target set: its previous flags lack the target flag.
  have small : index < 2 ^ 64 := by
    have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
    unfold BeaconState.RegistryWithinLimit at within
    omega
  have differ : getPreviousEpoch justified ≠ getCurrentEpoch justified := by
    have later := getCurrentEpoch_ne_genesis_of_leak leaking
    have positive : (getCurrentEpoch justified).toNat ≠ 0 := fun zero =>
      later (UInt64.toNat_inj.mp (by simpa [GENESIS_EPOCH] using zero))
    intro same
    have := getPreviousEpoch_toNat justified
    rw [same] at this
    omega
  have notTarget : index.toUInt64 ∉ target := by
    intro member
    obtain ⟨-, -, flags, atFlags, set⟩ :=
      mem_getUnslashedParticipatingIndices targetOk _ member
    simp only [differ, ↓reduceIte, keeps.2.2.2.2.2.2.2.2.1] at atFlags
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at atFlags
    rw [untimely flags atFlags] at set
    exact Bool.false_ne_true set
  simp only [notTarget, ↓reduceIte] at scoreEq balanceEq
  rw [atJustified] at balanceEq
  refine ⟨score, score', ?_, ?_, scoreEq, ?_⟩
  · have scores : justified.inactivityScores = state.inactivityScores := by
      obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok justifiedOk
      · rfl
      · have rest := weighJustificationAndFinalization_frame weighed
        rw [← rest]
    rw [← scores]
    exact atScore
  · rw [scoreKept altair]
    exact atScore'
  · rw [UInt64.le_iff_toNat_le, balanceEq] at lower
    exact Nat.le_trans lower
      (Nat.sub_le_sub_left (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) _)

/-- The slot that ends an epoch of a leak, for one validator, from Altair. -/
theorem leakEpoch_advanceSlot
    -- The fork is Altair or later.
    (altair : .altair ≤ fork)
    -- The slot takes `state` to `after`.
    (computed : advanceSlot config checks state = .ok after)
    -- The next slot is the first of an epoch.
    (ends : (state.slot + 1) % preset.SLOTS_PER_EPOCH = 0)
    -- The registry of `state` is within its limit.
    (within : state.RegistryWithinLimit)
    -- The state before the slot is in an inactivity leak.
    (leak : isInInactivityLeak state = .ok true)
    -- The finalized epoch does not rise from `state` to `after`.
    (stalled : after.finalizedCheckpoint.epoch ≤ state.finalizedCheckpoint.epoch)
    -- The registry of `state` holds `validator` at the position `index`.
    {index : Nat} {validator : Validator} (found : state.validators.data[index]? = some validator)
    -- From Electra, no pending deposit of `state` carries the public key of `validator`.
    (unnamed : ∀ electra : .pectra ≤ fork, ∀ deposit ∈ (state.pendingDeposits electra).data,
      validatorDepositRecordPubkey fork deposit.pubkey deposit.withdrawalCredentials ≠
          validator.pubkey)
    -- From Electra, no pending consolidation of `state` targets the position.
    (untargeted : ∀ electra : .pectra ≤ fork,
      ∀ consolidation ∈ (state.pendingConsolidations electra).data,
        consolidation.targetIndex.toNat ≠ index) :
    -- Some balances, an effective balance and a validator record exist.
    ∃ balance settled effective now,
      -- The balance at the position before the slot is `balance`.
      state.balances.data[index]? = some balance ∧
      -- The balance at the position after the slot is `settled`.
      after.balances.data[index]? = some settled ∧
      -- The balance does not rise.
      settled ≤ balance ∧
      -- The update of the effective balance from `settled` gives `effective`.
      (∃ cap, (cap = validator.effectiveBalance ∨
          cap = maxEffectiveBalanceAtFork preset fork validator) ∧
        (fork < .pq → cap = maxEffectiveBalanceAtFork preset fork validator) ∧
        updatedEffectiveBalance preset cap settled validator.effectiveBalance = .ok effective) ∧
      -- The registry of `after` holds `now` at the position.
      after.validators.data[index]? = some now ∧
      -- The effective balance of `now` is `effective`.
      now.effectiveBalance = effective ∧
      -- The public key stays.
      now.pubkey = validator.pubkey ∧
      -- The withdrawal credentials stay.
      now.withdrawalCredentials = validator.withdrawalCredentials ∧
      -- Assume the validator is eligible for the previous epoch.
      (eligibleAtPosition state validator index = true →
        -- Assume it has no target flag for the previous epoch.
        (∀ flags, (state.previousEpochParticipation altair).data[index]? = some flags →
          hasFlag flags TIMELY_TARGET_FLAG_INDEX = false) →
        -- Then the validator has an inactivity score before and after the slot.
        ∃ score score',
          -- The score before the slot is `score`.
          (state.inactivityScores altair).data[index]? = some score ∧
          -- The score after the slot is `score'`.
          (after.inactivityScores altair).data[index]? = some score' ∧
          -- The score rises by the bias.
          score'.toNat = score.toNat + config.INACTIVITY_SCORE_BIAS.toNat ∧
          -- The balance after the slot is at most the balance before less the penalty of `score'`.
          settled.toNat ≤ balance.toNat - validator.effectiveBalance.toNat * score'.toNat /
            (config.INACTIVITY_SCORE_BIAS.toNat *
              (parameters preset fork).INACTIVITY_PENALTY_QUOTIENT.toNat)) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have same : run.next = state.slot + 1 := by
    apply UInt64.toNat_inj.mp
    have bound := run.next.toNat_lt_size
    have sum := run.next_toNat
    rw [sum, UInt64.toNat_add, UInt64.toNat_one]
    simp only [UInt64.size] at bound
    omega
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [same, processEpochIfLastSlot_of_boundary ends, cachedEq] at epochedOk
  -- The other steps of the slot keep these facts.
  exact leakEpoch_processEpoch altair epochedOk within leak stalled found unnamed untargeted

end EthLib.Consensus
