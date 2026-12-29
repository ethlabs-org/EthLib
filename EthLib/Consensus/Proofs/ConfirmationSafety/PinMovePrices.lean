module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinMovePath
public import EthLib.Consensus.Proofs.AccountableSafetyPq.TailChargesPricing
import EthLib.Consensus.Proofs.Transition.BranchLedger

/-!
# What the end of an epoch pays and charges validators for their votes

`rewardsPass_le` prices the rewards and the penalties of one end for any validators `S`.

`E` bounds their eligible stake, and `O` that of the previous orbit's members among them.

`T` is a floor on the active stake, and `U` bounds the candidates for each seat of the orbit.
-/

@[expose] public section

namespace EthLib.Consensus.PinMove

open Base DirectSafety DirectSafety.Apriori.Internal StakeFall

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The price of votes that weigh `c`, for stake `e` and orbit stake `o`, rises with each bound. -/
private theorem price_mono {c e o E O T t U C K : ℕ} (stake : e ≤ E) (orbit : o ≤ O)
    (floor : T ≤ t) (positive : 0 < T) (uplift : 0 < K → C ≤ U * K) :
    c * e / (WEIGHT_DENOMINATOR.toNat * t.sqrt) +
        (C - K) * (c * o / (WEIGHT_DENOMINATOR.toNat * t.sqrt)) / K ≤
      c * E / (WEIGHT_DENOMINATOR.toNat * T.sqrt) +
        (U - 1) * (c * O / (WEIGHT_DENOMINATOR.toNat * T.sqrt)) := by
  have denominator : 0 < WEIGHT_DENOMINATOR.toNat * T.sqrt :=
    Nat.mul_pos (by decide) (Nat.sqrt_pos.mpr positive)
  have price : ∀ {w W : ℕ}, w ≤ W → c * w / (WEIGHT_DENOMINATOR.toNat * t.sqrt) ≤
      c * W / (WEIGHT_DENOMINATOR.toNat * T.sqrt) := fun le =>
    (Nat.div_le_div_right (Nat.mul_le_mul_left c le)).trans
      (Nat.div_le_div_left (Nat.mul_le_mul_left _ (Nat.sqrt_le_sqrt floor)) denominator)
  refine Nat.add_le_add (price stake) ?_
  rcases Nat.eq_zero_or_pos K with empty | seats
  · rw [empty, Nat.div_zero]
    exact Nat.zero_le _
  · refine Nat.div_le_of_le_mul ?_
    calc (C - K) * _ ≤ ((U - 1) * K) * (c * O / (WEIGHT_DENOMINATOR.toNat * T.sqrt)) := by
          refine Nat.mul_le_mul ?_ (price orbit)
          have := uplift seats
          rw [Nat.sub_mul, Nat.one_mul]
          omega
      _ = K * ((U - 1) * (c * O / (WEIGHT_DENOMINATOR.toNat * T.sqrt))) := by ring

/-- The inactivity update raises the score of a position by at most the bias. -/
theorem score_update {f : Fork} {state after : BeaconState preset f} {altair : .altair ≤ f}
    (computed : processInactivityUpdates config state altair = .ok after) {j b : ℕ}
    (scored : ∀ s, (state.inactivityScores altair).data[j]? = some s → s.toNat ≤ b) :
    ∀ s, (after.inactivityScores altair).data[j]? = some s →
      s.toNat ≤ b + config.INACTIVITY_SCORE_BIAS.toNat := by
  intro s found
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · rw [processInactivityUpdates_genesis altair genesis, Except.ok.injEq] at computed
    subst computed
    have := scored s found
    omega
  obtain ⟨eligible, listed, others, each⟩ := processInactivityUpdates_scores genesis computed
  by_cases named : ∃ index ∈ eligible, index.toNat = j
  · obtain ⟨index, member, rfl⟩ := named
    obtain ⟨hitters, leak, old, new, -, leakOk, foundOld, foundNew, value⟩ := each index member
    rw [found, Option.some.injEq] at foundNew
    subst foundNew
    have oldLe := scored old foundOld
    split at value <;> split at value <;> omega
  · have kept := others j fun index listed same => named ⟨index, listed, same⟩
    rw [found] at kept
    have := scored s kept.symm
    omega

/-- **From PQ, a run raises the score of a position by at most the bias for each epoch.** -/
theorem score_run {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (pq : .pq ≤ x.fork) (j : ℕ) {b : ℕ}
    (scored : ∀ (altair : .altair ≤ x.fork) s,
      (x.state.inactivityScores altair).data[j]? = some s → s.toNat ≤ b) :
    ∀ (altair : .altair ≤ y.fork) s, (y.state.inactivityScores altair).data[j]? = some s →
      s.toNat ≤ b + ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat) *
        config.INACTIVITY_SCORE_BIAS.toNat := by
  induction run with
  | nil => simpa using scored
  | @snoc m z pre step ih =>
    have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have mz := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    intro altair s found
    cases step with
    | @block f u t engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      rcases (processBlock_blockKept blockRun.processedOk).scores altair j with same | zero
      · rw [same] at found
        exact (ih altair s found).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
      · rw [zero, Option.some.injEq] at found
        subst found
        exact Nat.zero_le _
    | slot ok =>
      obtain ⟨events, eventsOk⟩ :=
        (Step.slot ok : Step config checks m z).balanceEvents_ok_any_fork
      have ends := slot_events_pq ok pqM eventsOk
      obtain ⟨after, afterOk, rfl⟩ := advanceSlotAcross_of_pq pqM ok
      obtain ⟨run, rfl⟩ := advanceSlot_steps afterOk
      obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
      have cached : ∀ s, (run.cached.inactivityScores altair).data[j]? = some s → s.toNat ≤
          b + ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat) *
            config.INACTIVITY_SCORE_BIAS.toNat := by
        rw [cachedEq]
        exact ih altair
      obtain ⟨first, epochedOk⟩ | ⟨-, same⟩ := processEpochIfLastSlot_cases run.epochedOk
      swap
      · exact (cached s (by simpa [AdvanceSlotRun.result, same] using found)).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by dsimp only at mz ⊢; omega)) _)
      -- An epoch runs, so the slot enters the next one.
      have next : (getCurrentEpoch run.result).toNat = (getCurrentEpoch m.state).toNat + 1 := by
        simp only [getCurrentEpoch_toNat, advanceSlot_slot afterOk]
        rw [← run.next_toNat]
        exact next_of_boundary run.next_toNat first
      have raised := processEpoch_scoreAt_of_update altair epochedOk
        (fun just mid justOk updateOk s' found' => score_update updateOk (fun s inside => by
          rw [processJustificationAndFinalization_inactivityScores justOk] at inside
          exact cached s inside) s' found') s found
      refine raised.trans (le_of_eq ?_)
      dsimp only
      rw [next, show (getCurrentEpoch m.state).toNat + 1 - (getCurrentEpoch x.state).toNat =
        (getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat + 1 by omega,
        Nat.succ_mul]
      omega

/-- **From PQ, the votes of one epoch end pay and charge `S` at most these prices.**

Everything is read at the start `u` of the epoch's last slot. -/
theorem rewardsPass_le {f : Fork} (pq : .pq ≤ f)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {u cached : BeaconState preset f} {post : BalanceReplay preset f}
    (cachedOk : processSlot u = .ok cached)
    (replayOk : epochBalanceReplay (config := config) (checks := checks) cached = .ok post)
    (wellFormed : AttestingSetsWellFormed u) (indexable : u.RegistryIndexable)
    (S : Finset ℕ) (inside : ∀ j ∈ S, j < u.validators.data.size) {b E O T U : ℕ}
    (scored : ∀ j ∈ S, ∀ (altair : .altair ≤ f) s,
      (u.inactivityScores altair).data[j]? = some s → s.toNat ≤ b)
    (weight : ∑ j ∈ S, eligibleWeight u j ≤ E)
    (orbitLe : ∀ set, getAttestingSet u pq (getPreviousEpoch u) = .ok set →
      orbitWeight u set S ≤ O)
    (floor : ∀ total, getBaseRewardTotal config u = .ok total → T ≤ total.toNat)
    (positive : 0 < T)
    (uplift : ∀ set, getAttestingSet u pq (getPreviousEpoch u) = .ok set →
      0 < set.orbit.data.size → set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    ∑ j ∈ S, (post.2.map (rewardCredit j)).sum ≤
        flagRewardPrice preset E T + (U - 1) * flagRewardPrice preset O T ∧
      ∑ j ∈ S, (post.2.map (penaltyDebit j)).sum ≤
        flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T +
          E * (b + config.INACTIVITY_SCORE_BIAS.toNat) /
            (config.INACTIVITY_SCORE_BIAS.toNat *
              (parameters preset .pq).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
  obtain rfl := fork_eq_pq_of_le pq
  have altair : .altair ≤ Fork.pq := by decide
  obtain ⟨just, pass, rewarded, later, justified, updated, rewardedOk, split, laterSources,
    -⟩ := epochReplay_events altair (epochBalanceReplay_trace replayOk)
  obtain ⟨validators, slot, sets, wellKept, indexKept⟩ :=
    epochPass_kept lookahead cachedOk justified updated
  -- The later events record neither a reward nor a penalty for a vote.
  have laterReward : ∀ j, (later.map (rewardCredit j)).sum = 0 := fun j =>
    List.sum_eq_zero fun _ member => by
      obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
      simp only [rewardCredit]
      rcases laterSources e inside with s | s | s | ⟨_, s⟩ <;> simp [s]
  have laterPenalty : ∀ j, (later.map (penaltyDebit j)).sum = 0 := fun j =>
    List.sum_eq_zero fun _ member => by
      obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
      simp only [penaltyDebit]
      rcases laterSources e inside with s | s | s | ⟨_, s⟩ <;> simp [s]
  simp only [split, List.map_append, List.sum_append, laterReward, laterPenalty, Nat.add_zero]
  have passInside : ∀ j ∈ S, j < pass.validators.data.size := fun j member => by
    rw [validators]; exact inside j member
  have previous : getPreviousEpoch pass = getPreviousEpoch u := by
    simp only [getPreviousEpoch, getCurrentEpoch, slot]
  have justOk : processJustificationAndFinalization cached = .ok just := justified
  have updateOk : processInactivityUpdates config just altair = .ok pass := by
    simpa only [EpochStage.Edge, altair, ↓reduceDIte] using updated
  have scoredPass : ∀ j ∈ S, ∀ s : UInt64, (pass.inactivityScores altair).data[j]? = some s →
      s.toNat ≤ b + config.INACTIVITY_SCORE_BIAS.toNat := fun j member =>
    score_update updateOk fun s found => by
      rw [processJustificationAndFinalization_inactivityScores justOk] at found
      obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
      exact scored j member altair s found
  have atU : ∀ {totalGwei}, getBaseRewardTotal config pass = .ok totalGwei →
      T ≤ totalGwei.toNat := fun totalOk => floor _ (by
    rw [← totalOk]
    unfold getBaseRewardTotal getTotalActiveStake getTotalBalance getCurrentEpoch
    simp only [pq, ↓reduceIte]
    rw [validators, slot])
  have readAtU : ∀ {set}, getAttestingSet pass pq (getPreviousEpoch pass) = .ok set →
      getAttestingSet u pq (getPreviousEpoch u) = .ok set := fun read => by
    rw [← previous, ← sets.getAttestingSet_eq pq]
    exact read
  have weightAtPass : ∑ j ∈ S, eligibleWeight pass j ≤ E := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) weight
    simp only [eligibleWeight, previous, validators]
  have orbitAtPass : ∀ {set}, getAttestingSet pass pq (getPreviousEpoch pass) = .ok set →
      orbitWeight pass set S ≤ O := fun {set} read => by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) (orbitLe set (readAtU read))
    simp only [eligibleWeight, previous, validators]
  constructor
  · rcases replayRewards_credit_cases pq rewardedOk with quiet | ⟨total, set, totalOk, read⟩
    · rw [Finset.sum_eq_zero fun j _ => quiet j]
      exact Nat.zero_le _
    have kernel := passRewards_le_pq pq (indexKept indexable) (wellKept wellFormed) read
      rewardedOk totalOk S passInside
    have priced := price_mono (c := ((participationFlagWeight Fork.pq ⟨0, by decide⟩).toNat +
        (participationFlagWeight Fork.pq ⟨1, by decide⟩).toNat +
        (participationFlagWeight Fork.pq ⟨2, by decide⟩).toNat) *
          preset.BASE_REWARD_FACTOR.toNat)
      weightAtPass (orbitAtPass read) (atU totalOk) positive (uplift set (readAtU read))
    exact kernel.trans priced
  · rcases replayRewards_read_pq pq rewardedOk with quiet | ⟨set, read⟩
    · rw [Finset.sum_eq_zero fun j _ => quiet j]
      exact Nat.zero_le _
    rcases replayRewards_penalty_scalar_cases altair (indexKept indexable) rewardedOk S passInside
      with ⟨total, -, totalOk, -⟩ | quiet
    swap
    · rw [quiet]
      exact Nat.zero_le _
    have kernel := passPenalties_le_pq pq (indexKept indexable) (wellKept wellFormed) read
      rewardedOk totalOk S passInside scoredPass
    have priced := price_mono (c := ((participationFlagWeight Fork.pq ⟨0, by decide⟩).toNat +
        (participationFlagWeight Fork.pq ⟨1, by decide⟩).toNat) *
          preset.BASE_REWARD_FACTOR.toNat)
      weightAtPass (orbitAtPass read) (atU totalOk) positive (uplift set (readAtU read))
    have inactivity := Nat.div_le_div_right
      (c := config.INACTIVITY_SCORE_BIAS.toNat *
        (parameters preset .pq).INACTIVITY_PENALTY_QUOTIENT.toNat)
      (Nat.mul_le_mul_right (b + config.INACTIVITY_SCORE_BIAS.toNat) weightAtPass)
    unfold orbitWeight at priced
    unfold flagPenaltyPrice
    omega

/-- What a list of events credits as rewards is what its reward events credit. -/
theorem credits_rewards (j : ℕ) (events : List (BalanceEvent preset)) :
    credits j (events.filter fun e => decide (e.source = .rewards)) =
      (events.map (rewardCredit j)).sum := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    simp only [credits, List.filter_cons, List.map_cons, List.sum_cons, rewardCredit] at ih ⊢
    by_cases source : e.source = .rewards <;> simp [source, ih, creditAt]

/-- Without a withdrawals pass, only votes and slashings charge anything. -/
theorem charged_votes (j : ℕ) (events : List (BalanceEvent preset))
    (inside : ∀ e ∈ events, e.source ≠ .withdrawals) :
    charged j (events.filter fun e => decide (e.source ≠ .slashings)) =
      (events.map (penaltyDebit j)).sum := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    have here := inside e (.head _)
    have ih := ih fun e member => inside e (.tail _ member)
    rw [List.map_cons, List.sum_cons, ← ih]
    by_cases slashing : e.source = .slashings
    · rw [List.filter_cons_of_neg (by simp [slashing])]
      simp [penaltyDebit, slashing]
    · rw [List.filter_cons_of_pos (by simp [slashing])]
      simp only [charged, List.map_cons, List.sum_cons]
      have one : penaltyFall j e + partialPaid j e = penaltyDebit j e := by
        simp [penaltyFall, partialPaid, penaltyDebit, slashing, here]
      rw [one]

/-- **From PQ, the last slot of an epoch pays and charges `S` at most these prices.** -/
theorem slot_votes_le {m z : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks m = .ok z) (pq : .pq ≤ m.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (wellFormed : AttestingSetsWellFormed m.state) (indexable : m.state.RegistryIndexable)
    (S : Finset ℕ) (inside : ∀ j ∈ S, j < m.state.validators.data.size) {b E O T U : ℕ}
    (scored : ∀ j ∈ S, ∀ (altair : .altair ≤ m.fork) s,
      (m.state.inactivityScores altair).data[j]? = some s → s.toNat ≤ b)
    (weight : ∑ j ∈ S, eligibleWeight m.state j ≤ E)
    (orbitLe : ∀ set, getAttestingSet m.state pq (getPreviousEpoch m.state) = .ok set →
      orbitWeight m.state set S ≤ O)
    (floor : ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (positive : 0 < T)
    (uplift : ∀ set, getAttestingSet m.state pq (getPreviousEpoch m.state) = .ok set →
      0 < set.orbit.data.size → set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    ∑ j ∈ S, stepGain j (Step.slot (checks := checks) ok) ≤
        flagRewardPrice preset E T + (U - 1) * flagRewardPrice preset O T ∧
      ∑ j ∈ S, stepLoss j (Step.slot (checks := checks) ok) ≤
        flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T +
          E * (b + config.INACTIVITY_SCORE_BIAS.toNat) /
            (config.INACTIVITY_SCORE_BIAS.toNat *
              (parameters preset .pq).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
  obtain ⟨events, eventsOk⟩ :=
    (Step.slot ok : Step config checks m z).balanceEvents_ok_any_fork
  have same : stepEvents (Step.slot (checks := checks) ok) = events := by
    simp [stepEvents, eventsOk]
  simp only [stepGain, stepLoss, same]
  rcases slot_events_pq ok pq eventsOk with rfl | ⟨cached, post, cachedOk, replayOk, rfl, -⟩
  · simp [credits, charged]
  obtain ⟨just, pass, rewarded, later, -, -, -, split, laterSources, sources⟩ :=
    epochReplay_events (Nat.le_trans (by decide) pq) (epochBalanceReplay_trace replayOk)
  have noWithdrawals : ∀ e ∈ post.2, e.source ≠ .withdrawals := fun e member => by
    rw [split] at member
    rcases List.mem_append.mp member with early | late
    · rcases sources e early with s | s | s <;> simp [s]
    · rcases laterSources e late with s | s | s | ⟨_, s⟩ <;> simp [s]
  simp only [credits_rewards, charged_votes _ _ noWithdrawals]
  exact rewardsPass_le pq lookahead cachedOk replayOk wellFormed indexable S inside scored weight
    orbitLe floor positive uplift

end EthLib.Consensus.PinMove
