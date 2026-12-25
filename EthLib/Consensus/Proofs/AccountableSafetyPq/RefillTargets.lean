module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.RefillRises
public import EthLib.Consensus.Proofs.AccountableSafetyPq.ProposerCreditTight

/-!
# Proofs: the refill row's observed term narrowed by target, and its instantiation

A consolidation credit into a key at Izar's maximum cap at `x` refills it at most to that cap.

So such a key pays the smaller of its consolidation credits and the rest of its headroom form.

The block reward credits are priced per epoch, and the row is tied to a run: task 516.
-/

@[expose] public section

namespace EthLib.Consensus

open Base DirectSafety Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The consolidation credits per position -/

/-- What the consolidation events credit position `j`. -/
def consolidationCreditsAt (j : Nat) (events : List (BalanceEvent preset)) : Nat :=
  ((events.filter fun e => e.source = .consolidations).map (StakeFall.creditAt j)).sum

/-- A sublist takes from a sum of naturals. -/
private theorem sum_map_le_of_sublist {α : Type} (f : α → Nat) {l₁ l₂ : List α}
    (sub : List.Sublist l₁ l₂) : (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega

/-- **A position's credits are its consolidation credits and the credits of the other events.** -/
theorem credits_eq_consolidations (j : Nat) (events : List (BalanceEvent preset)) :
    StakeFall.credits j events =
      StakeFall.credits j (events.filter fun e => e.source ≠ .consolidations) +
        consolidationCreditsAt j events := by
  induction events with
  | nil => simp [StakeFall.credits, consolidationCreditsAt]
  | cons e rest ih =>
    simp only [StakeFall.credits, consolidationCreditsAt] at ih ⊢
    by_cases c : e.source = .consolidations <;> simp [c] at ih ⊢ <;> omega

open DirectSafety.Apriori.Internal in
/-- **Events of four sources credit `P` their rewards, deposits, slashing pool and consolidations.**

It is `credits_sum_le_sources` with the consolidation credits read at the positions of `P`. -/
theorem credits_sum_le_sources_at (P : Finset Nat) (events : List (BalanceEvent preset))
    (bounded : ∀ e ∈ events, e.credits ≤ e.creditLimit)
    (sources : ∀ e ∈ events, 0 < e.creditLimit → e.source = .rewards ∨ e.source = .slashings ∨
      e.source = .deposits ∨ e.source = .consolidations) :
    ∑ j ∈ P, StakeFall.credits j events ≤
      ∑ j ∈ P, (events.map (rewardCredit j)).sum + ∑ j ∈ P, depositCredits j events +
        sourceCredits .slashings events + ∑ j ∈ P, consolidationCreditsAt j events := by
  set others := events.filter fun e => e.source ≠ .consolidations
  have other := credits_sum_le_sources P others
    (fun e member => bounded e (List.mem_filter.mp member).1)
    (fun e member => sources e (List.mem_filter.mp member).1)
  have split : ∑ j ∈ P, StakeFall.credits j events =
      ∑ j ∈ P, StakeFall.credits j others + ∑ j ∈ P, consolidationCreditsAt j events := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => credits_eq_consolidations j events
  have rewards : ∑ j ∈ P, (others.map (rewardCredit j)).sum ≤
      ∑ j ∈ P, (events.map (rewardCredit j)).sum :=
    Finset.sum_le_sum fun j _ => sum_map_le_of_sublist _ List.filter_sublist
  have deposits : ∑ j ∈ P, depositCredits j others ≤ ∑ j ∈ P, depositCredits j events :=
    Finset.sum_le_sum fun j _ => sum_map_le_of_sublist _ (List.filter_sublist.filter _)
  have slashings : sourceCredits .slashings others ≤ sourceCredits .slashings events :=
    sum_map_le_of_sublist _ List.filter_sublist
  have consolidations : sourceCredits .consolidations others = 0 := by
    unfold sourceCredits
    refine List.sum_eq_zero fun c member => ?_
    obtain ⟨e, inOthers, rfl⟩ := List.mem_map.mp member
    have not : e.source ≠ .consolidations := by
      simpa using (List.mem_filter.mp inOthers).2
    simp [not]
  omega

/-! ## A key at Izar's maximum cap at `x`: the minimum on its consolidation credits -/

/-- The consolidation charge of position `i` at the cap at `x`: the smaller of two prices.

One is its consolidation credits.

The other is the rest of its headroom form: its headroom at `x`, its penalties and its partials.

It also has the opening deficit and the opening sweep excess at `x`.

No consolidation credit to the position suffices for it to be 0.

Even with positive credits, it is 0 if the other price is 0.

That needs no headroom, no opening deficit and no sweep excess at `x`.

It also needs no penalty and no partial on the tail.

Starting at the maximum cap alone does not force 0. -/
noncomputable def consolidationMinAt (x : ForkedBeaconState preset) (i : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  min (consolidationCreditsAt i events)
    (StakeFall.capAt x i - effectiveAt x i + StakeFall.penalties i events +
      StakeFall.partials i events + openingDeficitAt x i + StakeFall.openingSweepExcessAt x i)

/-- **From Izar, a position at the maximum cap at `x` pays its consolidations at a minimum.**

Its rise charge and consolidation credits are within its credits, window term and opening surplus.

They also take `consolidationMinAt`.

The cap does not rise (`capAt_le_of_max`), so the headroom form charges no credits. -/
theorem riseMinAt_add_consolidations_le {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x u) (caps : CapOrder preset)
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (izar : .izar ≤ x.fork) {i : Nat}
    (inside : i < x.state.validators.data.size)
    (atMax : StakeFall.capAt x i = preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
    (events : List (BalanceEvent preset)) :
    riseMinAt x u i events + consolidationCreditsAt i events ≤
      StakeFall.credits i events + StakeFall.windowTerm preset + openingSurplusAt x i +
        consolidationMinAt x i events := by
  have stays := capAt_le_of_max genesis history tail caps raised izar atMax
  have split := credits_eq_consolidations i events
  have byHeadroom : riseMinAt x u i events ≤ headroomRiseAt x u i events :=
    (Nat.min_le_left _ _).trans (Nat.min_le_right _ _)
  have byCredits : riseMinAt x u i events ≤ creditRiseAt x i events := Nat.min_le_right _ _
  simp only [headroomRiseAt, inside, stays, ↓reduceIte] at byHeadroom
  simp only [creditRiseAt] at byCredits
  unfold consolidationMinAt
  omega

/-! ## The recent keys split by target -/

/-- The recent keys at `u` that are present at `x` with their cap at Izar's maximum there. -/
noncomputable def cappedRecentKeys (x u : ForkedBeaconState preset) : Finset BLSPubkey :=
  (recentRefKeys u.state).filter fun k => keyPosition u.state k < x.state.validators.data.size ∧
    StakeFall.capAt x (keyPosition u.state k) = preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat

open DirectSafety.Apriori.Internal in
/-- **The recent keys' credit rises, each capped key at its consolidation minimum.**

A capped key pays `consolidationMinAt` in place of its consolidation credits.

Every other recent key pays its consolidation credits at its own position.

It is `Run.recentCreditRises_le_newDeposits` without the whole tail's consolidation pool. -/
theorem Run.recentCreditRises_le_targets {g x u : ForkedBeaconState preset}
    -- The state `g` is a genesis state, and a run goes from `g` to `x`.
    (genesis : Genesis config checks g) (history : Run config checks g x)
    -- A tail goes from `x` to `u`, `x` is at Izar or later, and the preset orders its caps.
    (tail : Run config checks x u) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- From Izar, the largest effective balance of Electra is at most that of Izar.
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {high : Nat} {events : List (BalanceEvent preset)}
    -- The tail replays to the balance events `events`.
    (replayed : tail.balanceEvents high = .ok events) :
    -- The rise charges per key of the recent keys of `u` are at most the following sum.
    riseChargesMin x u (recentRefKeys u.state) events ≤
      -- The rewards of the recent keys.
      ∑ j ∈ (recentRefKeys u.state).image (keyPosition u.state),
          (events.map (rewardCredit j)).sum +
        -- The credits of the deposits that created recent keys after `x`.
        newDepositCredits x ((recentRefKeys u.state).image (keyPosition u.state)) events +
        -- What the slashing events credit.
        sourceCredits .slashings events +
        -- The consolidation credits of each recent key that is not capped.
        ∑ k ∈ recentRefKeys u.state \ cappedRecentKeys x u,
          consolidationCreditsAt (keyPosition u.state k) events +
        -- The consolidation minimum of each capped recent key.
        ∑ k ∈ cappedRecentKeys x u, consolidationMinAt x (keyPosition u.state k) events +
        -- A window term for each recent key.
        (recentRefKeys u.state).card * StakeFall.windowTerm preset +
        -- The opening surplus at `x` of each recent key.
        ∑ k ∈ recentRefKeys u.state, openingSurplusAt x (keyPosition u.state k) := by
  classical
  have sub : cappedRecentKeys x u ⊆ recentRefKeys u.state := Finset.filter_subset _ _
  -- The recent keys sit at distinct positions at `u`.
  have injective : Set.InjOn (keyPosition u.state) (recentRefKeys u.state) := by
    intro k member k' member' same
    obtain ⟨v, read, key⟩ := keyPosition_spec (present_of_recentRefKeys member)
    obtain ⟨v', read', key'⟩ := keyPosition_spec (present_of_recentRefKeys member')
    rw [same, read'] at read
    rw [← key, ← key', Option.some.inj read]
  -- A capped key pays its consolidation minimum; every other key pays its credit form.
  have capped : ∑ k ∈ cappedRecentKeys x u, (riseMinAt x u (keyPosition u.state k) events +
        consolidationCreditsAt (keyPosition u.state k) events) ≤
      ∑ k ∈ cappedRecentKeys x u, (StakeFall.credits (keyPosition u.state k) events +
        StakeFall.windowTerm preset + openingSurplusAt x (keyPosition u.state k) +
        consolidationMinAt x (keyPosition u.state k) events) :=
    Finset.sum_le_sum fun k member => by
      obtain ⟨-, inside, atMax⟩ := Finset.mem_filter.mp member
      have izar : .izar ≤ x.fork := Nat.le_trans (by decide) pq
      exact riseMinAt_add_consolidations_le genesis history tail caps (raised izar) izar inside
        atMax events
  have others : ∑ k ∈ recentRefKeys u.state \ cappedRecentKeys x u,
        riseMinAt x u (keyPosition u.state k) events ≤
      ∑ k ∈ recentRefKeys u.state \ cappedRecentKeys x u,
        creditRiseAt x (keyPosition u.state k) events :=
    Finset.sum_le_sum fun _ _ => Nat.min_le_right _ _
  simp only [creditRiseAt, Finset.sum_add_distrib] at capped others
  -- The credits split by source, with the consolidations at the recent positions.
  have image : ∑ k ∈ recentRefKeys u.state, StakeFall.credits (keyPosition u.state k) events =
      ∑ j ∈ (recentRefKeys u.state).image (keyPosition u.state), StakeFall.credits j events :=
    (Finset.sum_image (f := fun j => StakeFall.credits j events) injective).symm
  have imageConsolidations : ∑ k ∈ recentRefKeys u.state,
        consolidationCreditsAt (keyPosition u.state k) events =
      ∑ j ∈ (recentRefKeys u.state).image (keyPosition u.state), consolidationCreditsAt j events :=
    (Finset.sum_image (f := fun j => consolidationCreditsAt j events) injective).symm
  obtain ⟨found, foundOk, bounded⟩ := history.balanceEvents_bounded tail genesis high
  rw [replayed, Except.ok.injEq] at foundOk
  subst foundOk
  have sources := credits_sum_le_sources_at ((recentRefKeys u.state).image (keyPosition u.state))
    events (fun e member => (bounded e member).1)
    (Run.creditSources_pq genesis history tail pq replayed)
  have deposits := Run.depositCredits_eq_new genesis history tail pq replayed
    ((recentRefKeys u.state).image (keyPosition u.state))
  have riseSplit := Finset.sum_sdiff sub
    (f := fun k => riseMinAt x u (keyPosition u.state k) events)
  have creditSplit := Finset.sum_sdiff sub
    (f := fun k => StakeFall.credits (keyPosition u.state k) events)
  have consolidationSplit := Finset.sum_sdiff sub
    (f := fun k => consolidationCreditsAt (keyPosition u.state k) events)
  have surplusSplit := Finset.sum_sdiff sub
    (f := fun k => openingSurplusAt x (keyPosition u.state k))
  have windows : ∑ k ∈ recentRefKeys u.state \ cappedRecentKeys x u, StakeFall.windowTerm preset +
      ∑ k ∈ cappedRecentKeys x u, StakeFall.windowTerm preset =
        (recentRefKeys u.state).card * StakeFall.windowTerm preset := by
    rw [Finset.sum_sdiff sub, Finset.sum_const, smul_eq_mul]
  unfold riseChargesMin
  omega

open DirectSafety.Apriori.Internal in
/-- **Task 515's bound with the recent keys split by target.**

It is `Run.balanceChargesMinNoPartials_le_refill` with `Run.recentCreditRises_le_targets`.

The whole tail's consolidation pool becomes the consolidation credits into the uncapped recent keys.

The capped keys pay their consolidation minimum. -/
theorem Run.balanceChargesMinNoPartials_le_targets {g x u : ForkedBeaconState preset}
    -- The state `g` is a genesis state, and a run goes from `g` to `x`.
    (genesis : Genesis config checks g) (history : Run config checks g x)
    -- A tail goes from `x` to `u`, `x` is at Izar or later, and the preset orders its caps.
    (tail : Run config checks x u) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- From Izar, the largest effective balance of Electra is at most that of Izar.
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The longest seed lookahead exceeds the least one.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The withdrawal delay is at least one epoch.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The tail spans fewer epochs than half the slashings vector, rounded up.
    (short : (getCurrentEpoch u.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    -- The tail replays to the balance events `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- The floor `T` is positive.
    {T U : Nat} (positive : 0 < T)
    -- Each state of the tail has a base reward total of at least `T`.
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    -- From Izar, each orbit of the tail was drawn from at most `U` candidates per member.
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    -- No position unslashed at `x` is slashed at `u`.
    (noSlashing : (newlySlashed x u).card = 0) :
    -- The charges per key without the fall partials are at most the following sum.
    balanceChargesMinNoPartials tail high ≤
      -- Twice the flag price and the inactivity penalties of the reference keys of `x`.
      2 * (tail.flagsPrice (refKeys x.state).card T U +
          tail.inactivityPenalties ((refKeys x.state).image (keyPosition x.state))) +
        -- The rewards of the recent keys of `u`.
        ∑ j ∈ (recentRefKeys u.state).image (keyPosition u.state),
          (events.map (rewardCredit j)).sum +
        -- The credits of the deposits that created recent keys after `x`.
        newDepositCredits x ((recentRefKeys u.state).image (keyPosition u.state)) events +
        -- The consolidation credits of each recent key that is not capped.
        ∑ k ∈ recentRefKeys u.state \ cappedRecentKeys x u,
          consolidationCreditsAt (keyPosition u.state k) events +
        -- The consolidation minimum of each capped recent key.
        ∑ k ∈ cappedRecentKeys x u, consolidationMinAt x (keyPosition u.state k) events +
        -- A window term for each recent key.
        (recentRefKeys u.state).card * StakeFall.windowTerm preset +
        -- The opening surplus at `x` of each recent key.
        ∑ k ∈ recentRefKeys u.state, openingSurplusAt x (keyPosition u.state k) +
        -- Twice the rise charges per key of the recent keys of `u` outside its reference keys.
        2 * riseChargesMin x u (recentRefKeys u.state \ refKeys u.state) events := by
  classical
  have tailEv : tailEvents tail high = events := by
    simp [tailEvents, replayed, Except.toOption]
  have presentX : ∀ k ∈ refKeys x.state, ∃ v ∈ x.state.validators.data.toList, v.pubkey = k :=
    fun k member => present_of_recentRefKeys (refKeys_subset_recentRefKeys _ member)
  have fallPen := Run.penalties_keys_le_inactivity genesis history tail pq caps raised lookahead
    delay
    short replayed (refKeys x.state) (Nat.le_refl _) presentX
    (fun k member => keyPosition_lt (presentX k member))
    (fun k member flagged => by
      obtain ⟨v, read, key⟩ := keyPosition_spec (presentX k member)
      simp only [slashedFlagAt, read, Option.map_some, Option.some.injEq] at flagged
      simp only [refKeys, Finset.mem_filter] at member
      exact member.2 ⟨v, Array.mem_toList_iff.mpr (Array.mem_of_getElem? read), key, flagged⟩)
    positive floor uplift
  rw [noSlashing, Nat.zero_mul, Nat.add_zero] at fallPen
  have rises := Run.recentCreditRises_le_targets genesis history tail pq caps raised replayed
  have slashings := Run.slashingCredits_eq_zero genesis history tail pq caps raised replayed
    noSlashing
  unfold balanceChargesMinNoPartials fallPenaltiesAt
  rw [tailEv]
  omega

/-! ## The falls priced at the leak epochs -/

/-- **A key's score bound grows only by the bias at each leak epoch of the run.** -/
theorem Run.scoreBound_le_leaks {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (j start : Nat) :
    run.scoreBound j start ≤ start + config.INACTIVITY_SCORE_BIAS.toNat * run.leakEpochs := by
  induction run with
  | nil => simp [Run.scoreBound]
  | snoc pre step ih =>
    have sum : (pre.snoc step).leakEpochs = pre.leakEpochs + Step.leakEpoch step := rfl
    have grow := Nat.mul_le_mul_left config.INACTIVITY_SCORE_BIAS.toNat
      (Nat.le_add_right pre.leakEpochs (Step.leakEpoch step))
    rw [sum]
    simp only [Run.scoreBound]
    split
    · rename_i leak
      rw [leak, Nat.mul_add, Nat.mul_one]
      omega
    split <;> omega

open DirectSafety.Apriori.Internal in
/-- **From PQ, the inactivity penalties of positions inside `x`, priced at the run's leak epochs.**

Each epoch charges each key at most the cap times its score bound, over the inactivity quotient.

That score bound is the scores' bound at `x` and the bias at each leak epoch so far. -/
theorem Run.inactivityPenalties_le_leakPrice {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x) (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (run : Run config checks x y) (P : Finset Nat) {K : Nat} (few : P.card ≤ K)
    (inside : ∀ j ∈ P, j < x.state.validators.data.size) {bound : Nat}
    (scored : ScoresAtMost bound x) :
    run.inactivityPenalties P ≤
      run.leakPenaltyPrice 0 (K * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) bound := by
  induction run with
  | nil => simp [Run.inactivityPenalties, Run.stepSum, Run.leakPenaltyPrice]
  | @snoc m z pre step ih =>
    have split : (pre.snoc step).inactivityPenalties P =
        pre.inactivityPenalties P + ∑ j ∈ P, Step.inactivityPenalty j step := rfl
    rw [split]
    simp only [Run.leakPenaltyPrice, Nat.zero_add]
    refine Nat.add_le_add ih ?_
    cases step with
    | block engine signed due ok => simp [Step.inactivityPenalty]
    | slot ok =>
      by_cases next : epochAt z = epochAt m + 1
      swap
      · simp [Step.inactivityPenalty, next]
      have cross : Step.epochCross (Step.slot ok : Step config checks m z) = 1 := by
        simp only [Step.epochCross, next, ↓reduceIte]
      rw [cross, Nat.one_mul]
      set s := bound + config.INACTIVITY_SCORE_BIAS.toNat * (pre.snoc (Step.slot ok)).leakEpochs
      -- Each key pays at most the cap times `s`, over the quotient.
      have each : ∀ j ∈ P, Step.inactivityPenalty j (Step.slot ok : Step config checks m z) ≤
          preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat * s / inactivityQuotient preset config := by
        intro j member
        have insideM : j < m.state.validators.data.size :=
          Nat.lt_of_lt_of_le (inside j member) (registryGrows_of_chainSteps pre.chainSteps)
        have paid :=
          (Step.inactivityPenalty_le genesis history caps raised pq lookahead recovers pre ok
          insideM (start := bound) fun altair score found =>
            scored altair score (Array.mem_of_getElem? found)).1
        have scoreLe := (pre.snoc (Step.slot ok)).scoreBound_le_leaks j bound
        exact paid.trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ scoreLe))
      calc ∑ j ∈ P, Step.inactivityPenalty j (Step.slot ok : Step config checks m z)
          ≤ P.card * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat * s /
              inactivityQuotient preset config) := by
            rw [← smul_eq_mul]
            exact Finset.sum_le_card_nsmul _ _ _ each
        _ ≤ P.card * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat * s) /
              inactivityQuotient preset config := Nat.mul_div_le_mul_div_assoc _ _ _
        _ ≤ K * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat * s /
              inactivityQuotient preset config := by
            rw [Nat.mul_assoc]
            exact Nat.div_le_div_right (Nat.mul_le_mul_right _ few)

open DirectSafety.Apriori.Internal in
/-- **From PQ, the flag price and inactivity penalties of at most `K` keys, at `leakPenaltySum`.**

The run crosses at most `n` epochs, at most `L` of them in a leak.

The scores are at most `bound` at `x`.
-/
theorem Run.flagsInactivity_le_leakSum {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x) (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (run : Run config checks x y) (P : Finset Nat) {c K : Nat} (keys : c ≤ K) (few : P.card ≤ K)
    (inside : ∀ j ∈ P, j < x.state.validators.data.size) {bound : Nat}
    (scored : ScoresAtMost bound x) (T U : Nat) {n L : Nat} (epochs : epochAt y - epochAt x ≤ n)
    (leaks : run.leakEpochs ≤ L) :
    run.flagsPrice c T U + run.inactivityPenalties P ≤
      leakPenaltySum preset config
        (flagPenaltyPrice preset (K * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T +
          (U - 1) * flagPenaltyPrice preset
            (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T)
        (K * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) bound n L := by
  have penalties := Run.inactivityPenalties_le_leakPrice genesis history caps raised pq lookahead
    recovers run P few inside scored
  have priced : run.leakPenaltyPrice 0 (K * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) bound ≤
      leakPenaltySum preset config 0 (K * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) bound n L :=
    (run.leakPenaltyPrice_le 0 _ bound leaks).trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono epochs))
  have flags : run.flagsPrice c T U ≤ n *
      (flagPenaltyPrice preset (K * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T +
        (U - 1) * flagPenaltyPrice preset
          (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T) := by
    unfold Run.flagsPrice
    refine Nat.mul_le_mul epochs (Nat.add_le_add_right (flagPenaltyPrice_mono T ?_) _)
    exact Nat.mul_le_mul_right _ keys
  have split : ∀ F E : Nat, leakPenaltySum preset config F E bound n L =
      n * F + leakPenaltySum preset config 0 E bound n L := by
    intro F E
    simp only [leakPenaltySum, Nat.zero_add, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
  rw [split]
  omega

/-! ## The reward credits: blocks and one price per epoch -/

open DirectSafety.Apriori.Internal in
/-- **From PQ, the reward credits of at most `c` positions: their blocks and one price per epoch.**

It is `Run.rewardCredits_le` with every premise but `floor` and `uplift` read from the run.

Each position weighs at most the cap, and the orbit at most `ORBIT_SIZE` caps. -/
theorem Run.rewardCredits_le_capped {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (window : RingWindow preset) {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events) (S : Finset Nat) {c : Nat} (few : S.card ≤ c)
    {T U : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    ∑ j ∈ S, (events.map (rewardCredit j)).sum ≤
      Run.blockRewardCredits S tail + (epochAt y - epochAt x) *
        epochRewardPrice preset (c * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
          (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T U := by
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  refine tail.rewardCredits_le pq lookahead replayed S
    (history.attestingSetsWellFormed window.seedRoom (.of_lt early _)) positive
    (fun pre _ _ => ⟨((history.append pre).invariant genesis.invariant).registryIndexable,
      reachable_balancesMatch (history.append pre) genesis⟩) ?_
    (fun pre _ _ late set read => orbitWeight_le_orbitSize genesis (history.append pre) caps
      (fun _ => raised (Nat.le_trans (by decide) pq)) late
      read S) floor uplift
  intro m pre _ _
  have late : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
  calc ∑ j ∈ S, eligibleWeight m.state j
      ≤ S.card * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
        rw [← smul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun j _ =>
          eligibleWeight_le_max genesis (history.append pre) caps
            (fun _ => raised (Nat.le_trans (by decide) pq)) late j
    _ ≤ c * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := Nat.mul_le_mul_right _ few

/-- The block reward price of a tail crossing `n` epochs, at `ORBIT_SIZE` caps (task 492). -/
def blockRewardPrice (preset : Preset) (config : Config) (T U n : Nat) : Nat :=
  (2 + n) * ((config.CORE_SIZE.toNat * capRewardAt preset T +
    config.ORBIT_SIZE.toNat * (max U 1 * capRewardAt preset T)) * flagWeightTotal Fork.pq) / 448

/-- **From PQ, a tail's block reward credits to any positions are at most `blockRewardPrice`.**

It is `Run.proposerCredits_le_attesting_cap` read at the tail's own epoch count, at most `n`.

Its `floor` reads the total for every config, and its `uplift` covers both recent epochs' sets. -/
theorem Run.blockRewardCredits_le_price {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (S : Finset Nat) (fits : ∀ i ∈ S, i < 2 ^ 64) {T U : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∀ (config : Config) total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (pqM : .pq ≤ m.fork) epoch set,
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state pqM epoch = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    {n : Nat} (epochs : epochAt y - epochAt x ≤ n) :
    Run.blockRewardCredits S tail ≤ blockRewardPrice preset config T U n := by
  have main := Run.proposerCredits_le_attesting_cap genesis history tail pq caps raised window
    twoSlots S
    fits positive floor fun pre rest split late epoch set recent read _ =>
      uplift pre rest split late epoch set recent read
  have longer := Nat.mul_le_mul_right
    ((config.CORE_SIZE.toNat * capRewardAt preset T +
      config.ORBIT_SIZE.toNat * (max U 1 * capRewardAt preset T)) * flagWeightTotal Fork.pq)
    (Nat.add_le_add_left epochs 2)
  unfold blockRewardPrice
  exact (Nat.le_div_iff_mul_le (by decide)).mpr (main.trans longer)

/-! ## The refill row tied to a run

The pricing inputs stay symbolic while the bounds compose.

The mainnet rows specialize afterwards. -/

open DirectSafety.Apriori.Internal in
-- Keep the pricing inputs symbolic while composing the bounds.
--
-- Specialize afterward to keep closed mainnet arithmetic out of the composition's conversion.
private theorem balanceChargesMinNoPartials_le_refillPrice {g x u : ForkedBeaconState preset}
    -- The state `g` is a genesis state, and a run goes from `g` to `x`.
    (genesis : Genesis config checks g) (history : Run config checks g x)
    -- A tail goes from `x` to `u`, `x` is at Izar or later, and the preset orders its caps.
    (tail : Run config checks x u) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- From Izar, the largest effective balance of Electra is at most that of Izar.
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The longest seed lookahead exceeds the least one.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The withdrawal delay is at least one epoch.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The inactivity score bias is at most the recovery rate.
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    -- The preset has the ring window.
    (window : RingWindow preset)
    -- The tail spans fewer epochs than half the slashings vector, rounded up.
    (short : (getCurrentEpoch u.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    -- The tail replays to the balance events `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- Every inactivity score of `x` is zero, and the floor `T` is positive.
    (scored : ScoresAtMost 0 x) {T U R S : Nat} (positive : 0 < T)
    -- Each state of the tail has a base reward total of at least `T`.
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    -- From Izar, each orbit of the tail was drawn from at most `U` candidates per member.
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    -- At most `R` reference keys at `x`, and at most `S` recent keys at `u`.
    (referenceKeys : (refKeys x.state).card ≤ R) (recentKeys : (recentRefKeys u.state).card ≤ S)
    -- No position unslashed at `x` is slashed at `u`.
    (noSlashing : (newlySlashed x u).card = 0)
    -- The tail spans at most `n` epochs, and at most `L` of them leak.
    {n L : Nat} (epochs : epochAt u - epochAt x ≤ n) (leaks : tail.leakEpochs ≤ L) :
    -- The charges per key without the fall partials are at most the following sum.
    balanceChargesMinNoPartials tail high ≤
      -- Twice the leak penalty price of `n` epochs, for `R` reference keys and the orbit.
      2 * leakPenaltySum preset config
          (flagPenaltyPrice preset (R * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T +
            (U - 1) * flagPenaltyPrice preset
              (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T)
          (R * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) 0 n L +
        -- A window term for each of `S` keys.
        S * StakeFall.windowTerm preset +
        -- The reward price of `n` epochs, for `S` keys and the orbit.
        n * epochRewardPrice preset (S * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
          (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T U +
        -- Twice the rise charges per key of the recent keys of `u` outside its reference keys.
        2 * riseChargesMin x u (recentRefKeys u.state \ refKeys u.state) events +
        -- The block rewards, new deposits, consolidations and opening surplus of the recent keys.
        (Run.blockRewardCredits ((recentRefKeys u.state).image (keyPosition u.state)) tail +
          newDepositCredits x ((recentRefKeys u.state).image (keyPosition u.state)) events +
          sourceCredits .consolidations events +
          ∑ k ∈ recentRefKeys u.state, openingSurplusAt x (keyPosition u.state k)) := by
  have main := Run.balanceChargesMinNoPartials_le_refill genesis history tail pq caps raised
    lookahead delay short replayed positive floor uplift noSlashing
  have presentX : ∀ k ∈ refKeys x.state, ∃ v ∈ x.state.validators.data.toList, v.pubkey = k :=
    fun k member => present_of_recentRefKeys (refKeys_subset_recentRefKeys _ member)
  have falls := Run.flagsInactivity_le_leakSum genesis history caps raised pq lookahead recovers
    tail
    ((refKeys x.state).image (keyPosition x.state)) referenceKeys
    (Finset.card_image_le.trans referenceKeys)
    (fun j member => by
      obtain ⟨k, inRef, rfl⟩ := Finset.mem_image.mp member
      exact keyPosition_lt (presentX k inRef)) scored T U epochs leaks
  have rewards := Run.rewardCredits_le_capped genesis history tail pq caps raised lookahead window
    replayed ((recentRefKeys u.state).image (keyPosition u.state))
    (Finset.card_image_le.trans recentKeys) positive floor uplift
  have rewardEpochs := Nat.mul_le_mul_right (epochRewardPrice preset
    (S * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
    (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T U) epochs
  have windows := Nat.mul_le_mul_right (StakeFall.windowTerm preset) recentKeys
  omega

/-- **Task 515's bound at mainnet: the charges are at most `refillRowMainnet`.**

It reads T = 34,000,000 ETH, U = 10, scores 0 at `x` and nothing newly slashed.

It takes at most 7,168 / 14,336 keys, at most `n` epochs and at most `L` leak epochs.

`B` is the boundary's per-key minimum, observed as in task 512.

`D` is the recent keys' block reward credits, the consolidation pool and the opening surplus.

It also holds the deposits of the recent keys that joined after `x`. All are observed. -/
theorem Run.balanceChargesMinNoPartials_le_refillRow {checks : SignatureChecks}
    -- The states `g`, `x` and `u` are mainnet states.
    {g x u : ForkedBeaconState Preset.mainnet}
    -- The state `g` is a genesis state, and a run goes from `g` to `x`.
    (genesis : Genesis Config.mainnet checks g) (history : Run Config.mainnet checks g x)
    -- A tail goes from `x` to `u`, and `x` is at Izar or later.
    (tail : Run Config.mainnet checks x u) (pq : .pq ≤ x.fork)
    -- The tail spans fewer epochs than half the slashings vector, rounded up.
    (short : (getCurrentEpoch u.state).toNat +
        (Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent Preset.mainnet)}
    -- The tail replays to the balance events `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- Every inactivity score of `x` is zero.
    (scored : ScoresAtMost 0 x)
    -- Each state of the tail has a base reward total of at least 34,000,000 ETH.
    (floor : ∀ {m : ForkedBeaconState Preset.mainnet} (pre : Run Config.mainnet checks x m)
      (rest : Run Config.mainnet checks m u), tail = pre.append rest →
      ∀ total, getBaseRewardTotal Config.mainnet m.state = .ok total →
        34000000 * 10 ^ 9 ≤ total.toNat)
    -- From Izar, each orbit of the tail was drawn from at most 10 candidates per member.
    (uplift : ∀ {m : ForkedBeaconState Preset.mainnet} (pre : Run Config.mainnet checks x m)
      (rest : Run Config.mainnet checks m u), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ 10 * set.orbit.data.size)
    -- There are at most 7,168 reference keys at `x`.
    (referenceKeys : (refKeys x.state).card ≤ 7168)
    -- There are at most 14,336 recent keys at `u`.
    (recentKeys : (recentRefKeys u.state).card ≤ 14336)
    -- No position unslashed at `x` is slashed at `u`.
    (noSlashing : (newlySlashed x u).card = 0)
    -- The tail spans at most `n` epochs, and at most `L` of them leak.
    {n L : Nat} (epochs : epochAt u - epochAt x ≤ n) (leaks : tail.leakEpochs ≤ L) :
    -- The charges per key without the fall partials are at most the mainnet row.
    balanceChargesMinNoPartials tail high ≤
      -- The row reads the rise charges of the recent keys of `u` outside its reference keys.
      refillRowMainnet n L (riseChargesMin x u (recentRefKeys u.state \ refKeys u.state) events)
        -- It also reads the block rewards, deposits, consolidations and surplus of the recent keys.
        (Run.blockRewardCredits ((recentRefKeys u.state).image (keyPosition u.state)) tail +
          newDepositCredits x ((recentRefKeys u.state).image (keyPosition u.state)) events +
          sourceCredits .consolidations events +
          ∑ k ∈ recentRefKeys u.state, openingSurplusAt x (keyPosition u.state k)) :=
  balanceChargesMinNoPartials_le_refillPrice genesis history tail pq CapOrder.mainnet
    (fun _ => by decide) (by decide)
    (by decide) (by decide) RingWindow.mainnet short replayed scored (by decide)
    floor uplift referenceKeys recentKeys noSlashing epochs leaks

/-! ## The narrowed row: block rewards priced, consolidations by target -/

open DirectSafety.Apriori.Internal in
-- Keep the pricing inputs symbolic while composing the bounds, as above.
private theorem balanceChargesMinNoPartials_le_narrowPrice {g x u : ForkedBeaconState preset}
    -- The state `g` is a genesis state, and a run goes from `g` to `x`.
    (genesis : Genesis config checks g) (history : Run config checks g x)
    -- A tail goes from `x` to `u`, `x` is at Izar or later, and the preset orders its caps.
    (tail : Run config checks x u) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- From Izar, the largest effective balance of Electra is at most that of Izar.
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The longest seed lookahead exceeds the least one.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The withdrawal delay is at least one epoch.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The inactivity score bias is at most the recovery rate.
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    -- The preset has the ring window.
    (window : RingWindow preset)
    -- The tail spans fewer epochs than half the slashings vector, rounded up.
    (short : (getCurrentEpoch u.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    -- The tail replays to the balance events `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- Every inactivity score of `x` is zero, and the floor `T` is positive.
    (scored : ScoresAtMost 0 x) {T U R S : Nat} (positive : 0 < T)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- Each state of the tail has a base reward total of at least `T`, in any configuration.
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest →
      ∀ (config : Config) total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    -- From Izar, each orbit of the tail was drawn from at most `U` candidates per member.
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest → ∀ (pqM : .pq ≤ m.fork) epoch set,
      -- The epoch is the previous or the current one of the state.
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state pqM epoch = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    -- At most `R` reference keys at `x`, and at most `S` recent keys at `u`.
    (referenceKeys : (refKeys x.state).card ≤ R) (recentKeys : (recentRefKeys u.state).card ≤ S)
    -- No position unslashed at `x` is slashed at `u`.
    (noSlashing : (newlySlashed x u).card = 0)
    -- The tail spans at most `n` epochs, and at most `L` of them leak.
    {n L : Nat} (epochs : epochAt u - epochAt x ≤ n) (leaks : tail.leakEpochs ≤ L) :
    -- The charges per key without the fall partials are at most the following sum.
    balanceChargesMinNoPartials tail high ≤
      -- Twice the leak penalty price of `n` epochs, for `R` reference keys and the orbit.
      2 * leakPenaltySum preset config
          (flagPenaltyPrice preset (R * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T +
            (U - 1) * flagPenaltyPrice preset
              (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T)
          (R * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) 0 n L +
        -- A window term for each of `S` keys.
        S * StakeFall.windowTerm preset +
        -- The reward price of `n` epochs, for `S` keys and the orbit.
        n * epochRewardPrice preset (S * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
          (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T U +
        -- Twice the rise charges per key of the recent keys of `u` outside its reference keys.
        2 * riseChargesMin x u (recentRefKeys u.state \ refKeys u.state) events +
        -- The block reward price of `n` epochs.
        (blockRewardPrice preset config T U n +
          -- The new deposits of the recent keys.
          (newDepositCredits x ((recentRefKeys u.state).image (keyPosition u.state)) events +
            -- The consolidation credits of each recent key that is not capped.
            ∑ k ∈ recentRefKeys u.state \ cappedRecentKeys x u,
              consolidationCreditsAt (keyPosition u.state k) events +
            -- The consolidation minimum of each capped recent key.
            ∑ k ∈ cappedRecentKeys x u, consolidationMinAt x (keyPosition u.state k) events +
            -- The opening surplus at `x` of each recent key.
            ∑ k ∈ recentRefKeys u.state, openingSurplusAt x (keyPosition u.state k))) := by
  have floorHere : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat :=
    fun pre rest split total read => floor pre rest split config total read
  have upliftPrevious : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size :=
    fun pre rest split late set read => uplift pre rest split late _ set (.inl rfl) read
  have main := Run.balanceChargesMinNoPartials_le_targets genesis history tail pq caps raised
    lookahead delay short replayed positive floorHere upliftPrevious noSlashing
  have presentX : ∀ k ∈ refKeys x.state, ∃ v ∈ x.state.validators.data.toList, v.pubkey = k :=
    fun k member => present_of_recentRefKeys (refKeys_subset_recentRefKeys _ member)
  have falls := Run.flagsInactivity_le_leakSum genesis history caps raised pq lookahead recovers
    tail
    ((refKeys x.state).image (keyPosition x.state)) referenceKeys
    (Finset.card_image_le.trans referenceKeys)
    (fun j member => by
      obtain ⟨k, inRef, rfl⟩ := Finset.mem_image.mp member
      exact keyPosition_lt (presentX k inRef)) scored T U epochs leaks
  have rewards := Run.rewardCredits_le_capped genesis history tail pq caps raised lookahead window
    replayed ((recentRefKeys u.state).image (keyPosition u.state))
    (Finset.card_image_le.trans recentKeys) positive floorHere upliftPrevious
  -- The recent positions at `u` fit 64 bits, since the registry there is indexable.
  have indexable := ((history.append tail).invariant genesis.invariant).registryIndexable
  have blocks := Run.blockRewardCredits_le_price genesis history tail pq caps raised window twoSlots
    ((recentRefKeys u.state).image (keyPosition u.state))
    (fun j member => by
      obtain ⟨k, inR, rfl⟩ := Finset.mem_image.mp member
      exact Nat.lt_of_lt_of_le (keyPosition_lt (present_of_recentRefKeys inR)) indexable)
    positive floor uplift epochs
  have rewardEpochs := Nat.mul_le_mul_right (epochRewardPrice preset
    (S * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
    (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T U) epochs
  have windows := Nat.mul_le_mul_right (StakeFall.windowTerm preset) recentKeys
  omega

/-- The capped mainnet block reward price over `n` epochs: T = 34,000,000 ETH, U = 10. -/
def blockRowMainnet (n : Nat) : Nat :=
  blockRewardPrice Preset.mainnet Config.mainnet (34000000 * 10 ^ 9) 10 n

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**At W = 860 the block reward price is 5,331.943948288 ETH** (`proposerTight_mainnet`). -/
theorem blockRowMainnet_860 : blockRowMainnet 860 = 5331943948288 := by
  have root : Nat.sqrt (34000000 * 10 ^ 9) = 184390889 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have maxeb : Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat = 8192 * 10 ^ 9 := by decide
  have w0 : balanceRewardAt Preset.mainnet (34000000 * 10 ^ 9) (8192 * 10 ^ 9) = 2842624 := by
    rw [balanceRewardAt, root]
    decide
  simp only [blockRowMainnet, blockRewardPrice, capRewardAt_eq, maxeb, w0]
  decide

/-- The narrowed row: `refillRowMainnet` with the block reward credits priced. -/
def narrowRowMainnet (n L B D : Nat) : Nat :=
  refillRowMainnet n L B (blockRowMainnet n + D)

/-- **Task 515's bound at mainnet with D narrowed: the charges are at most `narrowRowMainnet`.**

The labels are those of `Run.balanceChargesMinNoPartials_le_refillRow`.

Two premises are stronger forms of that theorem's, with the same values.

`floor` reads the total for every config, and `uplift` covers the current epoch's set as well.

`D` is the deposits of the recent keys that joined after `x`, which are 0 when none joined.

It also holds the consolidation credits into the uncapped recent keys.

It also holds the capped keys' consolidation minimum and the opening surplus. -/
theorem Run.balanceChargesMinNoPartials_le_narrowRow {checks : SignatureChecks}
    -- The states `g`, `x` and `u` are mainnet states.
    {g x u : ForkedBeaconState Preset.mainnet}
    -- The state `g` is a genesis state, and a run goes from `g` to `x`.
    (genesis : Genesis Config.mainnet checks g) (history : Run Config.mainnet checks g x)
    -- A tail goes from `x` to `u`, and `x` is at Izar or later.
    (tail : Run Config.mainnet checks x u) (pq : .pq ≤ x.fork)
    -- The tail spans fewer epochs than half the slashings vector, rounded up.
    (short : (getCurrentEpoch u.state).toNat +
        (Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent Preset.mainnet)}
    -- The tail replays to the balance events `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- Every inactivity score of `x` is zero.
    (scored : ScoresAtMost 0 x)
    -- Each state of the tail has a base reward total of at least 34,000,000 ETH in any config.
    (floor : ∀ {m : ForkedBeaconState Preset.mainnet} (pre : Run Config.mainnet checks x m)
      (rest : Run Config.mainnet checks m u), tail = pre.append rest →
      ∀ (config : Config) total, getBaseRewardTotal config m.state = .ok total →
        34000000 * 10 ^ 9 ≤ total.toNat)
    -- From Izar, each orbit of the tail was drawn from at most 10 candidates per member.
    (uplift : ∀ {m : ForkedBeaconState Preset.mainnet} (pre : Run Config.mainnet checks x m)
      (rest : Run Config.mainnet checks m u), tail = pre.append rest →
      ∀ (pqM : .pq ≤ m.fork) epoch set,
      -- The epoch is the previous or the current one of the state.
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state pqM epoch = .ok set →
        set.orbitCandidateCount.toNat ≤ 10 * set.orbit.data.size)
    -- There are at most 7,168 reference keys at `x`.
    (referenceKeys : (refKeys x.state).card ≤ 7168)
    -- There are at most 14,336 recent keys at `u`.
    (recentKeys : (recentRefKeys u.state).card ≤ 14336)
    -- No position unslashed at `x` is slashed at `u`.
    (noSlashing : (newlySlashed x u).card = 0)
    -- The tail spans at most `n` epochs, and at most `L` of them leak.
    {n L : Nat} (epochs : epochAt u - epochAt x ≤ n) (leaks : tail.leakEpochs ≤ L) :
    -- The charges per key without the fall partials are at most the narrowed mainnet row.
    balanceChargesMinNoPartials tail high ≤
      -- The row reads the rise charges of the recent keys of `u` outside its reference keys.
      narrowRowMainnet n L (riseChargesMin x u (recentRefKeys u.state \ refKeys u.state) events)
        -- It also reads the new deposits, consolidation credits and surplus of the recent keys.
        (newDepositCredits x ((recentRefKeys u.state).image (keyPosition u.state)) events +
          ∑ k ∈ recentRefKeys u.state \ cappedRecentKeys x u,
            consolidationCreditsAt (keyPosition u.state k) events +
          ∑ k ∈ cappedRecentKeys x u, consolidationMinAt x (keyPosition u.state k) events +
          ∑ k ∈ recentRefKeys u.state, openingSurplusAt x (keyPosition u.state k)) :=
  balanceChargesMinNoPartials_le_narrowPrice genesis history tail pq CapOrder.mainnet
    (fun _ => by decide) (by decide)
    (by decide) (by decide) RingWindow.mainnet short replayed scored (by decide)
    (by decide) floor uplift referenceKeys recentKeys noSlashing epochs leaks

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

At W = 860 without leaks, twice the narrowed row is 257,119.331388456 ETH plus `4 · B + 2 · D`.
-/
theorem narrowRowMainnet_noLeak (B D : Nat) :
    2 * narrowRowMainnet 860 0 B D = 257119331388456 + 4 * B + 2 * D := by
  rw [narrowRowMainnet, refillRowMainnet_noLeak, blockRowMainnet_860]
  omega

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**The narrowed W = 860 row fits the room when `4 · B + 2 · D` fits 3,111,019.67 ETH, else not.**

The bound is 3,111,019.668611544 ETH. -/
theorem narrowRowMainnet_fits_iff (B D : Nat) :
    2 * narrowRowMainnet 860 0 B D ≤ 3368139 * 10 ^ 9 ↔ 4 * B + 2 * D ≤ 3111019668611544 := by
  rw [narrowRowMainnet_noLeak]
  omega

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**With D = 0, the boundary allowance is 777,754.917152886 ETH, sharp to one Gwei.**

This is a sensitivity in observed charges, not a protocol bound on the boundary. -/
theorem narrowRowMainnet_boundary_limit :
    2 * narrowRowMainnet 860 0 777754917152886 0 ≤ 3368139 * 10 ^ 9 ∧
      3368139 * 10 ^ 9 < 2 * narrowRowMainnet 860 0 777754917152887 0 ∧
      ∀ B, 2 * narrowRowMainnet 860 0 B 0 ≤ 3368139 * 10 ^ 9 ↔ B ≤ 777754917152886 := by
  simp only [narrowRowMainnet_noLeak]
  refine ⟨by omega, by omega, ?_⟩
  intro B
  omega

end EthLib.Consensus
