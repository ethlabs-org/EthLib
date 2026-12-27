module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.RingCeiling
public import EthLib.Consensus.Proofs.StakeFall.Window
public import EthLib.Consensus.Proofs.AccountableSafetyPq.InactivityPerKey
public import EthLib.Consensus.Proofs.AccountableSafetyPq.WindowExitsTied
public import EthLib.Consensus.Proofs.AccountableSafetyPq.WsUnwithdrawn
-- The exit bound at a ceiling reuses the private window bounds of the departure traces.
import all EthLib.Consensus.Proofs.AccountableSafetyPq.WindowExitsTied
import all EthLib.Consensus.Proofs.AccountableSafetyPq.WindowExits
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.PqDepartures
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Seats
import all EthLib.Consensus.Proofs.Transition.DepartureQueue.Trace
import all EthLib.Consensus.Proofs.AccountableSafetyPq.PqPartialQueue

/-!
# What the total active stake of a window can lose

`WindowLost` bounds the steady stake at `x` by the total at `y`, the rewards and the slashings.

This module proves its parts.

- `keptBeforeFlags_late`: from half the slashings vector on, the kept stake is 0.
- `steady_floor`: a key active at `y` keeps its floor at `x`, less its charges and one band.
- `steady_stayers_le`: the keys of a set that stay active fit the total at `y`.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **From half the slashings vector on, the kept stake is 0.**

A correlation penalty can land in such a window, and the floor does not price it. -/
theorem keptBeforeFlags_late {o : StakeSeen} {W A : Nat}
    (late : preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 ≤ W) :
    keptBeforeFlags config preset o W A = 0 := by
  unfold keptBeforeFlags
  simp only [late, ↓reduceIte]

/-- **From PQ, a key active at `y` keeps its floor at `x`, less its charges and one band.**

The floor is the smallest of its effective balance, its balance and its cap at `x`.

No hysteresis is assumed at `x`.

If the run stays in the epoch of `x`, the effective balance does not move.

Otherwise the last epoch starts at a state `n` within the bands.

Up to `n` the smaller of balance and cap falls only by the charges (`run_floor`).

At `n` the effective balance is at least that, less the upward band, or it is at its cap.

It stays until `y`. -/
theorem steady_floor {g x y : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (tail : Run config checks x y)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The registry of `y` is within the limit of the preset.
    (within : y.state.RegistryWithinLimit)
    {high : Nat}
    -- The epoch of `y` is at most `high + 1`.
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    -- The balance events of `tail` are `events`.
    (replayed : tail.balanceEvents high = .ok events)
    {i : Nat}
    -- The position `i` is in the registry of `x`.
    (inside : i < x.state.validators.data.size)
    -- The validator at `i` has not exited at `y`.
    (stays : ∀ w, y.state.validators.data[i]? = some w → getCurrentEpoch y.state < w.exitEpoch) :
    -- The floor at `x` is at most the effective balance at `y`, the charges and one band.
    min (effectiveAt x i) (min (actualBalanceAt x i) (capAt x i)) ≤
      effectiveAt y i + charged i events + preset.upwardBand := by
  have epochs := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  by_cases same : (getCurrentEpoch y.state).toNat = (getCurrentEpoch x.state).toNat
  · -- Inside one epoch the effective balance is kept.
    have kept : effectiveAt y i = effectiveAt x i :=
      tail.effectiveKept_of_same_epoch (UInt64.toNat_inj.mp same) i inside
    rw [kept]
    omega
  · -- The last epoch starts at `n`, which a PQ slot enters.
    obtain ⟨z, n, pre, ok, rest, split, zEpoch, nEpoch⟩ :=
      tail.cross_split ((getCurrentEpoch y.state).toNat - 1) (by omega) (by omega)
    subst split
    have forkZ : .pq ≤ z.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have crossing : getCurrentEpoch z.state < getCurrentEpoch n.state :=
      UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hysteresis := hysteresis_of_pq_boundary ok forkZ bands crossing
    -- The events up to `n` are a prefix of the events of the tail.
    obtain ⟨before, beforeOk, initial⟩ :=
      Run.balanceEvents_prefix (pre.snoc (.slot ok)) rest high events replayed
    have charges : charged i before ≤ charged i events := by
      obtain ⟨more, rfl⟩ := initial
      rw [charged_append]
      exact Nat.le_add_right _ _
    have floor := run_floor genesis history (pre.snoc (.slot ok)) rest pq caps within inside stays
      (Nat.le_refl (capAt x i)) (by omega) beforeOk
    -- At `n` the balance is within the upward band of the effective balance, below the cap.
    have reachN : Run config checks g n := (history.append pre).snoc (.slot ok)
    have matched := (reachN.invariant genesis.invariant).balancesMatch
    have keptY : effectiveAt y i = effectiveAt n i :=
      rest.effectiveKept_of_same_epoch (UInt64.toNat_inj.mp (by omega)) i
        (Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps
          (pre.snoc (Step.slot ok : Step config checks z n)).chainSteps))
    rw [keptY]
    by_cases below : effectiveAt n i < capAt n i
    · have up := actualBalanceAt_le_of_hysteresis hysteresis matched below
      omega
    · omega

/-- A set of positions active at `y` holds at most the raw active stake at `y`. -/
theorem sum_le_activeStakeSum {y : ForkedBeaconState preset} (S : Finset Nat)
    (active : ∀ i ∈ S, activeAt y i) :
    ∑ i ∈ S, effectiveAt y i ≤ activeStakeSum y := by
  unfold activeStakeSum
  rw [← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset (fun i member => ?_)
  have activeY := active i member
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, activeY⟩
  unfold activeAt at activeY
  cases found : y.state.validators.data[i]? with
  | none => simp [found] at activeY
  | some w => exact (Array.getElem?_eq_some_iff.mp found).1

/-- **The keys of a set at `x` that stay active fit the total at `y`.**

Each keeps its floor at `x`, less its charges and one upward band. -/
theorem steady_stayers_le {g x y : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (tail : Run config checks x y)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The registry of `y` is within the limit of the preset.
    (within : y.state.RegistryWithinLimit)
    {high : Nat}
    -- The epoch of `y` is at most `high + 1`.
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    -- The balance events of `tail` are `events`.
    (replayed : tail.balanceEvents high = .ok events)
    (S : Finset Nat)
    -- Each position of `S` is in the registry of `x`.
    (inside : ∀ i ∈ S, i < x.state.validators.data.size)
    {total : Gwei}
    -- The total active stake of `y` is `total`.
    (totalOk : getTotalActiveStake y.state = .ok total) :
    -- The floors at `x` of the positions still active at `y` fit the total, the charges and bands.
    ∑ i ∈ S.filter (fun i => activeAt y i),
        min (effectiveAt x i) (min (actualBalanceAt x i) (capAt x i)) ≤
      total.toNat + ∑ i ∈ S.filter (fun i => activeAt y i), charged i events +
        (S.filter (fun i => activeAt y i)).card * preset.upwardBand := by
  have each : ∀ i ∈ S.filter (fun i => activeAt y i),
      min (effectiveAt x i) (min (actualBalanceAt x i) (capAt x i)) ≤
        effectiveAt y i + charged i events + preset.upwardBand := by
    intro i member
    obtain ⟨inS, activeY⟩ := Finset.mem_filter.mp member
    refine steady_floor genesis history tail pq caps bands within cover replayed (inside i inS)
      fun w read => ?_
    simp only [activeAt, read, Option.any_some, isActiveValidator, Bool.and_eq_true,
      decide_eq_true_eq] at activeY
    exact activeY.2
  have summed := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at summed
  have atY := sum_le_activeStakeSum (S.filter (fun i => activeAt y i))
    (fun i member => (Finset.mem_filter.mp member).2)
  have read := getTotalActiveStake_eq_activeStake (s := y) totalOk
  unfold activeStake at read
  omega

/-- **The flag penalties fit `paidWithin`** when they follow the rewards' recurrence.

A penalty is at most what the same flag would pay, so the penalties `P` are earned like rewards.

Their recurrence reads the rewards `Q` and the whistleblower rewards `S` of the window.

`Q` is within `paidWithin`, and `S` is a share of the base and that bound.

That is the form of the rewards' own recurrence.

Then the penalties, over the root less what the payments use up, fit the reward base. -/
theorem le_paidWithin_of_penalties {P Q S root : Nat} {o : StakeSeen} {W A : Nat}
    -- The whistleblower quotient is above 2.
    (quotient : 0 < preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 2)
    -- The root of the total exceeds what rewards on earlier rewards use up.
    (enough : rootSpend config preset o W < root)
    -- The penalties times the root fit what the window earned and what it paid.
    (penalties : P * root ≤ earned config preset o W A +
      (W + 2) * preset.BASE_REWARD_FACTOR.toNat * upliftWithin config preset o W * (Q + S))
    -- The rewards fit `paidWithin` at that root.
    (rewards : Q ≤ paidWithin config preset o W A root)
    -- Whistleblower rewards times `q - 2` fit the registry, the funded credits and the payments.
    (slashings : S * (preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 2) ≤
      o.registry + fundedWithin config preset o W A + paidWithin config preset o W A root) :
    -- The penalties fit `paidWithin` at that root.
    P ≤ paidWithin config preset o W A root := by
  have open_ : ¬ root ≤ rootSpend config preset o W := Nat.not_le.mpr enough
  have paidEq : paidWithin config preset o W A root =
      rewardBase config preset o W A / (root - rootSpend config preset o W) := by
    unfold paidWithin
    simp only [open_, ↓reduceIte]
  rw [paidEq] at rewards slashings ⊢
  rw [Nat.le_div_iff_mul_le (by omega)]
  clear paidEq
  unfold rootSpend at enough rewards slashings ⊢
  unfold rewardBase at rewards slashings ⊢
  dsimp only at enough rewards slashings ⊢
  generalize (W + 2) * preset.BASE_REWARD_FACTOR.toNat * upliftWithin config preset o W = all
    at penalties enough rewards slashings ⊢
  generalize preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 2 = q
    at quotient slashings enough rewards ⊢
  generalize o.registry + fundedWithin config preset o W A = B at slashings rewards ⊢
  generalize earned config preset o W A = N at penalties rewards slashings ⊢
  generalize hp : (N + all * (B / q + 1)) / (root - (all + all / q + 1)) = p
    at rewards slashings
  -- The slashings, rounded up, cost at most the base share and a share of the rewards bound.
  have share : S ≤ B / q + 1 + p / q := by
    refine Nat.le_trans ((Nat.le_div_iff_mul_le quotient).mpr slashings) ?_
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul quotient).mpr ?_)
    have hB := Nat.lt_div_mul_add (a := B) quotient
    have hP := Nat.lt_div_mul_add (a := p) quotient
    have : (B / q + 1 + p / q).succ * q = B / q * q + p / q * q + q + q := by
      rw [Nat.succ_eq_add_one]
      ring
    omega
  have inner : all * (p / q) ≤ p * (all / q + 1) := by
    have over : all ≤ (all / q + 1) * q := by
      have := Nat.lt_div_mul_add (a := all) quotient
      have : (all / q + 1) * q = all / q * q + q := by ring
      omega
    calc all * (p / q) ≤ (all / q + 1) * q * (p / q) := Nat.mul_le_mul_right _ over
      _ = (all / q + 1) * (p / q * q) := by ring
      _ ≤ (all / q + 1) * p := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = p * (all / q + 1) := Nat.mul_comm _ _
  have cost : all * (Q + S) ≤ all * (B / q + 1) + p * (all + all / q + 1) := by
    have one := Nat.mul_le_mul_left all rewards
    have two := Nat.mul_le_mul_left all share
    have : all * (B / q + 1 + p / q) = all * (B / q + 1) + all * (p / q) := by ring
    have : all * (Q + S) = all * Q + all * S := by ring
    have : p * (all + all / q + 1) = all * p + p * (all / q + 1) := by ring
    omega
  -- `p` times the open root is within the base, and `P` times the root within it and `p` spent.
  generalize hd : root - (all + all / q + 1) = d at hp ⊢
  have spentEq : root = d + (all + all / q + 1) := by omega
  have under : p * d ≤ N + all * (B / q + 1) := by
    rw [← hp]
    exact Nat.div_mul_le_self _ _
  have total : P * root ≤ N + all * (B / q + 1) + p * (all + all / q + 1) := by omega
  rw [spentEq, Nat.mul_add] at total
  by_cases small : P ≤ p
  · exact (Nat.mul_le_mul_right d small).trans under
  · have more := Nat.mul_le_mul_right (all + all / q + 1) (Nat.le_of_not_le small)
    omega

open Apriori.Internal in
/-- **`Run.penaltyDebits_inactivity` with the floor on the total only before the end.**

Each step reads the total at its input, so the end of the run never prices a debit.

So `FlooredBefore`, which leaves out the end, is enough. -/
theorem Run.penaltyDebits_inactivity_before {x y : ForkedBeaconState preset}
    (run : Run config checks x y)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    -- The longest seed lookahead exceeds the shortest one.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    -- The balance events of `run` are `events`.
    (replayed : run.balanceEvents high = .ok events)
    (S : Finset Nat)
    -- Each position of `S` is in the registry of `x`.
    (inside : ∀ j ∈ S, j < x.state.validators.data.size)
    -- The attesting sets of `x` are well formed.
    (wellFormed : AttestingSetsWellFormed x.state)
    {E O T U : Nat}
    -- The floor `T` is positive.
    (positive : 0 < T)
    -- Every registry position fits 64 bits at each state of the run.
    (indexable : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest → m.state.RegistryIndexable)
    -- The eligible weight of `S` is at most `E` at each state of the run.
    (weight : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest →
      ∑ j ∈ S, eligibleWeight m.state j ≤ E)
    -- The orbit weight of `S` in the previous set is at most `O` at each state of the run.
    (orbitLe : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        orbitWeight m.state set S ≤ O)
    -- The total active stake is at least `T` at each state of `run` before its end.
    (floor : FlooredBefore run T)
    -- The previous set has at most `U` orbit candidates per seat at each state of the run.
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    -- The penalties of `S` fit one flag penalty price per epoch and the inactivity penalties.
    ∑ j ∈ S, (events.map (penaltyDebit j)).sum ≤
      (epochAt y - epochAt x) *
          (flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T) +
        run.inactivityPenalties S := by
  induction run generalizing events with
  | nil =>
    cases replayed
    simp
  | @snoc m z pre step ih =>
    have forkM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have mz := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨earlier, earlierOk, last⟩ := replayed
    -- The step reads the total at `m`, the end of a strict prefix.
    have floorM : ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat :=
      floor pre step .nil rfl
    have prior := ih earlierOk (fun pre' rest' same => indexable pre' (rest'.snoc step)
      (by rw [same]; rfl)) (fun pre' rest' same => weight pre' (rest'.snoc step)
      (by rw [same]; rfl)) (fun pre' rest' same => orbitLe pre' (rest'.snoc step)
      (by rw [same]; rfl)) (fun pre' s rest' same => floor pre' s (rest'.snoc step)
      (by subst same; rfl)) (fun pre' rest' same => uplift pre' (rest'.snoc step)
      (by rw [same]; rfl))
    have sumSnoc : (pre.snoc step).inactivityPenalties S =
        pre.inactivityPenalties S + ∑ j ∈ S, Step.inactivityPenalty j step := rfl
    rw [sumSnoc]
    have grow : (epochAt m - epochAt x) *
          (flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T) ≤
        (epochAt z - epochAt x) *
          (flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T) :=
      Nat.mul_le_mul_right _ (by simp only [epochAt]; omega)
    split at last
    swap
    · simp only [pure, Except.pure, Except.ok.injEq] at last
      subst last
      omega
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at last
    obtain ⟨added, addedOk, rfl⟩ := last
    simp only [List.map_append, List.sum_append, Finset.sum_add_distrib]
    cases step with
    | block engine signed due ok =>
      have free := Step.block_balanceEvents_no_penalties addedOk
      have zero : ∀ j, (added.map (penaltyDebit j)).sum = 0 := fun j =>
        List.sum_eq_zero fun _ member => by
          obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
          simp [penaltyDebit, (free e inside).1, (free e inside).2]
      simp only [zero, Finset.sum_const_zero, Nat.add_zero]
      omega
    | slot ok =>
      rcases slot_events_pq ok forkM addedOk with
        rfl | ⟨cached, post, cachedOk, replayOk, rfl, next⟩
      · simp only [List.map_nil, List.sum_nil, Finset.sum_const_zero, Nat.add_zero]
        omega
      have split : pre.snoc (Step.slot ok) = pre.append (Run.nil.snoc (Step.slot ok)) := rfl
      have sizes := registryGrows_of_chainSteps pre.chainSteps
      have wellM := pre.attestingSetsWellFormed lookahead wellFormed
      have priced := epochReplay_penaltyDebits_entries (checks := checks) forkM lookahead
        cachedOk replayOk wellM (indexable pre _ split) S
        (fun j member => Nat.lt_of_lt_of_le (inside j member) sizes)
        (weight pre _ split) (orbitLe pre _ split forkM) floorM positive
        (uplift pre _ split forkM)
      obtain ⟨weights, -⟩ := pq_penalty_constants (preset := preset) (config := config) forkM
      simp only [weights] at priced
      have key : ∑ j ∈ S, (post.2.map (penaltyDebit j)).sum ≤
          flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T +
            ∑ j ∈ S, inactivityEntryAt config cached j := priced
      have entries : ∑ j ∈ S, Step.inactivityPenalty j (Step.slot ok) =
          ∑ j ∈ S, inactivityEntryAt config cached j := by
        simp [Step.inactivityPenalty, ← next, cachedOk]
      have more : (epochAt m - epochAt x) *
            (flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T) +
            (flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T) =
          (epochAt z - epochAt x) *
            (flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T) := by
        rw [← Nat.succ_mul]
        congr 1
        rw [← next]
        simp only [epochAt] at xm ⊢
        omega
      omega

open Uint64 Cryptography.Bls Models.Network in
/-- **`Run.bookingsPartials_le_jointFrom` at any two churn caps.**

The exit queue fits `exitCap` from its opening with no overshoot.

The consolidation queue fits `consolidationCap` with one overshoot of a maximal balance.

The carry above the two caps counts once. -/
theorem Run.bookingsPartials_le_jointAt {g : ForkedBeaconState preset} {fork : Fork}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- If the fork is Izar or later, the Electra cap is at most the Izar cap.
    (raised : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    {x u : BeaconState preset fork} (shared : Run config checks g ⟨fork, x⟩)
    (tail : Run config checks ⟨fork, x⟩ ⟨fork, u⟩) (exitCap consolidationCap : ℕ)
    -- Every exit churn limit that a step of the tail reads is at most `exitCap`.
    (exitRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config a.state = .ok rate → rate.toNat ≤ exitCap)
    -- Every consolidation churn limit that a step of the tail reads is at most `consolidationCap`.
    (consolidationRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → .pectra ≤ a.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config a.state = .ok rate → rate.toNat ≤ consolidationCap)
    (post : Finset ValidatorIndex)
    -- Each key of `post` has a charge in the tail, for an exit after the lookahead, by the end.
    (charged : ∀ v ∈ post, ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
      (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
      charge.epoch ≤ (getCurrentEpoch u).toNat)
    {high : ℕ} {events : List (BalanceEvent preset)}
    -- The balance events of `tail` are `events`.
    (replayed : tail.balanceEvents high = .ok events)
    (P : Finset ℕ)
    -- Each position of `P` fits 64 bits.
    (small : ∀ i ∈ P, i < 2 ^ 64) :
    -- `booked` gives each key of `post` the price that its exit booked in the tail.
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks tail post booked ∧
      -- `c` is the first epoch at which such an exit can land, less one.
      let c := (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
      -- `H` is the last epoch of the tail.
      let H := (getCurrentEpoch u).toNat
      -- The booked exits and the partial withdrawals of `P` share the opened exit capacity.
      Models.stake booked post + ∑ i ∈ P, StakeFall.partials i events ≤
        (((x.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList.filter
            fun entry => entry.withdrawableEpoch.toNat ≤ H).map (·.amount.toNat)).sum +
          preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
          (H + 1 - c) * exitCap + (H - c) * consolidationCap +
          queueCarryExcess exitCap consolidationCap x := by
  classical
  set c := (getCurrentEpoch x).toNat + preset.MAX_SEED_LOOKAHEAD.toNat with hc
  set H := (getCurrentEpoch u).toNat with hH
  set M := preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat
  set e := exitCap
  set k := consolidationCap
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  have izarLe : config.IZAR_FORK_EPOCH.toNat ≤ (getCurrentEpoch x).toNat :=
    UInt64.le_iff_toNat_le.mp
      (shared.izarForkEpoch_le genesis (Nat.le_trans (by decide) pq))
  -- From PQ one list of exit calls covers the departures and ties the queue of partials.
  obtain ⟨exitsBefore, consolidations, removed, matched, exitTrace, consolidationTrace,
      exitCallRates, firsts, consolidationCallRates, queue, due, paid⟩ :=
    run_departures_paid_pq pq k e tail electra
      (fun step member => by
        obtain ⟨pre, -, -⟩ := tail.contains_split step member
        exact (Run.invariant genesis.invariant (shared.append pre)).registryIndexable)
      exitRates (fun step member => by
        obtain ⟨pre, -, -⟩ := tail.contains_split step member
        exact consolidationRates step member
          (Nat.le_trans electra (fork_le_of_chainSteps pre.chainSteps)))
  -- A list's sum over a test splits by a second test.
  have split2 : ∀ (l : List (IndexedDepartureCall preset config))
      (a b : IndexedDepartureCall preset config → Bool),
      ((l.filter a).map fun p => p.call.amount.toNat).sum =
        ((l.filter fun p => a p && b p).map fun p => p.call.amount.toNat).sum +
          ((l.filter fun p => a p && !b p).map fun p => p.call.amount.toNat).sum := by
    intro l a b
    induction l with
    | nil => simp
    | cons p rest ih =>
      cases ha : a p <;> cases hb : b p <;> simp [ha, hb, ih] <;> omega
  -- The partials paid are the due entries at `x` and the index-less calls landing by `H`.
  have toRemoved := (Finset.sum_le_sum fun i _ => paid high events replayed i).trans
    (indexed_partial_amounts_le removed P small)
  have telescope : (removed.map (·.amount.toNat)).sum ≤
      (((x.pendingPartialWithdrawals electra).data.toList.filter
          fun entry => entry.withdrawableEpoch.toNat ≤ H).map (·.amount.toNat)).sum +
        ((exitsBefore.filter fun called => called.index.isNone &&
          decide (called.call.epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
            H)).map (·.call.amount.toNat)).sum := by
    have t := partial_queue_telescope_due removed _ _ _ H queue
      (fun entry member => UInt64.le_iff_toNat_le.mp (due entry member))
    rw [partials_entries_due_sum] at t
    exact (Nat.le_add_right _ _).trans t
  have entries := sum_filter_mono exitsBefore (·.call.amount.toNat)
    (p := fun called => called.index.isNone && decide (called.call.epoch.toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤ H))
    (q := fun p => decide (p.call.epoch.toNat ≤ H) && !p.index.isSome)
    (fun called _ held => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at held
      cases h : called.index <;> simp_all
      omega)
  -- Every exit call landing by `H` fits the exit churn from the queue's opening.
  have window : ((exitsBefore.filter fun p => decide (p.call.epoch.toNat ≤ H)).map
      fun p => p.call.amount.toNat).sum ≤
      (if c + 1 ≤ (x.earliestExitEpoch electra).toNat ∧
        (x.earliestExitEpoch electra).toNat ≤ H then (x.exitBalanceToConsume electra).toNat
          else 0) + (H + 1 - max (c + 1) (x.earliestExitEpoch electra).toNat) * e := by
    have w := exitTrace.window_le_opened (c + 1) H e
      (fun call member => by
        obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
        exact exitCallRates called present)
      (fun call member => by
        obtain ⟨called, present, rfl⟩ := List.mem_map.mp member
        have first := firsts called present
        dsimp only at first
        omega)
    rw [List.filter_map, List.map_map] at w
    exact w
  have total := split2 exitsBefore (fun p => decide (p.call.epoch.toNat ≤ H)) (·.index.isSome)
  -- The stored exit balance counts only when the queue opens after `c`, as a churn and its carry.
  set XE := exitCarryExcess e x
  set XC := consolidationCarryExcess k x
  have carryEq : queueCarryExcess e k x = XE + XC := rfl
  have exitStored : (if c + 1 ≤ (x.earliestExitEpoch electra).toNat ∧
      (x.earliestExitEpoch electra).toNat ≤ H then (x.exitBalanceToConsume electra).toNat
        else 0) + (H + 1 - max (c + 1) (x.earliestExitEpoch electra).toNat) * e ≤
      (H + 1 - c) * e + XE := by
    split
    · rename_i opened
      have opens : (getCurrentEpoch x).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
          (x.earliestExitEpoch electra).toNat := by omega
      have stored : (x.exitBalanceToConsume electra).toNat ≤ e + XE := by
        simp only [XE, exitCarryExcess, electra, ↓reduceDIte, opens, ↓reduceIte]
        omega
      have count := Nat.mul_le_mul_right e
        (show H + 1 - max (c + 1) (x.earliestExitEpoch electra).toNat ≤ H - c by omega)
      have open1 : (H + 1 - c) * e = (H - c) * e + e := by
        rw [show H + 1 - c = (H - c) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    · have count := Nat.mul_le_mul_right e
        (show H + 1 - max (c + 1) (x.earliestExitEpoch electra).toNat ≤ H + 1 - c by omega)
      omega
  have consolidationOpen : c < (x.earliestConsolidationEpoch electra).toNat →
      (x.consolidationBalanceToConsume electra).toNat ≤ k + XC := fun late => by
    have opens : (getCurrentEpoch x).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
        (x.earliestConsolidationEpoch electra).toNat := by omega
    simp only [XC, consolidationCarryExcess, electra, ↓reduceDIte, opens, ↓reduceIte]
    omega
  have consolidationCount := Nat.mul_le_mul_right k
    (show H + 1 - max (x.earliestConsolidationEpoch electra).toNat (c + 1) ≤ H - c by omega)
  by_cases emptyPost : post = ∅
  · refine ⟨fun _ => 0, by simp [emptyPost, PinPostBooked], ?_⟩
    show Models.stake (fun _ => 0) post + ∑ i ∈ P, StakeFall.partials i events ≤
      _ + M + (H + 1 - c) * e + (H - c) * k + queueCarryExcess e k x
    simp only [emptyPost, Models.stake, Finset.sum_empty, Nat.zero_add]
    omega
  -- Each key has a call of its own, which its charge matches.
  have pick : ∀ v ∈ post, ∃ y ∈ exitsBefore ++ consolidations,
      y.index = some v.toNat ∧ c < y.call.epoch.toNat ∧ y.call.epoch.toNat ≤ H ∧
      y.call.amount.toNat ≤ M ∧
      ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
        charge.amount = y.call.amount.toNat := by
    intro v member
    obtain ⟨charge, inTail, index, landed, dueBy⟩ := charged v member
    have amount : charge.amount ≤ M := by
      have bound := charge_amount_le genesis caps (shared.append tail)
          (fun _ => raised (Nat.le_trans (by decide) pq)) charge
        (by rw [Run.departureCharges_append]; exact List.mem_append_right _ inTail)
      simpa [capMaxAt_of_pq pq] using bound
    rcases matched charge inTail with ⟨y, yIn, yIndex, yEpoch, yAmount⟩ | ⟨-, atFork⟩
    · exact ⟨y, yIn, by rw [yIndex, index], by omega, by omega, by omega,
        charge, inTail, index, yAmount.symm⟩
    · omega
  obtain ⟨v0, inPost0⟩ := Finset.nonempty_iff_ne_empty.mpr emptyPost
  obtain ⟨y0, -⟩ := pick v0 inPost0
  have : Nonempty (IndexedDepartureCall preset config) := ⟨y0⟩
  choose! call callIn callIndex callAfter callWithin callAmount callCharge using pick
  refine ⟨fun v => (call v).call.amount.toNat, fun v member => ?_, ?_⟩
  · obtain ⟨charge, inTail, index, amount⟩ := callCharge v member
    exact ⟨charge, inTail, index, amount⟩
  have injective : ∀ a ∈ post, ∀ b ∈ post, call a = call b → a = b := by
    intro a inA b inB same
    have indices :=
      (callIndex a inA).symm.trans ((congrArg (·.index) same).trans (callIndex b inB))
    exact UInt64.toNat_inj.mp (Option.some.inj indices)
  let inExit := fun v => call v ∈ exitsBefore
  set S1 := post.filter inExit
  set S2 := post.filter fun v => ¬ inExit v
  -- The post set's exit calls are indexed exit calls landing by `H`.
  have exitPart : ∑ v ∈ S1, (call v).call.amount.toNat ≤
      ((exitsBefore.filter fun p => decide (p.call.epoch.toNat ≤ H) && p.index.isSome).map
        fun p => p.call.amount.toNat).sum := by
    rw [← Finset.sum_image (f := fun p : IndexedDepartureCall preset config =>
      p.call.amount.toNat) (fun a inA b inB same => injective a (Finset.mem_filter.mp inA).1 b
        (Finset.mem_filter.mp inB).1 same)]
    refine sum_le_list_sum _ _ (fun p : IndexedDepartureCall preset config => p.call.amount.toNat)
      fun p member => ?_
    obtain ⟨v, inS1, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨inPost, inExits⟩ := Finset.mem_filter.mp inS1
    refine List.mem_filter.mpr ⟨inExits, ?_⟩
    simp [callIndex v inPost, callWithin v inPost]
  -- The consolidation queue: the post set's consolidation calls, with one overshoot.
  have consolidationBound := trace_window_selected_open_le (·.call) consolidations
    consolidationTrace (fun p => decide (p ∈ S2.image call)) c H k M XC consolidationCallRates
    (fun p _ chosen => by
      obtain ⟨v, inS2, rfl⟩ := Finset.mem_image.mp (of_decide_eq_true chosen)
      exact callAmount v (Finset.mem_filter.mp inS2).1)
    consolidationOpen
  have consolidationPart : ∑ v ∈ S2, (call v).call.amount.toNat ≤
      ((consolidations.filter fun p => decide (p ∈ S2.image call) &&
        decide (c < p.call.epoch.toNat) && decide (p.call.epoch.toNat ≤ H)).map
          fun p => p.call.amount.toNat).sum := by
    rw [← Finset.sum_image (f := fun p : IndexedDepartureCall preset config =>
      p.call.amount.toNat) (fun a inA b inB same => injective a (Finset.mem_filter.mp inA).1 b
        (Finset.mem_filter.mp inB).1 same)]
    refine sum_le_list_sum _ _ (fun p : IndexedDepartureCall preset config => p.call.amount.toNat)
      fun p member => ?_
    obtain ⟨v, inS2, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨inPost, notExit⟩ := Finset.mem_filter.mp inS2
    have inConsolidations : call v ∈ consolidations := by
      rcases List.mem_append.mp (callIn v inPost) with inExits | inC
      · exact absurd inExits notExit
      · exact inC
    refine List.mem_filter.mpr ⟨inConsolidations, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨member, callAfter v inPost⟩, callWithin v inPost⟩
  have two : Models.stake (fun v => (call v).call.amount.toNat) post =
      ∑ v ∈ S1, (call v).call.amount.toNat + ∑ v ∈ S2, (call v).call.amount.toNat :=
    (Finset.sum_filter_add_sum_filter_not post inExit _).symm
  show Models.stake (fun v => (call v).call.amount.toNat) post +
      ∑ i ∈ P, StakeFall.partials i events ≤
    _ + M + (H + 1 - c) * e + (H - c) * k + queueCarryExcess e k x
  omega

/-- **Under `BoundedBefore`, each step of a tail reads the churns at `A` or less.**

A step reads its churns at its input, the end of a strict prefix, where the ceiling holds. -/
theorem BoundedBefore.rates
    -- The churn constants of the configuration are in order.
    (order : ExitChurnOrder config)
    {x u : ForkedBeaconState preset} {tail : Run config checks x u} {A : Nat}
    -- `A` bounds the total active balance in every part of the tail before its end.
    (bounded : BoundedBefore tail (UInt64.ofNat A)) :
    -- Every exit churn limit that a step of the tail reads is at most the churn at `A`.
    (∀ {a b : ForkedBeaconState preset} (step : Step config checks a b), tail.Contains step →
      ∀ rate : Gwei, exitChurnLimitAtFork config a.state = .ok rate →
        rate.toNat ≤ exitChurnAt config preset (UInt64.ofNat A)) ∧
    -- The same holds for every consolidation churn limit from Electra.
    (∀ {a b : ForkedBeaconState preset} (step : Step config checks a b), tail.Contains step →
      .pectra ≤ a.fork → ∀ rate : Gwei, getConsolidationChurnLimit config a.state = .ok rate →
        rate.toNat ≤ consolidationChurnAt config preset (UInt64.ofNat A)) := by
  have totals {a b : ForkedBeaconState preset} (step : Step config checks a b)
      (member : tail.Contains step) :
      ∀ total, getTotalActiveBalance a.state = .ok total →
        total.toNat ≤ (UInt64.ofNat A).toNat := by
    obtain ⟨pre, post, same⟩ := tail.contains_split step member
    exact (bounded pre step post same.symm).1 pre .nil rfl
  exact ⟨fun step member _ computed => exitChurnLimit_le_exitCapAt order (totals step member)
      computed,
    fun step member _ _ computed =>
      consolidationChurnLimit_le_capAt order (totals step member) computed⟩

/-! ## The inactivity penalties of one key -/

/-- **An inactivity update raises a score by at most the bias**, whatever the recovery rate. -/
theorem processInactivityUpdates_score_le {f : Fork} {state after : BeaconState preset f}
    {altair : .altair ≤ f} (computed : processInactivityUpdates config state altair = .ok after)
    {j b : Nat}
    (scored : ∀ s, (state.inactivityScores altair).data[j]? = some s → s.toNat ≤ b) :
    ∀ s, (after.inactivityScores altair).data[j]? = some s →
      s.toNat ≤ b + config.INACTIVITY_SCORE_BIAS.toNat := by
  intro s found
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · rw [processInactivityUpdates_genesis altair genesis, Except.ok.injEq] at computed
    subst computed
    have := scored s found
    omega
  obtain ⟨eligible, -, others, each⟩ := processInactivityUpdates_scores genesis computed
  by_cases named : ∃ index ∈ eligible, index.toNat = j
  · obtain ⟨index, member, rfl⟩ := named
    obtain ⟨hitters, leak, old, new, -, -, foundOld, foundNew, value⟩ := each index member
    rw [found, Option.some.injEq] at foundNew
    subst foundNew
    have oldLe := scored old foundOld
    split at value <;> split at value <;> omega
  · have kept := others j fun index listed same => named ⟨index, listed, same⟩
    rw [found] at kept
    have := scored s kept.symm
    omega

/-- **From PQ, a slot's inactivity penalty at a position, times the quotient.**

It is at most the effective balance at the slot's input times the score bound there plus the bias.

The pass reads the registry of the slot's input and the scores after one update. -/
theorem Step.inactivityPenalty_mul_le {g m z : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (history : Run config checks g m)
    -- The state `m` is at PQ or later.
    (pq : .pq ≤ m.fork)
    -- The longest seed lookahead exceeds the shortest one.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The slot step from `m` succeeds and gives `z`.
    (ok : advanceSlotAcross config checks m = .ok z)
    {j b : Nat}
    -- The position `j` is in the registry of `m`.
    (inside : j < m.state.validators.data.size)
    -- The inactivity score of `j` at `m` is at most `b`.
    (scored : ∀ (altair : .altair ≤ m.fork) s,
      (m.state.inactivityScores altair).data[j]? = some s → s.toNat ≤ b) :
    -- The penalty times the quotient is at most the effective balance times the new score bound.
    Step.inactivityPenalty j (Step.slot ok) * inactivityQuotient preset config ≤
      effectiveAt m j * (b + config.INACTIVITY_SCORE_BIAS.toNat) := by
  have altair : .altair ≤ m.fork := Nat.le_trans (by decide) pq
  have holds := history.invariant genesis.invariant
  by_cases succ : epochAt z = epochAt m + 1
  swap
  · simp [Step.inactivityPenalty, succ]
  cases cachedOk : processSlot m.state with
  | error _ => simp [Step.inactivityPenalty, succ, cachedOk]
  | ok cached =>
  cases justOk : processJustificationAndFinalization cached with
  | error _ => simp [Step.inactivityPenalty, succ, cachedOk, inactivityEntryAt, altair, justOk]
  | ok just =>
  cases updateOk : processInactivityUpdates config just altair with
  | error _ =>
    simp [Step.inactivityPenalty, succ, cachedOk, inactivityEntryAt, altair, justOk, updateOk]
  | ok pass =>
  cases deltasOk : getInactivityPenaltyDeltas config pass with
  | error _ =>
    simp [Step.inactivityPenalty, succ, cachedOk, inactivityEntryAt, altair, justOk, updateOk,
      deltasOk]
  | ok deltas =>
  obtain ⟨rewards, penalties⟩ := deltas
  have entry : Step.inactivityPenalty j (Step.slot ok) = (penalties.getD j 0).toNat := by
    simp [Step.inactivityPenalty, succ, cachedOk, inactivityEntryAt, altair, justOk, updateOk,
      deltasOk]
  rw [entry]
  have justified : EpochStage.Edge config checks .justification cached just := justOk
  have updated : EpochStage.Edge config checks .inactivity just pass := by
    simpa only [EpochStage.Edge, altair, ↓reduceDIte] using updateOk
  obtain ⟨validators, -, -, -, indexKept⟩ := epochPass_kept lookahead cachedOk justified updated
  have insidePass : j < pass.validators.data.size := by rw [validators]; exact inside
  obtain ⟨matching, -, perPosition⟩ :=
    getInactivityPenaltyDeltas_getD_of_altair altair (indexKept holds.registryIndexable) deltasOk
  obtain ⟨eligible, -, -, free, charged⟩ := perPosition j insidePass
  by_cases pays : eligible = true ∧ j.toUInt64 ∉ matching
  · obtain ⟨score, found, value⟩ := charged pays.1 pays.2
    rw [value, (pq_penalty_constants (preset := preset) (config := config) pq).2]
    -- The pass reads the effective balance of the slot's input.
    have effective : (pass.validators.data[j]'insidePass).effectiveBalance.toNat =
        effectiveAt m j := by
      have read : m.state.validators.data[j]? = some (pass.validators.data[j]'insidePass) := by
        rw [← validators]
        exact Array.getElem?_eq_getElem insidePass
      simp [effectiveAt, read]
    -- The score after the update is at most the bound plus the bias.
    obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
    have scoreLe := processInactivityUpdates_score_le updateOk (b := b) (fun s within => by
      rw [processJustificationAndFinalization_inactivityScores justOk, cachedEq] at within
      exact scored altair s within) score found
    rw [effective]
    exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ scoreLe)
  · have zero := free (by
      by_cases e : eligible = true
      · exact .inr (Classical.not_not.mp fun no => pays ⟨e, no⟩)
      · exact .inl (by simpa using e))
    rw [zero]
    simp

/-- The inactivity penalties a run charges one position. -/
noncomputable def _root_.EthLib.Consensus.Run.keyInactivity {x y : ForkedBeaconState preset}
    (j : Nat) (run : Run config checks x y) : Nat :=
  Run.stepSum (fun _ _ step => Step.inactivityPenalty j step) run

/-- The scores over `k` epochs from a bound `b`, each epoch adding the bias: the leak term. -/
def leakSum (config : Config) (b k : Nat) : Nat :=
  k * b + config.INACTIVITY_SCORE_BIAS.toNat * (k * (k + 1) / 2)

theorem leakSum_mono {b k k' : Nat} (le : k ≤ k') : leakSum config b k ≤ leakSum config b k' := by
  unfold leakSum
  exact Nat.add_le_add (Nat.mul_le_mul_right _ le)
    (Nat.mul_le_mul_left _ (Nat.div_le_div_right (Nat.mul_le_mul le (Nat.add_le_add_right le 1))))

theorem leakSum_succ (b k : Nat) :
    leakSum config b (k + 1) =
      leakSum config b k + (b + config.INACTIVITY_SCORE_BIAS.toNat * (k + 1)) := by
  unfold leakSum
  have halves : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
    rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ (by decide)]
  rw [halves]
  ring

/-- Every score at `x` is at most the largest score that `x` shows. -/
theorem scoresAtMost_maxScore {x : ForkedBeaconState preset} (px : .pq ≤ x.fork) :
    ScoresAtMost (stakeSeen config x px).maxScore x := by
  intro altair score member
  unfold stakeSeen
  dsimp only
  exact Base.le_foldr_max (List.mem_map.mpr ⟨score, by simpa using member, rfl⟩)

/-- **From PQ, one position's inactivity penalties, times the quotient, fit the leak term.**

Each epoch charges at most the effective balance at its input times the score after its update.

The effective balance is at most `M` at the input of each step.

The scores start at most at `b` and grow by at most the bias per epoch. -/
theorem Run.keyInactivity_mul_le {g x y : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (history : Run config checks g x) (tail : Run config checks x y)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    -- The longest seed lookahead exceeds the shortest one.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {j : Nat}
    -- The position `j` is in the registry of `x`.
    (inside : j < x.state.validators.data.size)
    {b : Nat}
    -- Every inactivity score of `x` is at most `b`.
    (scored : ScoresAtMost b x)
    {M : Nat}
    -- The effective balance at `j` is at most `M` at each step input of the tail.
    (peak : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (rest : Run config checks n y),
      (pre.snoc step).append rest = tail → effectiveAt m j ≤ M) :
    -- The penalties at `j` times the quotient are at most `M` times the leak over the run.
    tail.keyInactivity j * inactivityQuotient preset config ≤
      M * leakSum config b (epochAt y - epochAt x) := by
  induction tail with
  | nil => simp [Run.keyInactivity, Run.stepSum]
  | @snoc m z pre step ih =>
    have prior := ih (fun pre' s rest' same => peak pre' s (rest'.snoc step) (by subst same; rfl))
    have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have mz := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    have sumSnoc : (pre.snoc step).keyInactivity j =
        pre.keyInactivity j + Step.inactivityPenalty j step := rfl
    rw [sumSnoc, Nat.add_mul]
    have grow : M * leakSum config b (epochAt m - epochAt x) ≤
        M * leakSum config b (epochAt z - epochAt x) :=
      Nat.mul_le_mul_left _ (leakSum_mono (by simp only [epochAt]; omega))
    -- A step charges nothing unless it is a slot that crosses an epoch.
    have quiet : Step.inactivityPenalty j step = 0 ∨
        ∃ ok : advanceSlotAcross config checks m = .ok z, step = Step.slot ok ∧
          epochAt z = epochAt m + 1 := by
      cases step with
      | block => exact .inl rfl
      | slot ok =>
        by_cases succ : epochAt z = epochAt m + 1
        · exact .inr ⟨ok, rfl, succ⟩
        · exact .inl (by simp [Step.inactivityPenalty, succ])
    rcases quiet with zero | ⟨ok, rfl, succ⟩
    · rw [zero, Nat.zero_mul, Nat.add_zero]
      exact prior.trans grow
    · have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
      have insideM : j < m.state.validators.data.size :=
        Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps)
      have held := (Run.scoresAtMost pq pre scored).2.2
      have entry := Step.inactivityPenalty_mul_le genesis (history.append pre) pqM lookahead ok
        insideM (b := b + config.INACTIVITY_SCORE_BIAS.toNat * (epochAt m - epochAt x))
        (fun altair s found => held altair s (Array.mem_of_getElem? found))
      have top := peak pre (Step.slot ok) .nil rfl
      have steps : epochAt z - epochAt x = (epochAt m - epochAt x) + 1 := by
        simp only [epochAt] at succ xm ⊢
        omega
      rw [steps, leakSum_succ, Nat.mul_add]
      have scaled := Nat.mul_le_mul_right
        (b + config.INACTIVITY_SCORE_BIAS.toNat * (epochAt m - epochAt x) +
          config.INACTIVITY_SCORE_BIAS.toNat) top
      have same : b + config.INACTIVITY_SCORE_BIAS.toNat * (epochAt m - epochAt x) +
          config.INACTIVITY_SCORE_BIAS.toNat =
          b + config.INACTIVITY_SCORE_BIAS.toNat * (epochAt m - epochAt x + 1) := by ring
      rw [same] at scaled entry
      omega

/-! ## One key: its floor, its peak and its leak -/

/-- **From PQ, a key's effective balance on a run peaks at its opening one or below its end.**

Take a state `m` on a run from `x` to `z`, where the key still exits after `z`.

Above its opening value, the effective balance at `m` is funded by the floor at `m`.

That floor reaches `z`, less the charges and one upward band. -/
theorem effectiveAt_le_peak {g x z m : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (pre : Run config checks x m) (after : Run config checks m z)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The registry of `z` is within the limit of the preset.
    (within : z.state.RegistryWithinLimit)
    {high : Nat}
    -- The epoch of `z` is at most `high + 1`.
    (cover : (getCurrentEpoch z.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    -- The balance events of the whole run are `events`.
    (replayed : (pre.append after).balanceEvents high = .ok events)
    {i : Nat}
    -- The position `i` is in the registry of `x`.
    (inside : i < x.state.validators.data.size)
    -- The validator at `i` has not exited at `z`.
    (stays : ∀ w, z.state.validators.data[i]? = some w → getCurrentEpoch z.state < w.exitEpoch) :
    -- At `m` it counts at most its value at `x`, or its value at `z`, the charges and one band.
    effectiveAt m i ≤
      max (effectiveAt x i) (effectiveAt z i + charged i events + preset.upwardBand) := by
  obtain ⟨first, firstOk⟩ := pre.balanceEvents_ok_any_fork high
  obtain ⟨second, secondOk⟩ := after.balanceEvents_ok_any_fork high
  have joined := Apriori.Internal.balanceEvents_append pre after high firstOk secondOk
  obtain rfl := Except.ok.inj (replayed.symm.trans joined)
  rw [charged_append]
  have epochs := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps after.chainSteps)
  have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
  have insideM : i < m.state.validators.data.size :=
    Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps)
  have funded := run_effective_le_level genesis history pre after pq caps within inside stays
    (by omega) firstOk
  rw [← charged_eq] at funded
  have floor := steady_floor genesis (history.append pre) after pqM caps bands within cover
    secondOk insideM stays
  omega

/-- **One key's floor, net of its leak.**

`m` is the key's floor at `x` and `E0` its effective balance there.

`Y` bounds its effective balance at a later state, plus the charges and one band, from below.

`M` is its peak effective balance, and `I` its inactivity penalties, at most `M` times `L / D`.

Then the floor less the leak on `E0` is within `Y` less the inactivity penalties. -/
theorem key_leak_le {m E0 M Y I L D : Nat} (minLe : m ≤ E0) (floorLe : m ≤ Y)
    (peakLe : M ≤ max E0 Y) (inactivity : I * D ≤ M * L) (leak : L ≤ D) :
    m * D + I * D ≤ Y * D + E0 * L := by
  by_cases low : M ≤ E0
  · have one : I * D ≤ E0 * L := inactivity.trans (Nat.mul_le_mul_right _ low)
    have two : m * D ≤ Y * D := Nat.mul_le_mul_right _ floorLe
    omega
  · have high : M ≤ Y := by omega
    have split : D = (D - L) + L := by omega
    have one : I * D ≤ Y * L := inactivity.trans (Nat.mul_le_mul_right _ high)
    have two : m * (D - L) ≤ Y * (D - L) := Nat.mul_le_mul_right _ floorLe
    have three : m * L ≤ E0 * L := Nat.mul_le_mul_right _ minLe
    have expandM : m * D = m * (D - L) + m * L := by
      conv_lhs => rw [split]
      ring
    have expandY : Y * D = Y * (D - L) + Y * L := by
      conv_lhs => rw [split]
      ring
    omega

/-! ## Penalty debits of keys that leave the count at different steps -/

open Apriori.Internal in
/-- The penalty debits a step records at position `j`, or 0 if its replay fails. -/
noncomputable def _root_.EthLib.Consensus.Step.penaltyDebitAt {m n : ForkedBeaconState preset}
    (j : Nat) (step : Step config checks m n) : Nat :=
  match step.balanceEvents with
  | .ok added => (added.map (penaltyDebit j)).sum
  | .error _ => 0

/-- The penalty debits at `j` of the steps whose output still counts `j`, within the horizon. -/
noncomputable def _root_.EthLib.Consensus.Run.liveDebits {x : ForkedBeaconState preset}
    (high : Nat)
    (live : ForkedBeaconState preset → Nat → Bool) (j : Nat) :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => 0
  | y, .snoc (middle := m) pre step =>
    Run.liveDebits high live j pre +
      if live y j ∧ (getCurrentEpoch m.state).toNat ≤ high + 1 then step.penaltyDebitAt j else 0

/-- The inactivity penalties at `j` of the steps whose output still counts `j`. -/
noncomputable def _root_.EthLib.Consensus.Run.liveEntries {x : ForkedBeaconState preset}
    (live : ForkedBeaconState preset → Nat → Bool) (j : Nat) :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => 0
  | y, .snoc pre step =>
    Run.liveEntries live j pre + if live y j then Step.inactivityPenalty j step else 0

open Apriori.Internal in
/-- **`Run.penaltyDebits_inactivity_before` for a count that each step's output decides.**

A key counts at a step while its output still counts it, so keys can leave at different steps.

Each epoch's flag price reads the weights of the whole set `S`, which bound those of the part.

The two passes from the epoch of `x` read orbits that `x` holds, priced at `Oh`, the rest at `O`. -/
theorem Run.liveDebits_le {x y : ForkedBeaconState preset} (run : Run config checks x y)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    -- The longest seed lookahead exceeds the shortest one.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {high : Nat} (live : ForkedBeaconState preset → Nat → Bool) (S : Finset Nat)
    -- Each position of `S` is in the registry of `x`.
    (inside : ∀ j ∈ S, j < x.state.validators.data.size)
    -- The attesting sets of `x` are well formed.
    (wellFormed : AttestingSetsWellFormed x.state)
    {E O Oh T U : Nat}
    -- The floor `T` is positive.
    (positive : 0 < T)
    -- Every registry position fits 64 bits at each state of the run.
    (indexable : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest → m.state.RegistryIndexable)
    -- The eligible weight of `S` is at most `E` at each state of the run.
    (weight : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest →
      ∑ j ∈ S, eligibleWeight m.state j ≤ E)
    -- Up to one epoch after `x`, the orbit weight of `S` in the previous set is at most `Oh`.
    (orbitHeld : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest → epochAt m ≤ epochAt x + 1 →
      ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        orbitWeight m.state set S ≤ Oh)
    -- More than one epoch after `x`, the orbit weight of `S` in the previous set is at most `O`.
    (orbitLe : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest → epochAt x + 1 < epochAt m →
      ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        orbitWeight m.state set S ≤ O)
    -- The total active stake is at least `T` at each state of `run` before its end.
    (floor : FlooredBefore run T)
    -- The previous set has at most `U` orbit candidates per seat at each state of the run.
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    -- The live penalties of `S` fit the flag prices, by the epoch of the orbit, and the leak.
    ∑ j ∈ S, run.liveDebits high live j ≤
      (epochAt y - epochAt x) *
          (flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T) +
        min (epochAt y - epochAt x) 2 * ((U - 1) * flagPenaltyPrice preset Oh T) +
        ∑ j ∈ S, run.liveEntries live j := by
  induction run with
  | nil => simp [Run.liveDebits, Run.liveEntries]
  | @snoc m z pre step ih =>
    have forkM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have mz := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    have floorM : ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat :=
      floor pre step .nil rfl
    have prior := ih (fun pre' rest' same => indexable pre' (rest'.snoc step)
      (by rw [same]; rfl)) (fun pre' rest' same => weight pre' (rest'.snoc step)
      (by rw [same]; rfl)) (fun pre' rest' same => orbitHeld pre' (rest'.snoc step)
      (by rw [same]; rfl)) (fun pre' rest' same => orbitLe pre' (rest'.snoc step)
      (by rw [same]; rfl)) (fun pre' s rest' same => floor pre' s (rest'.snoc step)
      (by subst same; rfl)) (fun pre' rest' same => uplift pre' (rest'.snoc step)
      (by rw [same]; rfl))
    -- The part of `S` that the step's output still counts.
    set S' := S.filter fun j => live z j = true with hS'
    have debitsSnoc : ∑ j ∈ S, (pre.snoc step).liveDebits high live j =
        ∑ j ∈ S, pre.liveDebits high live j +
          if (getCurrentEpoch m.state).toNat ≤ high + 1 then ∑ j ∈ S', step.penaltyDebitAt j
          else 0 := by
      simp only [Run.liveDebits, Finset.sum_add_distrib]
      congr 1
      split
      · rename_i within
        rw [hS', Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ => by simp [within]
      · rename_i outside
        exact Finset.sum_eq_zero fun j _ => by simp [outside]
    have entriesSnoc : ∑ j ∈ S, (pre.snoc step).liveEntries live j =
        ∑ j ∈ S, pre.liveEntries live j + ∑ j ∈ S', Step.inactivityPenalty j step := by
      simp only [Run.liveEntries, Finset.sum_add_distrib]
      rw [hS', Finset.sum_filter]
    rw [debitsSnoc, entriesSnoc]
    set fE := flagPenaltyPrice preset E T
    set fO := (U - 1) * flagPenaltyPrice preset O T
    set fH := (U - 1) * flagPenaltyPrice preset Oh T
    have grow : (epochAt m - epochAt x) * (fE + fO) + min (epochAt m - epochAt x) 2 * fH ≤
        (epochAt z - epochAt x) * (fE + fO) + min (epochAt z - epochAt x) 2 * fH := by
      have one : epochAt m - epochAt x ≤ epochAt z - epochAt x := by
        simp only [epochAt]; omega
      exact Nat.add_le_add (Nat.mul_le_mul_right _ one)
        (Nat.mul_le_mul_right _ (min_le_min_right _ one))
    split
    swap
    · omega
    rename_i within
    obtain ⟨added, addedOk⟩ := step.balanceEvents_ok_any_fork
    have atStep : ∀ j, step.penaltyDebitAt j = (added.map (penaltyDebit j)).sum := fun j => by
      simp [Step.penaltyDebitAt, addedOk]
    simp only [atStep]
    cases step with
    | block engine signed due ok =>
      have free := Step.block_balanceEvents_no_penalties addedOk
      have zero : ∀ j, (added.map (penaltyDebit j)).sum = 0 := fun j =>
        List.sum_eq_zero fun _ member => by
          obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
          simp [penaltyDebit, (free e inside).1, (free e inside).2]
      simp only [zero, Finset.sum_const_zero, Nat.add_zero]
      omega
    | slot ok =>
      rcases slot_events_pq ok forkM addedOk with
        rfl | ⟨cached, post, cachedOk, replayOk, rfl, next⟩
      · simp only [List.map_nil, List.sum_nil, Finset.sum_const_zero, Nat.add_zero]
        omega
      have split : pre.snoc (Step.slot ok) = pre.append (Run.nil.snoc (Step.slot ok)) := rfl
      have sizes := registryGrows_of_chainSteps pre.chainSteps
      have wellM := pre.attestingSetsWellFormed lookahead wellFormed
      have sub : S' ⊆ S := Finset.filter_subset _ _
      have entries : ∑ j ∈ S', Step.inactivityPenalty j (Step.slot ok) =
          ∑ j ∈ S', inactivityEntryAt config cached j := by
        simp [Step.inactivityPenalty, ← next, cachedOk]
      obtain ⟨weights, -⟩ := pq_penalty_constants (preset := preset) (config := config) forkM
      have steps : epochAt z - epochAt x = (epochAt m - epochAt x) + 1 := by
        rw [← next]
        simp only [epochAt] at xm ⊢
        omega
      rw [steps]
      -- Each pass is priced at the orbit it reads: held by `x`, or drawn later.
      by_cases early : epochAt m ≤ epochAt x + 1
      · have priced := epochReplay_penaltyDebits_entries (checks := checks) forkM lookahead
          cachedOk replayOk wellM (indexable pre _ split) S' (O := Oh)
          (fun j member => Nat.lt_of_lt_of_le (inside j (sub member)) sizes)
          ((Finset.sum_le_sum_of_subset sub).trans (weight pre _ split))
          (fun set read => by
            refine le_trans ?_ (orbitHeld pre _ split early forkM set read)
            unfold orbitWeight
            exact Finset.sum_le_sum_of_subset sub)
          floorM positive (uplift pre _ split forkM)
        simp only [weights] at priced
        have key : ∑ j ∈ S', (post.2.map (penaltyDebit j)).sum ≤
            fE + fH + ∑ j ∈ S', inactivityEntryAt config cached j := priced
        have held : min (epochAt m - epochAt x + 1) 2 = min (epochAt m - epochAt x) 2 + 1 := by
          omega
        rw [held, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul]
        omega
      · have priced := epochReplay_penaltyDebits_entries (checks := checks) forkM lookahead
          cachedOk replayOk wellM (indexable pre _ split) S' (O := O)
          (fun j member => Nat.lt_of_lt_of_le (inside j (sub member)) sizes)
          ((Finset.sum_le_sum_of_subset sub).trans (weight pre _ split))
          (fun set read => by
            refine le_trans ?_ (orbitLe pre _ split (by omega) forkM set read)
            unfold orbitWeight
            exact Finset.sum_le_sum_of_subset sub)
          floorM positive (uplift pre _ split forkM)
        simp only [weights] at priced
        have key : ∑ j ∈ S', (post.2.map (penaltyDebit j)).sum ≤
            fE + fO + ∑ j ∈ S', inactivityEntryAt config cached j := priced
        have later : min (epochAt m - epochAt x + 1) 2 = min (epochAt m - epochAt x) 2 := by
          omega
        rw [later, Nat.add_mul, Nat.one_mul]
        omega

theorem Run.liveDebits_append {x b y : ForkedBeaconState preset} (high : Nat)
    (live : ForkedBeaconState preset → Nat → Bool) (j : Nat) (pre : Run config checks x b)
    (rest : Run config checks b y) :
    (pre.append rest).liveDebits high live j =
      pre.liveDebits high live j + rest.liveDebits high live j := by
  induction rest with
  | nil => rfl
  | snoc rest step ih =>
    show (pre.append rest).liveDebits high live j + _ = _ + (rest.liveDebits high live j + _)
    rw [ih, Nat.add_assoc]

theorem Run.liveEntries_append {x b y : ForkedBeaconState preset}
    (live : ForkedBeaconState preset → Nat → Bool) (j : Nat) (pre : Run config checks x b)
    (rest : Run config checks b y) :
    (pre.append rest).liveEntries live j = pre.liveEntries live j + rest.liveEntries live j := by
  induction rest with
  | nil => rfl
  | snoc rest step ih =>
    show (pre.append rest).liveEntries live j + _ = _ + (rest.liveEntries live j + _)
    rw [ih, Nat.add_assoc]

open Apriori.Internal in
/-- On a run whose every step output counts `j`, the live debits are all the penalty debits. -/
theorem Run.liveDebits_of_live {x b : ForkedBeaconState preset} (high : Nat)
    (live : ForkedBeaconState preset → Nat → Bool) (j : Nat) (pre : Run config checks x b)
    (allLive : ∀ {a n : ForkedBeaconState preset} (p : Run config checks x a)
      (s : Step config checks a n) (r : Run config checks n b), (p.snoc s).append r = pre →
        live n j = true)
    {before : List (BalanceEvent preset)} (ok : pre.balanceEvents high = .ok before) :
    pre.liveDebits high live j = (before.map (penaltyDebit j)).sum := by
  induction pre generalizing before with
  | nil =>
    cases ok
    rfl
  | @snoc m n pre step ih =>
    simp only [Run.balanceEvents, bind_ok_iff] at ok
    obtain ⟨prior, priorOk, last⟩ := ok
    have prev := ih (fun p s r same => allLive p s (r.snoc step) (by subst same; rfl)) priorOk
    have here : live n j = true := allLive pre step .nil rfl
    simp only [Run.liveDebits, prev, here, true_and]
    split at last
    · rename_i within
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at last
      obtain ⟨added, addedOk, rfl⟩ := last
      simp [within, Step.penaltyDebitAt, addedOk, List.map_append, List.sum_append]
    · rename_i outside
      simp only [pure, Except.pure, Except.ok.injEq] at last
      subst last
      simp [outside]

/-- Live inactivity penalties are among all of a key's inactivity penalties. -/
theorem Run.liveEntries_le_keyInactivity {x y : ForkedBeaconState preset}
    (live : ForkedBeaconState preset → Nat → Bool) (j : Nat) (run : Run config checks x y) :
    run.liveEntries live j ≤ run.keyInactivity j := by
  induction run with
  | nil => exact Nat.le_refl _
  | snoc pre step ih =>
    show pre.liveEntries live j + _ ≤ pre.keyInactivity j + Step.inactivityPenalty j step
    split <;> omega

/-- A run none of whose step outputs counts `j` has no live inactivity penalties at `j`. -/
theorem Run.liveEntries_eq_zero {x y : ForkedBeaconState preset}
    (live : ForkedBeaconState preset → Nat → Bool) (j : Nat) (run : Run config checks x y)
    (dead : ∀ {a n : ForkedBeaconState preset} (p : Run config checks x a)
      (s : Step config checks a n) (r : Run config checks n y), (p.snoc s).append r = run →
        live n j = false) :
    run.liveEntries live j = 0 := by
  induction run with
  | nil => rfl
  | @snoc m n pre step ih =>
    have prev := ih fun p s r same => dead p s (r.snoc step) (by subst same; rfl)
    have here : live n j = false := dead pre step .nil rfl
    simp [Run.liveEntries, prev, here]

/-! ## The keys that leave the count -/

/-- **A departure charge of a run comes from one step**, which assigns the exit it charges.

The validator has no exit at the step's input and one at its output.

The charge reads its effective balance at the input, and the exit at the output. -/
theorem Run.split_of_mem_departureCharges {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) {c : DepartureCharge}
    -- `c` is a departure charge of the tail.
    (mem : c ∈ tail.departureCharges) :
    -- A step from `b` to `n` books the charge.
    ∃ (b n : ForkedBeaconState preset) (pre : Run config checks x b)
      (step : Step config checks b n) (rest : Run config checks n y),
      -- The tail is the run to `b`, that step and the rest.
      (pre.snoc step).append rest = tail ∧ ∃ v w,
        -- The validator is `v` before the step and `w` after it.
        b.state.validators.data[c.index]? = some v ∧ n.state.validators.data[c.index]? = some w ∧
        -- It has no exit epoch before the step, and it has one after.
        v.exitEpoch = FAR_FUTURE_EPOCH ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        -- The charge holds its effective balance and its new exit epoch.
        c.amount = v.effectiveBalance.toNat ∧ c.epoch = w.exitEpoch.toNat := by
  induction tail with
  | nil => simp [Run.departureCharges] at mem
  | @snoc m n pre step ih =>
    simp only [Run.departureCharges, List.mem_append] at mem
    rcases mem with earlier | here
    · obtain ⟨b, n', p, s, r, same, rest⟩ := ih earlier
      exact ⟨b, n', p, s, r.snoc step, by subst same; rfl, rest⟩
    · refine ⟨m, n, pre, step, .nil, rfl, ?_⟩
      obtain ⟨⟨v, i⟩, listed, picked⟩ := List.mem_filterMap.mp here
      have atM : m.state.validators.data[i]? = some v := by
        simpa only [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] using listed
      dsimp only at picked
      split at picked
      · cases picked
      · rename_i w atN
        split at picked
        · rename_i fresh
          cases picked
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at fresh
          exact ⟨v, w, atM, atN, fresh.1, fresh.2, rfl, rfl⟩
        · cases picked

/-! ## The initial slashing penalty of one key -/

/-- Whether a step from `a` to `b` slashes position `i`: unslashed at `a`, slashed at `b`. -/
def slashFlip (a b : ForkedBeaconState preset) (i : Nat) : Bool :=
  !(a.state.validators.data[i]?.map (·.slashed)).getD false &&
    (b.state.validators.data[i]?.map (·.slashed)).getD false

/-- **From PQ, a tail's slashing events take from `j` at most its first penalty, once.**

Either they take nothing, or one step of the tail slashes `j`.

Then they take at most its effective balance at that step's input over the quotient.

The tail ends short of half a slashings vector, so no correlation penalty lands. -/
theorem Run.slashingFalls_le_flip {g x y : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (history : Run config checks g x) (tail : Run config checks x y)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- If `x` is at Izar or later, the Electra cap is at most the Izar cap.
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The tail is shorter than half the slashings vector.
    (short : (getCurrentEpoch y.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    -- The balance events of `tail` are `events`.
    (replayed : tail.balanceEvents high = .ok events)
    {j : Nat} {v : Validator}
    -- The validator at `j` in `x` is `v`.
    (atX : x.state.validators.data[j]? = some v)
    -- It is not slashed.
    (unslashed : v.slashed = false)
    -- The position `j` fits 64 bits.
    (fits : j < 2 ^ 64) :
    -- Either no slashing takes from `j`, or one step of the tail slashes it.
    slashingFalls j events = 0 ∨ ∃ (a b : ForkedBeaconState preset) (step : Step config checks a b),
      -- The tail contains that step.
      tail.Contains step ∧ slashFlip a b j = true ∧
      -- The loss is at most the initial slashing penalty on its balance at that step.
      slashingFalls j events ≤
        effectiveAt a j / preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat := by
  induction tail generalizing events with
  | nil =>
    cases replayed
    exact .inl (by simp [slashingFalls])
  | @snoc m n pre step ih =>
    have mn := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    have previous := ih (by omega) priorOk
    split at rest
    swap
    · cases rest
      rcases previous with zero | ⟨a, b, s, inPre, flip, le⟩
      · exact .inl zero
      · exact .inr ⟨a, b, s, .earlier inPre step, flip, le⟩
    rename_i within
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
    obtain ⟨added, addedOk, rfl⟩ := rest
    rw [slashingFalls_append]
    have reach := history.append pre
    have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    -- The step takes at most the charge at its input, and only if it slashes `j`.
    have stepBound : slashingFalls j added ≤
        if slashFlip m n j then
          effectiveAt m j / preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat
        else 0 := by
      cases step with
      | @block f s t engine signed due ok =>
        have electra : Fork.pectra ≤ f := Nat.le_trans (by decide) pqM
        have quotient : (EthLib.Consensus.parameters preset f).MIN_SLASHING_PENALTY_QUOTIENT =
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA := by
          simp [EthLib.Consensus.parameters, electra]
        have falls := block_slashingFalls_le pqM (reach.invariant genesis.invariant) addedOk fits
          (c := effectiveAt ⟨f, s⟩ j / preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat)
          (by rw [quotient])
        have single : (Run.nil.snoc (Step.block engine signed due ok)).balanceEvents high =
            .ok added := by
          simp [Run.balanceEvents, within, addedOk, bind, Except.bind, pure, Except.pure]
        have count := (Run.whistleblower_sites genesis reach
          (Run.nil.snoc (Step.block engine signed due ok)) pqM caps
          (fun _ => raised (Nat.le_trans (by decide) pq)) single).2 j
        have same : added.countP (newlySlashedBy j) = added.countP (fun e =>
            !(e.before.state.validators.data[j]?.map (·.slashed)).getD true &&
              (e.after.state.validators.data[j]?.map (·.slashed)).getD false) := rfl
        rw [← same] at count
        unfold slashFlip
        split
        · rename_i flipped
          simp only [flipped, ↓reduceIte] at count
          calc slashingFalls j added
              ≤ added.countP (newlySlashedBy j) *
                (effectiveAt ⟨f, s⟩ j / preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) :=
                falls
            _ ≤ 1 * (effectiveAt ⟨f, s⟩ j / preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) :=
                Nat.mul_le_mul_right _ count
            _ = _ := Nat.one_mul _
        · rename_i kept
          simp only [kept, Bool.false_eq_true, ↓reduceIte, Nat.le_zero] at count
          rw [count, Nat.zero_mul] at falls
          exact falls
      | slot ok =>
        rw [slot_slashingFalls_zero pre ok pq caps delay addedOk atX unslashed (by omega)]
        exact Nat.zero_le _
    by_cases flipped : slashFlip m n j = true
    · -- `j` is unslashed at `m`, so no earlier step slashed it.
      have none : slashingFalls j prior = 0 := by
        rcases previous with zero | ⟨a, b, s, inPre, flip, -⟩
        · exact zero
        · exfalso
          obtain ⟨p, r, -⟩ := pre.contains_split s inPre
          have atB : (b.state.validators.data[j]?.map (·.slashed)).getD false = true := by
            simp only [slashFlip, Bool.and_eq_true] at flip
            exact flip.2
          have atM := r.slashedPersistence.flag j atB
          simp only [slashFlip, atM, Bool.not_true, Bool.false_and,
            Bool.false_eq_true] at flipped
      rw [none, Nat.zero_add]
      simp only [flipped, ↓reduceIte] at stepBound
      exact .inr ⟨m, n, step, .last pre step, flipped, stepBound⟩
    · simp only [flipped, Bool.false_eq_true, ↓reduceIte, Nat.le_zero] at stepBound
      rw [stepBound, Nat.add_zero]
      rcases previous with zero | ⟨a, b, s, inPre, flip, le⟩
      · exact .inl zero
      · exact .inr ⟨a, b, s, .earlier inPre step, flip, le⟩

/-! ## One key from `x` to a state where it still counts -/

/-- The quotient of the inactivity penalty from PQ is the one the floor reads. -/
theorem inactivityQuotient_eq :
    inactivityQuotient preset config =
      config.INACTIVITY_SCORE_BIAS.toNat * preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat :=
  rfl

/-- **A key's floor at `x`, net of its leak, fits its value at a later state `z`.**

The key still exits after `z`, whose registry is within its limit.

Its value at `z` is its effective balance there, its charges on the way and one upward band.

Its live inactivity penalties come off the floor.

The leak on its effective balance at `x` comes on top. -/
theorem key_floor_leak {g x z : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (history : Run config checks g x) (run : Run config checks x z)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The longest seed lookahead exceeds the shortest one.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The registry of `z` is within the limit of the preset.
    (within : z.state.RegistryWithinLimit)
    {high : Nat}
    -- The epoch of `z` is at most `high + 1`.
    (cover : (getCurrentEpoch z.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    -- The balance events of `run` are `events`.
    (replayed : run.balanceEvents high = .ok events)
    (live : ForkedBeaconState preset → Nat → Bool) {j : Nat}
    -- The position `j` is in the registry of `x`.
    (inside : j < x.state.validators.data.size)
    -- The validator at `j` has not exited at `z`.
    (stays : ∀ w, z.state.validators.data[j]? = some w → getCurrentEpoch z.state < w.exitEpoch)
    {b L : Nat}
    -- Every inactivity score of `x` is at most `b`.
    (scored : ScoresAtMost b x)
    -- The leak over the run, from the score bound `b`, is at most `L`.
    (leakLe : leakSum config b (epochAt z - epochAt x) ≤ L)
    -- The leak bound `L` is at most the inactivity quotient.
    (leakD : L ≤ inactivityQuotient preset config) :
    -- The floor at `x` and the live leak fit the value at `z`, the charges, one band and `L`.
    min (effectiveAt x j) (min (actualBalanceAt x j) (capAt x j)) *
        inactivityQuotient preset config +
      run.liveEntries live j * inactivityQuotient preset config ≤
    (effectiveAt z j + charged j events + preset.upwardBand) * inactivityQuotient preset config +
      effectiveAt x j * L := by
  have floor := steady_floor genesis history run pq caps bands within cover replayed inside stays
  have peak : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (rest : Run config checks n z),
      (pre.snoc step).append rest = run →
        effectiveAt m j ≤
          max (effectiveAt x j) (effectiveAt z j + charged j events + preset.upwardBand) := by
    intro m n pre step rest same
    exact effectiveAt_le_peak genesis history pre ((Run.nil.snoc step).append rest) pq caps bands
      within cover (by rw [← Run.snoc_append_eq, same]; exact replayed) inside stays
  have inactivity := Run.keyInactivity_mul_le genesis history run pq lookahead inside scored peak
  have liveLe := Nat.mul_le_mul_right (inactivityQuotient preset config)
    (Run.liveEntries_le_keyInactivity live j run)
  have leakScaled := Nat.mul_le_mul_left
    (max (effectiveAt x j) (effectiveAt z j + charged j events + preset.upwardBand)) leakLe
  exact key_leak_le (Nat.min_le_left _ _) floor (Nat.le_refl _)
    (liveLe.trans (inactivity.trans leakScaled)) leakD

/-! ## Which keys still count -/

/-- Whether position `j` holds a validator without an exit. -/
def exitFar (s : ForkedBeaconState preset) (j : Nat) : Bool :=
  (s.state.validators.data[j]?).any (·.exitEpoch == FAR_FUTURE_EPOCH)

/-- A key counts while it stays to the end, `T`, or has no exit yet. -/
def countsIn (T : Finset Nat) (s : ForkedBeaconState preset) (j : Nat) : Bool :=
  decide (j ∈ T) || exitFar s j

/-- From Izar an assigned exit stays assigned along a run. -/
theorem exit_set_persists {a b : ForkedBeaconState preset} (run : Run config checks a b)
    (izar : .izar ≤ a.fork) {j : Nat} {u : Validator}
    (atA : a.state.validators.data[j]? = some u) (set : u.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    ∃ w, b.state.validators.data[j]? = some w ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
  obtain ⟨w, found, life⟩ := (run.registryLifecycle_of_pq izar).validators j u atA
  exact ⟨w, found, by rw [life.exitEpoch set]; exact set⟩

/-- A key outside `T` whose exit is set at a run's start counts at none of its steps. -/
theorem Run.liveEntries_eq_zero_of_set {n y : ForkedBeaconState preset}
    (run : Run config checks n y) (izar : .izar ≤ n.fork) (T : Finset Nat) {j : Nat}
    (outside : j ∉ T) {u : Validator} (atN : n.state.validators.data[j]? = some u)
    (set : u.exitEpoch ≠ FAR_FUTURE_EPOCH) :
    run.liveEntries (countsIn T) j = 0 := by
  induction run with
  | nil => rfl
  | @snoc m o pre step ih =>
    obtain ⟨w, atO, setO⟩ := exit_set_persists (pre.snoc step) izar atN set
    have dead : countsIn T o j = false := by
      simp [countsIn, exitFar, outside, atO, setO]
    simp [Run.liveEntries, ih, dead]

open Apriori.Internal in
/-- On a run to a state where `j` has no exit, every step counts `j`. -/
theorem Run.liveDebits_of_far {x z : ForkedBeaconState preset} (high : Nat)
    (T : Finset Nat) (j : Nat) (run : Run config checks x z) (izar : .izar ≤ x.fork)
    (inside : j < x.state.validators.data.size)
    {v : Validator} (atZ : z.state.validators.data[j]? = some v)
    (far : v.exitEpoch = FAR_FUTURE_EPOCH)
    {before : List (BalanceEvent preset)} (ok : run.balanceEvents high = .ok before) :
    run.liveDebits high (countsIn T) j = (before.map (penaltyDebit j)).sum := by
  induction run generalizing v before with
  | nil =>
    cases ok
    rfl
  | @snoc m n pre step ih =>
    have izarM : .izar ≤ m.fork := Nat.le_trans izar (fork_le_of_chainSteps pre.chainSteps)
    -- No exit at `n`, so none at `m` either.
    obtain ⟨u, atM⟩ : ∃ u, m.state.validators.data[j]? = some u :=
      ⟨_, Array.getElem?_eq_getElem
        (Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps))⟩
    have farM : u.exitEpoch = FAR_FUTURE_EPOCH := by
      by_contra set
      obtain ⟨w, atN, setN⟩ := exit_set_persists (Run.nil.snoc step) izarM atM set
      rw [atZ, Option.some.injEq] at atN
      subst atN
      exact setN far
    simp only [Run.balanceEvents, bind_ok_iff] at ok
    obtain ⟨prior, priorOk, last⟩ := ok
    have prev := ih atM farM priorOk
    have here : countsIn T n j = true := by
      simp [countsIn, exitFar, atZ, far]
    simp only [Run.liveDebits, prev, here, true_and]
    split at last
    · rename_i within
      simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at last
      obtain ⟨added, addedOk, rfl⟩ := last
      simp [within, Step.penaltyDebitAt, addedOk, List.map_append, List.sum_append]
    · rename_i outside
      simp only [pure, Except.pure, Except.ok.injEq] at last
      subst last
      simp [outside]

theorem partials_append (i : Nat) (one two : List (BalanceEvent preset)) :
    StakeFall.partials i (one ++ two) = StakeFall.partials i one + StakeFall.partials i two := by
  simp [StakeFall.partials, List.map_append, List.sum_append]

/-- A steady key at `x` is a validator there: active, unslashed and without an exit. -/
theorem mem_steady {x : ForkedBeaconState preset} {j : Nat} (member : j ∈ steady x) :
    j < x.state.validators.data.size ∧ ∃ v, x.state.validators.data[j]? = some v ∧
      isActiveValidator v (getCurrentEpoch x.state) = true ∧ v.slashed = false ∧
      v.exitEpoch = FAR_FUTURE_EPOCH := by
  obtain ⟨range, held⟩ := Finset.mem_filter.mp member
  refine ⟨Finset.mem_range.mp range, ?_⟩
  cases found : x.state.validators.data[j]? with
  | none => simp [found] at held
  | some v =>
    simp only [found, Option.any_some, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq] at held
    exact ⟨v, rfl, held.1.1, held.1.2, held.2⟩

/-- A steady key at `x` that is not active at `y` has an exit there, by the epoch of `y`.

The exit lands after the epoch of `x` and the lookahead. -/
theorem steady_leaver_exit
    -- The preset has the seed lookaheads and the set window that the PQ rules need.
    (window : RingWindow preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {fork : Fork}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    {xs ys : BeaconState preset fork} (tail : Run config checks ⟨fork, xs⟩ ⟨fork, ys⟩) {j : Nat}
    -- At the start `j` is active, unslashed and not exiting.
    (member : j ∈ steady ⟨fork, xs⟩)
    -- At the end `j` is not active.
    (leaves : activeAt ⟨fork, ys⟩ j = false) :
    -- The validator has no exit epoch at `xs`.
    ∃ v w, xs.validators.data[j]? = some v ∧ v.exitEpoch = FAR_FUTURE_EPOCH ∧
      -- It has one at `ys`.
      ys.validators.data[j]? = some w ∧ w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      -- The exit is after the epoch of `xs` and the lookahead.
      (getCurrentEpoch xs).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < w.exitEpoch.toNat ∧
      -- The exit is at or before the epoch of `ys`.
      w.exitEpoch.toNat ≤ (getCurrentEpoch ys).toNat := by
  obtain ⟨inside, v, atX, active, -, far⟩ := mem_steady member
  have leaver : j ∈ leavers ⟨fork, xs⟩ ⟨fork, ys⟩ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr inside, ?_, by simp [leaves]⟩
    simp [activeAt, atX, active]
  obtain ⟨w, atY, exitLe⟩ := leaver_exit tail pq leaver
  dsimp only at exitLe
  have bound := getCurrentEpoch_succ_lt_farFuture twoSlots ys
  have set : w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
    intro same
    have := UInt64.le_iff_toNat_le.mp exitLe
    rw [same] at this
    omega
  have activated : v.activationEpoch ≤ getCurrentEpoch xs := by
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
    exact active.1
  exact ⟨v, w, atX, far, atY, set,
    exit_after_lookahead window twoSlots pq tail atX far activated atY set,
    UInt64.le_iff_toNat_le.mp exitLe⟩

/-! ## The steady stake, its losses and the total at `y` -/

/-- A filtered list sums to at most the list. -/
theorem filter_map_sum_le {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split
    · simp only [List.map_cons, List.sum_cons]
      omega
    · omega

/-- **The steady stake at `x`, net of its leak, is the total at `y` and the window's losses.**

Each steady key stays active at `y` or leaves the active set by `y`.

A key that stays keeps its floor less its charges and one band (`key_floor_leak` at `y`).

A key that leaves keeps it up to the booking of its exit, at its booked price there.

The booked prices and the partial withdrawals share the exit churn.

That is `Run.bookingsPartials_le_jointAt`.

The flag penalties are priced per epoch (`Run.liveDebits_le`); the inactivity penalties cancel.

The slashings come on top. Everything is scaled by the inactivity quotient. -/
theorem steady_le_losses
    -- The preset has the seed lookaheads and the set window that the PQ rules need.
    (window : RingWindow preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g x y : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The Electra cap is at most the Izar cap.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    (history : Run config checks g x) (tail : Run config checks x y)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    -- The registry of `y` is within the limit of the preset.
    (within : y.state.RegistryWithinLimit)
    {high : Nat}
    -- The epoch of `y` is at most `high + 1`.
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    -- The balance events of `tail` are `events`.
    (replayed : tail.balanceEvents high = .ok events)
    (e k : Nat)
    -- Every exit churn limit that a step of the tail reads is at most `e`.
    (exitRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → ∀ rate : Gwei,
        exitChurnLimitAtFork config a.state = .ok rate → rate.toNat ≤ e)
    -- Every consolidation churn limit that a step of the tail reads is at most `k`.
    (consolidationRates : ∀ {a b : ForkedBeaconState preset} (step : Step config checks a b),
      tail.Contains step → .pectra ≤ a.fork → ∀ rate : Gwei,
        getConsolidationChurnLimit config a.state = .ok rate → rate.toNat ≤ k)
    {b L : Nat}
    -- Every inactivity score of `x` is at most `b`.
    (scored : ScoresAtMost b x)
    -- The leak over the run, from the score bound `b`, is at most `L`.
    (leakLe : leakSum config b (epochAt y - epochAt x) ≤ L)
    -- The leak bound `L` is at most the inactivity quotient.
    (leakD : L ≤ inactivityQuotient preset config)
    {E O Oh T U : Nat}
    -- The floor `T` is positive.
    (positive : 0 < T)
    -- The eligible weight of the steady stake is at most `E` at each state of the tail.
    (weight : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∑ j ∈ steady x, Apriori.Internal.eligibleWeight m.state j ≤ E)
    -- Up to one epoch after `x`, the steady orbit weight in the previous set is at most `Oh`.
    (orbitHeld : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → epochAt m ≤ epochAt x + 1 →
      ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        orbitWeight m.state set (steady x) ≤ Oh)
    -- More than one epoch after `x`, the steady orbit weight in the previous set is at most `O`.
    (orbitLe : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → epochAt x + 1 < epochAt m →
      ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        orbitWeight m.state set (steady x) ≤ O)
    -- The total active stake is at least `T` at each state of `tail` before its end.
    (floor : FlooredBefore tail T)
    -- The previous set has at most `U` orbit candidates per seat at each state of the run.
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    {total : Gwei}
    -- The total active stake of `y` is `total`.
    (totalOk : getTotalActiveStake y.state = .ok total) :
    -- The steady stake, times the quotient, fits the total and every loss, times the quotient.
    (∑ j ∈ steady x, min (effectiveAt x j) (min (actualBalanceAt x j) (capAt x j))) *
        inactivityQuotient preset config ≤
      (total.toNat +
          -- What leaves: partial withdrawals, one Izar cap, the churns and what the queues carry.
          ((x.state.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList.map
            (·.amount.toNat)).sum +
          preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
          (epochAt y + 1 - (epochAt x + preset.MAX_SEED_LOOKAHEAD.toNat)) * e +
          (epochAt y - (epochAt x + preset.MAX_SEED_LOOKAHEAD.toNat)) * k +
          queueCarryExcess e k x.state +
          -- One upward band for each steady key.
          (steady x).card * preset.upwardBand +
          -- The flag penalties, with the orbits that `x` holds priced at `Oh`.
          ((epochAt y - epochAt x) *
              (flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T) +
            min (epochAt y - epochAt x) 2 * ((U - 1) * flagPenaltyPrice preset Oh T)) +
          -- The slashing penalties.
          ∑ j ∈ steady x, slashingFalls j events) * inactivityQuotient preset config +
        -- The leak takes at most `L` on each effective balance, unscaled.
        (∑ j ∈ steady x, effectiveAt x j) * L := by
  obtain ⟨xf, xs⟩ := x
  obtain ⟨yf, ys⟩ := y
  obtain rfl : xf = .pq := fork_eq_pq_of_le pq
  obtain rfl : yf = .pq :=
    fork_eq_pq_of_le (Nat.le_trans pq (fork_le_of_chainSteps tail.chainSteps))
  set D := inactivityQuotient preset config with hD
  set S := steady (⟨.pq, xs⟩ : ForkedBeaconState preset) with hS
  set T' := S.filter (fun j => activeAt (⟨.pq, ys⟩ : ForkedBeaconState preset) j = true) with hT
  set V := S.filter (fun j => ¬ activeAt (⟨.pq, ys⟩ : ForkedBeaconState preset) j = true)
    with hV
  have izarX : Fork.izar ≤ Fork.pq := by decide
  have indexable := (history.invariant genesis.invariant).registryIndexable
  have small : ∀ i ∈ S, i < 2 ^ 64 := fun i member =>
    Nat.lt_of_lt_of_le (mem_steady member).1 indexable
  have epochs := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  have izarLe : config.IZAR_FORK_EPOCH.toNat ≤ (getCurrentEpoch xs).toNat :=
    UInt64.le_iff_toNat_le.mp (history.izarForkEpoch_le genesis izarX)
  -- Each leaving key has its exit charged by the tail, inside the window.
  set post : Finset ValidatorIndex := V.image UInt64.ofNat with hpost
  have chargedPost : ∀ v ∈ post, ∃ charge ∈ tail.departureCharges, charge.index = v.toNat ∧
      (getCurrentEpoch xs).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < charge.epoch ∧
      charge.epoch ≤ (getCurrentEpoch ys).toNat := by
    intro v member
    obtain ⟨j, jV, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨jS, leaves⟩ := Finset.mem_filter.mp jV
    obtain ⟨old, w, atX, far, atY, set, late, due⟩ :=
      steady_leaver_exit window twoSlots pq tail jS (by simpa using leaves)
    obtain ⟨charge, inTail, index, epoch⟩ :=
      departure_charge_of_assigned_lowered tail j old w atX atY far set
    have epochEq : charge.epoch = w.exitEpoch.toNat := by
      rcases epoch with same | ⟨-, atFork⟩
      · exact same
      · exfalso
        rw [atFork] at late
        omega
    refine ⟨charge, inTail, ?_, by omega, by omega⟩
    rw [index, UInt64.toNat_ofNat_of_lt' (small j jS)]
  obtain ⟨booked, priced, exits⟩ := Run.bookingsPartials_le_jointAt genesis caps
    (fun _ => raised) pq history tail e k exitRates consolidationRates post chargedPost replayed S
    small
  dsimp only at exits
  set live := countsIn T' with hlive
  set val : Nat → Nat := fun j =>
    if activeAt (⟨.pq, ys⟩ : ForkedBeaconState preset) j = true then
      effectiveAt ⟨.pq, ys⟩ j else booked (UInt64.ofNat j) with hval
  -- Each steady key, net of its leak, fits its value, its charges and one band.
  have perKey : ∀ j ∈ S,
      min (effectiveAt ⟨.pq, xs⟩ j)
            (min (actualBalanceAt ⟨.pq, xs⟩ j) (capAt ⟨.pq, xs⟩ j)) * D +
          tail.liveEntries live j * D ≤
        (val j + preset.upwardBand + tail.liveDebits high live j + slashingFalls j events +
            StakeFall.partials j events) * D + effectiveAt ⟨.pq, xs⟩ j * L := by
    intro j jS
    obtain ⟨inside, v, atX, active, -, far⟩ := mem_steady jS
    by_cases stay : activeAt (⟨.pq, ys⟩ : ForkedBeaconState preset) j = true
    · -- A key that stays: its value is its effective balance at `y`.
      have jT : j ∈ T' := Finset.mem_filter.mpr ⟨jS, stay⟩
      have stays : ∀ w, ys.validators.data[j]? = some w → getCurrentEpoch ys < w.exitEpoch := by
        intro w read
        simp only [activeAt, read, Option.any_some, isActiveValidator, Bool.and_eq_true,
          decide_eq_true_eq] at stay
        exact stay.2
      have one := key_floor_leak genesis history tail pq caps bands window.seedRoom within cover
        replayed live inside stays scored leakLe leakD
      have debits : (events.map (Apriori.Internal.penaltyDebit j)).sum =
          tail.liveDebits high live j :=
        (Run.liveDebits_of_live high live j tail (fun _ _ _ _ => by
          simp [hlive, countsIn, jT]) replayed).symm
      have split : charged j events =
          tail.liveDebits high live j + slashingFalls j events + StakeFall.partials j events := by
        rw [charged_eq, penalties_eq_debits_add_slashingFalls, debits]
      have valEq : val j = effectiveAt ⟨.pq, ys⟩ j := by simp [hval, stay]
      rw [split] at one
      rw [valEq]
      have same : effectiveAt ⟨.pq, ys⟩ j +
            (tail.liveDebits high live j + slashingFalls j events + StakeFall.partials j events) +
            preset.upwardBand =
          effectiveAt ⟨.pq, ys⟩ j + preset.upwardBand + tail.liveDebits high live j +
            slashingFalls j events + StakeFall.partials j events := by omega
      rw [same] at one
      exact one
    · -- A key that leaves: its value is its booked price, its floor read at the booking.
      have jV : j ∈ V := Finset.mem_filter.mpr ⟨jS, stay⟩
      have jT : j ∉ T' := fun member => stay (Finset.mem_filter.mp member).2
      obtain ⟨charge, inTail, index, amount⟩ :=
        priced (UInt64.ofNat j) (Finset.mem_image_of_mem _ jV)
      have index' : charge.index = j := by
        rw [index, UInt64.toNat_ofNat_of_lt' (small j jS)]
      obtain ⟨bb, nn, pre, step, rest, same, vb, wn, atB, atN, farB, setN, amountEq, -⟩ :=
        Run.split_of_mem_departureCharges tail inTail
      rw [index'] at atB atN
      obtain ⟨before, beforeOk, initial⟩ := Run.balanceEvents_prefix pre
        ((Run.nil.snoc step).append rest) high events
        (by rw [← Run.snoc_append_eq, same]; exact replayed)
      have later := currentEpoch_le_of_chainSteps ((Run.nil.snoc step).append rest).chainSteps
      have withinB : bb.state.RegistryWithinLimit :=
        Nat.le_trans (registryGrows_of_chainSteps ((Run.nil.snoc step).append rest).chainSteps)
          within
      have coverB : (getCurrentEpoch bb.state).toNat ≤ high + 1 :=
        Nat.le_trans (UInt64.le_iff_toNat_le.mp later) cover
      have staysB : ∀ w, bb.state.validators.data[j]? = some w →
          getCurrentEpoch bb.state < w.exitEpoch := by
        intro w read
        rw [atB, Option.some.injEq] at read
        subst read
        rw [farB]
        have := getCurrentEpoch_succ_lt_farFuture twoSlots bb.state
        exact UInt64.lt_iff_toNat_lt.mpr (by omega)
      have leakB : leakSum config b (epochAt bb - epochAt ⟨.pq, xs⟩) ≤ L :=
        (leakSum_mono (by
          have := UInt64.le_iff_toNat_le.mp later
          dsimp only at this
          simp only [epochAt]
          omega)).trans leakLe
      have one := key_floor_leak genesis history pre pq caps bands window.seedRoom withinB coverB
        beforeOk live inside staysB scored leakB leakD
      rw [← hD] at one
      have effB : effectiveAt bb j = val j := by
        have : val j = booked (UInt64.ofNat j) := by simp [hval, stay]
        rw [this, ← amount, amountEq]
        simp [effectiveAt, atB]
      -- After the booking the key no longer counts.
      have izarN : Fork.izar ≤ nn.fork :=
        Nat.le_trans izarX (Nat.le_trans (fork_le_of_chainSteps pre.chainSteps)
          step.chainStep.fork_le)
      have deadN : live nn j = false := by
        simp [hlive, countsIn, exitFar, jT, atN, setN]
      have entries : tail.liveEntries live j = pre.liveEntries live j := by
        rw [← same, Run.liveEntries_append,
          Run.liveEntries_eq_zero_of_set rest izarN T' jT atN setN]
        simp [Run.liveEntries, deadN]
      have debits : pre.liveDebits high live j ≤ tail.liveDebits high live j := by
        rw [← same, Run.liveDebits_append]
        show pre.liveDebits high live j + _ + _ ≥ _
        omega
      have preDebits : pre.liveDebits high live j =
          (before.map (Apriori.Internal.penaltyDebit j)).sum :=
        Run.liveDebits_of_far high T' j pre izarX inside atB farB beforeOk
      obtain ⟨more, rfl⟩ := initial
      have chargedLe : charged j before ≤
          tail.liveDebits high live j + slashingFalls j (before ++ more) +
            StakeFall.partials j (before ++ more) := by
        rw [charged_eq, penalties_eq_debits_add_slashingFalls, ← preDebits, slashingFalls_append,
          partials_append]
        omega
      have scaled := Nat.mul_le_mul_right D (show effectiveAt bb j + charged j before +
          preset.upwardBand ≤ val j + preset.upwardBand + tail.liveDebits high live j +
            slashingFalls j (before ++ more) + StakeFall.partials j (before ++ more) by omega)
      rw [entries]
      omega
  generalize preset.upwardBand = up at perKey ⊢
  have summed := Finset.sum_le_sum perKey
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at summed
  have upEq : ∑ _j ∈ S, up = S.card * up := by
    rw [Finset.sum_const, smul_eq_mul]
  rw [upEq] at summed
  generalize S.card * up = bandsTotal at summed ⊢
  -- The values: the stayers' effective balances at `y`, then the leavers' booked prices.
  have values : ∑ j ∈ S, val j =
      ∑ j ∈ T', effectiveAt ⟨.pq, ys⟩ j + ∑ j ∈ V, booked (UInt64.ofNat j) := by
    rw [hval, Finset.sum_ite]
  have stayers : ∑ j ∈ T', effectiveAt ⟨.pq, ys⟩ j ≤ total.toNat := by
    have atY := sum_le_activeStakeSum (y := ⟨.pq, ys⟩) T'
      (fun i member => (Finset.mem_filter.mp member).2)
    have read := getTotalActiveStake_eq_activeStake (s := ⟨.pq, ys⟩) totalOk
    unfold activeStake at read
    omega
  have leavers : ∑ j ∈ V, booked (UInt64.ofNat j) = Models.stake booked post := by
    unfold Models.stake
    rw [hpost, Finset.sum_image fun a inA c inC same =>
      by
        have one := congrArg UInt64.toNat same
        rwa [UInt64.toNat_ofNat_of_lt' (small a (Finset.mem_filter.mp inA).1),
          UInt64.toNat_ofNat_of_lt' (small c (Finset.mem_filter.mp inC).1)] at one]
  -- The flag penalties: the live debits less the live inactivity penalties.
  have flags := Run.liveDebits_le tail pq window.seedRoom (high := high) live S
    (fun j member => (mem_steady member).1)
    (history.attestingSetsWellFormed window.seedRoom
      (.of_lt (by rw [genesis.phase0]; decide) _))
    positive
    (fun pre _ _ => ((history.append pre).invariant genesis.invariant).registryIndexable)
    weight orbitHeld orbitLe floor uplift
  have pending : (((xs.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList.filter
        fun entry => entry.withdrawableEpoch.toNat ≤ (getCurrentEpoch ys).toNat).map
          (·.amount.toNat)).sum ≤
      ((xs.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList.map
        (·.amount.toNat)).sum :=
    filter_map_sum_le _ _ _
  simp only [epochAt] at summed flags ⊢
  set P := ∑ j ∈ S, tail.liveDebits high live j
  set I := ∑ j ∈ S, tail.liveEntries live j
  have flagsD := Nat.mul_le_mul_right D flags
  simp only [Nat.add_mul] at summed flagsD ⊢
  rw [values, Nat.add_mul, leavers] at summed
  have exitsD := Nat.mul_le_mul_right D (show Models.stake booked post +
      ∑ i ∈ S, StakeFall.partials i events ≤ _ from exits)
  have pendingD := Nat.mul_le_mul_right D pending
  have stayersD := Nat.mul_le_mul_right D stayers
  simp only [Nat.add_mul] at summed exitsD ⊢
  omega

/-! ## The flag price of the window -/

/-- The flag penalty price, times the root of the total, is at most the base reward factor's share.

The source and target weights are 15 and 26 of 64 from PQ, so their part is below one. -/
theorem flagPenaltyPrice_mul_le (X T : Nat) :
    flagPenaltyPrice preset X T * Nat.sqrt T ≤ preset.BASE_REWARD_FACTOR.toNat * X := by
  unfold flagPenaltyPrice
  have weights : (participationFlagWeight .pq ⟨0, by decide⟩).toNat +
      (participationFlagWeight .pq ⟨1, by decide⟩).toNat ≤ WEIGHT_DENOMINATOR.toNat := by
    decide
  have denominator : WEIGHT_DENOMINATOR.toNat = 64 := by decide
  generalize (participationFlagWeight .pq ⟨0, by decide⟩).toNat +
    (participationFlagWeight .pq ⟨1, by decide⟩).toNat = c at weights
  rw [denominator] at weights ⊢
  by_cases zero : Nat.sqrt T = 0
  · rw [zero, Nat.mul_zero]
    exact Nat.zero_le _
  have whole := Nat.div_mul_le_self (c * preset.BASE_REWARD_FACTOR.toNat * X) (64 * Nat.sqrt T)
  have share : c * preset.BASE_REWARD_FACTOR.toNat * X ≤
      64 * (preset.BASE_REWARD_FACTOR.toNat * X) := by
    have := Nat.mul_le_mul_right (preset.BASE_REWARD_FACTOR.toNat * X) weights
    calc c * preset.BASE_REWARD_FACTOR.toNat * X
        = c * (preset.BASE_REWARD_FACTOR.toNat * X) := by ring
      _ ≤ _ := this
  generalize c * preset.BASE_REWARD_FACTOR.toNat * X / (64 * Nat.sqrt T) = q at whole
  have : q * Nat.sqrt T * 64 ≤ 64 * (preset.BASE_REWARD_FACTOR.toNat * X) := by
    calc q * Nat.sqrt T * 64 = q * (64 * Nat.sqrt T) := by ring
      _ ≤ _ := whole.trans share
  omega

/-- The candidates per orbit seat are at least one. -/
theorem one_le_upliftWithin {o : StakeSeen} {W : Nat} : 1 ≤ upliftWithin config preset o W := by
  unfold upliftWithin
  omega

/-- **The flag price of a window, times the root, fits what `earned` prices and the payments.**

Each of at most `W` epochs prices the eligible weight `E` and the orbit uplift on `O`.

The two passes that read orbits `x` holds price `Oh` instead.

Each weight is a funded amount and the window's rewards `R` and whistleblower rewards `S`. -/
theorem flagPrice_mul_le {o : StakeSeen} {W A k T R S E O Oh : Nat}
    -- The run has at most `W` epochs.
    (epochs : k ≤ W)
    -- `E` is at most the registry, the funded credits and the payments.
    (eligible : E ≤ o.registry + fundedWithin config preset o W A + R + S)
    -- `O` is at most the seats, half the entries, a band per seat, funded credits and payments.
    (late : O ≤ o.seats + entriesWithin config preset o W A / 2 +
      config.ORBIT_SIZE.toNat * preset.upwardBand + fundedWithin config preset o W A + R + S)
    -- `Oh` is at most the orbits that `x` holds, the funded credits and the payments.
    (held : Oh ≤ o.heldOrbits + fundedWithin config preset o W A + R + S) :
    -- The flag penalties, times the root of `T`, fit what the window earned and what it paid.
    (k * (flagPenaltyPrice preset E T +
          (upliftWithin config preset o W - 1) * flagPenaltyPrice preset O T) +
        min k 2 * ((upliftWithin config preset o W - 1) * flagPenaltyPrice preset Oh T)) *
      Nat.sqrt T ≤
    earned config preset o W A +
      (W + 2) * preset.BASE_REWARD_FACTOR.toNat * upliftWithin config preset o W * (R + S) := by
  have one := one_le_upliftWithin (config := config) (preset := preset) (o := o) (W := W)
  have fE := flagPenaltyPrice_mul_le (preset := preset) E T
  have fO := flagPenaltyPrice_mul_le (preset := preset) O T
  have fH := flagPenaltyPrice_mul_le (preset := preset) Oh T
  unfold earned
  dsimp only
  generalize upliftWithin config preset o W = U at one ⊢
  generalize preset.BASE_REWARD_FACTOR.toNat = F at fE fO fH ⊢
  generalize fundedWithin config preset o W A = Fu at eligible late held ⊢
  generalize o.seats + entriesWithin config preset o W A / 2 +
    config.ORBIT_SIZE.toNat * preset.upwardBand = Q at late ⊢
  generalize flagPenaltyPrice preset E T = pE at fE ⊢
  generalize flagPenaltyPrice preset O T = pO at fO ⊢
  generalize flagPenaltyPrice preset Oh T = pH at fH ⊢
  generalize Nat.sqrt T = r at fE fO fH ⊢
  obtain ⟨u, rfl⟩ : ∃ u, U = u + 1 := ⟨U - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have twice : min k 2 ≤ 2 := Nat.min_le_right _ _
  -- Each price times the root is at most its weight times the factor.
  have a := Nat.mul_le_mul_left k fE
  have b := Nat.mul_le_mul_left (k * u) fO
  have c := Nat.mul_le_mul_left (min k 2 * u) fH
  have a' := Nat.mul_le_mul_left (k * F) eligible
  have b' := Nat.mul_le_mul_left (k * F * u) late
  have c' := Nat.mul_le_mul_left (min k 2 * F * u) held
  have kW := Nat.mul_le_mul_right (F * (o.registry + Fu + R + S)) epochs
  have kW' := Nat.mul_le_mul_right (F * u * (Q + Fu + R + S)) epochs
  have two := Nat.mul_le_mul_right (F * u * (o.heldOrbits + Fu + R + S)) twice
  nlinarith [Nat.zero_le (F * u * Fu), Nat.zero_le (F * u * Q), Nat.zero_le (F * (R + S)),
    Nat.zero_le (F * o.registry), Nat.zero_le (F * Fu), Nat.zero_le (F * u * (R + S))]

/-- **The exit term of `steady_le_losses` fits what the kept stake takes off for exits.**

The queues' carries above the churns are within the carries that `x` shows.

Each churn counts at most once per epoch of the window, as the lookahead is at least one. -/
theorem exits_le_window
    -- The preset has the seed lookaheads and the set window that the PQ rules need.
    (window : RingWindow preset)
    {x : ForkedBeaconState preset}
    -- The state `x` is at PQ or later.
    (px : .pq ≤ x.fork)
    {high : Nat} {y : ForkedBeaconState preset}
    -- The epoch of `y` is at most `high + 1`.
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (A : Nat) :
    -- What leaves by the end of the tail fits the backlog, the exit churn and `leftWithin`.
    ((x.state.pendingPartialWithdrawals (Nat.le_trans (by decide) px)).data.toList.map
          (·.amount.toNat)).sum +
        preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
        (epochAt y + 1 - (epochAt x + preset.MAX_SEED_LOOKAHEAD.toNat)) *
          exitChurnAt config preset (UInt64.ofNat A) +
        (epochAt y - (epochAt x + preset.MAX_SEED_LOOKAHEAD.toNat)) *
          consolidationChurnAt config preset (UInt64.ofNat A) +
        queueCarryExcess (exitChurnAt config preset (UInt64.ofNat A))
          (consolidationChurnAt config preset (UInt64.ofNat A)) x.state ≤
      (stakeSeen config x px).exitBacklog +
        (high + 1 - (getCurrentEpoch x.state).toNat) * exitChurnAt config preset (UInt64.ofNat A) +
        leftWithin config preset (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) A := by
  have seed := window.seedRoom
  have exitsOpen := Nat.mul_le_mul_right (exitChurnAt config preset (UInt64.ofNat A))
    (show epochAt y + 1 - (epochAt x + preset.MAX_SEED_LOOKAHEAD.toNat) ≤
      high + 1 - (getCurrentEpoch x.state).toNat by simp only [epochAt]; omega)
  have consolidationsOpen := Nat.mul_le_mul_right
    (consolidationChurnAt config preset (UInt64.ofNat A))
    (show epochAt y - (epochAt x + preset.MAX_SEED_LOOKAHEAD.toNat) ≤
      high + 1 - (getCurrentEpoch x.state).toNat by simp only [epochAt]; omega)
  have electra : .pectra ≤ x.fork := Nat.le_trans (by decide) px
  have carries : queueCarryExcess (exitChurnAt config preset (UInt64.ofNat A))
      (consolidationChurnAt config preset (UInt64.ofNat A)) x.state ≤
      (x.state.exitBalanceToConsume electra).toNat +
        (x.state.consolidationBalanceToConsume electra).toNat := by
    unfold queueCarryExcess exitCarryExcess consolidationCarryExcess
    simp only [electra, ↓reduceDIte]
    split <;> split <;> omega
  unfold leftWithin
  simp only [stakeSeen]
  omega

/-! ## The kept stake -/

/-- **The kept stake fits the total, the rewards and the slashings, given the window's losses.**

`main` is `steady_le_losses` at the leak term `L`, when `L` is below the quotient.

At or above the quotient the leak takes the whole steady stake, so nothing is kept. -/
theorem kept_le_of_losses {o : StakeSeen} {W A total X F Z count paid slashed : Nat}
    -- The inactivity score bias and the inactivity penalty quotient are positive.
    (positive : 0 < config.INACTIVITY_SCORE_BIAS.toNat *
      preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)
    -- The window is shorter than half the slashings vector.
    (short : W < preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2)
    -- The steady stake is at most its effective balance.
    (steadyLe : o.steady ≤ o.steadyEffective)
    {Y : Nat}
    -- If the leak is below the quotient, the steady stake is at most `Y` and the leak's share.
    (main : leakSum config o.maxScore W <
        config.INACTIVITY_SCORE_BIAS.toNat * preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat →
      o.steady * (config.INACTIVITY_SCORE_BIAS.toNat *
          preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat) ≤
        Y * (config.INACTIVITY_SCORE_BIAS.toNat *
              preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat) +
          o.steadyEffective * leakSum config o.maxScore W)
    -- `Y` is at most the total, the exits, the bands, the flag penalties and the slashings.
    (split : Y ≤ total + X + count * preset.upwardBand + F + Z)
    -- The bands of the steady keys are at most two increments for each.
    (bands : count * preset.upwardBand ≤
      2 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat * o.steadyCount)
    -- The exits fit the backlog, the exit churn of the window and what else can leave.
    (exits : X ≤ o.exitBacklog + W * exitChurnAt config preset (UInt64.ofNat A) +
      leftWithin config preset o W A)
    -- The flag penalties are at most `paid`.
    (flags : F ≤ paid)
    -- The slashing penalties are at most `slashed`.
    (slashings : Z ≤ slashed) :
    -- What the window keeps fits the total, the flag penalties and the slashings.
    keptBeforeFlags config preset o W A ≤ total + paid + slashed := by
  unfold keptBeforeFlags
  dsimp only
  split
  · omega
  generalize hD : config.INACTIVITY_SCORE_BIAS.toNat *
    preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat = D at positive main ⊢
  have sumEq : W * o.maxScore + config.INACTIVITY_SCORE_BIAS.toNat * (W * (W + 1) / 2) =
      leakSum config o.maxScore W := rfl
  rw [sumEq]
  by_cases big : D ≤ leakSum config o.maxScore W
  · -- The leak takes everything.
    rw [Nat.min_eq_left big, Nat.mul_div_cancel _ positive]
    omega
  · rw [Nat.min_eq_right (by omega)]
    generalize leakSum config o.maxScore W = L at big main
    have scaled := main (by omega)
    have under : o.steady - Y ≤ o.steadyEffective * L / D := by
      rw [Nat.le_div_iff_mul_le positive, Nat.sub_mul]
      omega
    generalize o.steadyEffective * L / D = Q at under ⊢
    generalize 2 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat * o.steadyCount = B2 at bands ⊢
    generalize W * exitChurnAt config preset (UInt64.ofNat A) = G at exits ⊢
    generalize leftWithin config preset o W A = H at exits ⊢
    generalize count * preset.upwardBand = C at bands split
    omega

end EthLib.Consensus.DirectSafety
