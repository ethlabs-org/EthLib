module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.RingCeiling
public import EthLib.Consensus.Proofs.StakeFall.Window
public import EthLib.Consensus.Proofs.AccountableSafetyPq.InactivityPerKey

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

open Base StakeFall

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
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (tail : Run config checks x y) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    (within : y.state.RegistryWithinLimit) {high : Nat}
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    {i : Nat} (inside : i < x.state.validators.data.size)
    (stays : ∀ w, y.state.validators.data[i]? = some w → getCurrentEpoch y.state < w.exitEpoch) :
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
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (tail : Run config checks x y) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    (within : y.state.RegistryWithinLimit) {high : Nat}
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (S : Finset Nat) (inside : ∀ i ∈ S, i < x.state.validators.data.size)
    {total : Gwei} (totalOk : getTotalActiveStake y.state = .ok total) :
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

Their recurrence reads the rewards `Q` and the slashings `S` of the window, which `WindowPaid` bounds.

Then the penalties, over the root less what the payments use up, fit the reward base. -/
theorem le_paidWithin_of_penalties {P Q S root : Nat} {o : StakeSeen} {W A : Nat}
    (quotient : 0 < preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1)
    (enough : rootSpend config preset o W < root)
    (penalties : P * root ≤ earned config preset o W A +
      (W + 2) * preset.BASE_REWARD_FACTOR.toNat * upliftWithin config preset o W * (Q + S))
    (rewards : Q ≤ paidWithin config preset o W A root)
    (slashings : S ≤ slashingWithin config preset o W A root) :
    P ≤ paidWithin config preset o W A root := by
  have open_ : ¬ root ≤ rootSpend config preset o W := Nat.not_le.mpr enough
  have paidEq : paidWithin config preset o W A root =
      rewardBase config preset o W A / (root - rootSpend config preset o W) := by
    unfold paidWithin
    simp only [open_, ↓reduceIte]
  rw [paidEq] at rewards ⊢
  rw [Nat.le_div_iff_mul_le (by omega)]
  unfold slashingWithin at slashings
  rw [paidEq] at slashings
  unfold rootSpend at enough ⊢
  unfold rewardBase at paidEq ⊢
  dsimp only at enough paidEq ⊢
  generalize (W + 2) * preset.BASE_REWARD_FACTOR.toNat * upliftWithin config preset o W = all
    at penalties enough paidEq ⊢
  generalize preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1 = q
    at quotient slashings enough paidEq ⊢
  generalize o.registry + fundedWithin config preset o W A = B at slashings paidEq ⊢
  generalize earned config preset o W A = N at penalties paidEq ⊢
  generalize hp : (N + all * (B / q + 1)) / (root - (all + all / q + 1)) = p
    at rewards slashings ⊢
  -- The slashings, rounded up, cost at most the base share and a share of the rewards bound.
  have share : S ≤ B / q + 1 + p / q := by
    refine Nat.le_trans slashings ?_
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
  -- The rewards bound is the floor of the base over the open root, so one more passes the base.
  have floor : (N + all * (B / q + 1)) < (p + 1) * (root - (all + all / q + 1)) := by
    rw [← hp]
    exact Nat.lt_succ_mul_div_of_pos (by omega) |>.trans_eq' rfl |> fun h => by
      have := Nat.lt_div_mul_add (a := N + all * (B / q + 1))
        (b := root - (all + all / q + 1)) (by omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
  by_contra above
  have big : p + 1 ≤ P := by
    by_contra small
    have : P ≤ p := by omega
    have := Nat.mul_le_mul_right (root - (all + all / q + 1)) this
    have : (N + all * (B / q + 1)) / (root - (all + all / q + 1)) *
        (root - (all + all / q + 1)) ≤ N + all * (B / q + 1) := Nat.div_mul_le_self _ _
    rw [hp] at this
    omega
  -- `P` times the root is at most the base and `p` times what the payments use up.
  have split : root = (root - (all + all / q + 1)) + (all + all / q + 1) := by omega
  have total : P * root ≤ N + all * (B / q + 1) + p * (all + all / q + 1) := by omega
  have lower := Nat.mul_le_mul_right (root - (all + all / q + 1)) big
  have expand : P * root = P * (root - (all + all / q + 1)) + P * (all + all / q + 1) := by
    conv_lhs => rw [split]
    ring
  have more := Nat.mul_le_mul_right (all + all / q + 1) (Nat.le_of_succ_le big)
  omega

open Apriori.Internal in
/-- **`Run.penaltyDebits_inactivity` with the floor on the total only before the end.**

Each step reads the total at its input, so the end of the run never prices a debit.

So `FlooredBefore`, which leaves out the end, is enough. -/
theorem Run.penaltyDebits_inactivity_before {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : run.balanceEvents high = .ok events)
    (S : Finset Nat) (inside : ∀ j ∈ S, j < x.state.validators.data.size)
    (wellFormed : AttestingSetsWellFormed x.state)
    {E O T U : Nat} (positive : 0 < T)
    (indexable : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest → m.state.RegistryIndexable)
    (weight : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest →
      ∑ j ∈ S, eligibleWeight m.state j ≤ E)
    (orbitLe : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        orbitWeight m.state set S ≤ O)
    (floor : FlooredBefore run T)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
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

end EthLib.Consensus.DirectSafety
