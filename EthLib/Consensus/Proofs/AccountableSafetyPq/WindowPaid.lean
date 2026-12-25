module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.RingCeiling
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.EligibilityAppended
import EthLib.Consensus.Proofs.Transition.SlashedExit
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.DirectSafety.Apriori.Issuance
import EthLib.Consensus.Proofs.DirectSafety.Apriori.Whistleblower

/-!
# The rewards of a window and the floor on its total, from their recurrences

`WindowPaid` (S5, S6) follows from two recurrences on what a window pays.

`TotalFloored` (S7) follows from `WindowLost` by induction on the prefixes of a tail.

The whistleblower half of the recurrence follows from the per-key funding parts.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base StakeFall

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **The recurrences of the rewards and the whistleblower payments of a window.**

Attesters earn on their base, on what they were paid, and on what slashings paid them.

A slashing pays a fixed share of a stake that the payments can have raised. -/
def WindowRecurrence (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  OnWindow config checks preset fun {x _} tail px _ _ W A events =>
    let o := stakeSeen config x px
    W < preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat →
    ∀ T, rootSpend config preset o W < Nat.sqrt T → FlooredBefore tail T →
      creditsOf .rewards events * Nat.sqrt T ≤ earned config preset o W A +
          (W + 2) * preset.BASE_REWARD_FACTOR.toNat * upliftWithin config preset o W *
            (creditsOf .rewards events + creditsOf .slashings events) ∧
        creditsOf .slashings events * (preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 2) ≤
          o.registry + fundedWithin config preset o W A + creditsOf .rewards events

/-- **S5, S6 from the recurrences**, when the whistleblower quotient is at least 3. -/
theorem windowPaid_of_recurrence
    (quotient : 3 ≤ preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)
    (recurrence : WindowRecurrence config checks preset) : WindowPaid config checks preset := by
  intro g x y genesis shared tail px py high A events fits cover replayed bounded
  dsimp only
  intro short T enough floor
  obtain ⟨rewards, slashings⟩ :=
    recurrence genesis shared tail px py high A events fits cover replayed bounded short T enough
      floor
  exact le_paidWithin_of_recurrence (by omega) enough rewards slashings

/-- The count of the steps of a run. -/
private def runLength {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => 0
  | _, .snoc pre _ => runLength pre + 1

private theorem runLength_append {x m y : ForkedBeaconState preset} (one : Run config checks x m)
    (two : Run config checks m y) :
    runLength (one.append two) = runLength one + runLength two := by
  induction two with
  | nil => rfl
  | snoc two step ih =>
    show runLength (one.append two) + 1 = runLength one + (runLength two + 1)
    rw [ih]
    omega

/-- **S7 from `WindowLost`.**

Each total before the end is above the floor, by induction on the prefixes of the tail.

So `WindowLost` applies at the floor itself, and the losses leave at least half the kept stake. -/
theorem totalFloored_of_lost
    (quotients : preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1 ≤
      preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat)
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    (churns : ExitChurnOrder config)
    (term : StakeFall.windowTerm preset ≤ 2 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (lost : WindowLost config checks preset) : TotalFloored config checks preset := by
  intro g x y genesis shared tail px py high A events fits cover replayed bounded limit
  -- The claim for every tail from `x` of at most `n` steps.
  suffices key : ∀ n {y : ForkedBeaconState preset} (tail : Run config checks x y)
      (py : .pq ≤ y.fork) (events : List (BalanceEvent preset)), runLength tail ≤ n →
      (getCurrentEpoch y.state).toNat ≤ high + 1 → tail.balanceEvents high = .ok events →
      BoundedBefore tail (UInt64.ofNat A) → y.state.RegistryWithinLimit → ∀ d, 2 ≤ d → ∀ total,
        getBaseRewardTotal config y.state = .ok total →
        totalFloor config preset d (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) A ≤ total.toNat from
    key _ tail py events (Nat.le_refl _) cover replayed bounded limit
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y tail py events short cover replayed bounded limit d two total totalOk
  unfold totalFloor
  dsimp only
  split
  · exact Nat.zero_le _
  rename_i open_
  obtain ⟨enough, half⟩ := not_or.mp open_
  -- Each total before the end is at least the floor, which is the kept stake over `d` here.
  have floor : FlooredBefore tail (keptBeforeFlags config preset (stakeSeen config x px)
      (high + 1 - (getCurrentEpoch x.state).toNat) A / d) := by
    intro m _ pre step rest split mTotal mOk
    subst split
    have later : runLength pre < n := by
      have : runLength (pre.snoc step) = runLength pre + 1 := rfl
      rw [runLength_append, this] at short
      omega
    have pm : .pq ≤ m.fork := Nat.le_trans px (fork_le_of_chainSteps pre.chainSteps)
    have epoch : (getCurrentEpoch m.state).toNat ≤ high + 1 := Nat.le_trans
      (UInt64.le_iff_toNat_le.mp
        (currentEpoch_le_of_chainSteps ((Run.nil.snoc step).append rest).chainSteps))
      cover
    obtain ⟨before, beforeOk, -⟩ := Run.balanceEvents_prefix pre ((Run.nil.snoc step).append rest)
      high events (by rw [← Run.snoc_append_eq]; exact replayed)
    -- A strict prefix of `pre` is a strict prefix of the tail.
    have boundedPre : BoundedBefore pre (UInt64.ofNat A) := by
      intro a b pre' step' rest' same
      exact bounded pre' step' (rest'.append ((Run.nil.snoc step).append rest))
        (by rw [Run.append_assoc, same, ← Run.snoc_append_eq])
    -- The registry only grows, so the limit at the end holds at `m`.
    have limitPre : m.state.RegistryWithinLimit := Nat.le_trans
      (registryGrows_of_chainSteps ((Run.nil.snoc step).append rest).chainSteps) limit
    have prior := ih (runLength pre) later pre pm before (Nat.le_refl _) epoch beforeOk boundedPre
      limitPre d two mTotal mOk
    unfold totalFloor at prior
    dsimp only at prior
    rwa [ite_eq_right open_] at prior
  have loss := lost quotients caps bands churns term genesis shared tail px py high A events fits
    cover replayed bounded limit _ (Nat.lt_of_not_le enough) floor total totalOk
  have := Nat.div_le_div_left two (by omega)
    (a := keptBeforeFlags config preset (stakeSeen config x px)
      (high + 1 - (getCurrentEpoch x.state).toNat) A)
  omega

/-! ## The whistleblower payments of a window -/

/-- A strict prefix of a tail before a step inherits the ceiling of the tail. -/
private theorem boundedBefore_prefix {x a b y : ForkedBeaconState preset} {A : Gwei}
    (pre : Run config checks x a) (step : Step config checks a b) (post : Run config checks b y)
    (bounded : BoundedBefore ((pre.snoc step).append post) A) : BoundedBefore pre A := by
  intro c d pre' step' rest' same
  exact bounded pre' step' (rest'.append ((Run.nil.snoc step).append post))
    (by rw [Run.append_assoc, same, ← Run.snoc_append_eq])

/-- The flags of a step that newly slashes position `i`: unslashed or absent before, slashed after.
-/
abbrev NewlySlashed {a b : ForkedBeaconState preset} (i : Nat) : Prop :=
  (!(a.state.validators.data[i]?.map (·.slashed)).getD false &&
    (b.state.validators.data[i]?.map (·.slashed)).getD false) = true

/-- From PQ, a position that a step newly slashes held an unslashed validator before the step.

A slot step sets no slashed flag, and a block appends no validator. -/
theorem Step.newlySlashed_held {a b : ForkedBeaconState preset} (step : Step config checks a b)
    (pa : .pq ≤ a.fork) {i : Nat} (flip : NewlySlashed (a := a) (b := b) i) :
    ∃ v w, a.state.validators.data[i]? = some v ∧ v.slashed = false ∧
      b.state.validators.data[i]? = some w ∧ w.slashed = true := by
  obtain ⟨before, after⟩ : (a.state.validators.data[i]?.map (·.slashed)).getD false = false ∧
      (b.state.validators.data[i]?.map (·.slashed)).getD false = true := by
    simpa only [NewlySlashed, Bool.and_eq_true, Bool.not_eq_true'] using flip
  obtain ⟨w, later, slashed⟩ : ∃ w, b.state.validators.data[i]? = some w ∧ w.slashed = true := by
    cases found : b.state.validators.data[i]? with
    | none => simp [found] at after
    | some w => exact ⟨w, rfl, by simpa [found] using after⟩
  have inside := (Array.getElem?_eq_some_iff.mp later).1
  cases step with
  | slot ok =>
    have := slashedFlagAt_advanceSlotAcross ok i
    simp only [slashedFlagAt, before, after] at this
    cases this
  | @block fork s t engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have size := processBlock_validators_size pa run.processedOk
    obtain ⟨v, found⟩ : ∃ v, s.validators.data[i]? = some v :=
      ⟨_, Array.getElem?_eq_getElem (by simp only at inside; omega)⟩
    exact ⟨v, w, found, by simpa [found] using before, later, slashed⟩

/-- **A key slashed in the window still cannot withdraw at its end.**

A slashing delays the withdrawal by the slashings vector from the epoch of the step.

The window is shorter than that vector, and a slashed key keeps its withdrawable epoch. -/
theorem newlySlashed_mem_unwithdrawn {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (px : .pq ≤ x.fork) (caps : CapOrder preset)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) {high : Nat}
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (short : high + 1 - (getCurrentEpoch x.state).toNat <
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {a b : ForkedBeaconState preset} (step : Step config checks a b) (member : tail.Contains step)
    {i : Nat} (flip : NewlySlashed (a := a) (b := b) i) : i ∈ unwithdrawn y := by
  obtain ⟨pre, post, rfl⟩ := tail.contains_split step member
  have pa : .pq ≤ a.fork := Nat.le_trans px (fork_le_of_chainSteps pre.chainSteps)
  obtain ⟨v, w, found, unslashed, later, slashed⟩ := step.newlySlashed_held pa flip
  obtain ⟨assigned, delayed⟩ := (Run.nil.snoc step).newly_slashed_withdrawableEpoch_of_caps caps
    delay i v w found later unslashed slashed
  have grows := registryGrows_of_chainSteps post.chainSteps
  have inside := Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp later).1 grows
  obtain ⟨u, atY⟩ : ∃ u, y.state.validators.data[i]? = some u :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  obtain ⟨-, same⟩ := post.slashed_withdrawable_eq_of_assigned caps i w u later atY slashed assigned
  have xa := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  have ay := UInt64.le_iff_toNat_le.mp
    (currentEpoch_le_of_chainSteps ((Run.nil.snoc step).append post).chainSteps)
  simp only [unwithdrawn, Finset.mem_filter, Finset.mem_range, atY, Option.any_some,
    decide_eq_true_eq]
  refine ⟨inside, UInt64.lt_iff_toNat_lt.mpr ?_⟩
  rw [same]
  omega

/-- **A key slashed in the window counts at most its reserve at `x` and its credits.**

It is S1 for a key of the registry of `x`, and `NewKeysCredited` for a later one. -/
theorem newlySlashed_effective_le {g x y : ForkedBeaconState preset}
    (newKeys : NewKeysCredited config checks preset) (genesis : Genesis config checks g)
    (shared : Run config checks g x) (tail : Run config checks x y) (px : .pq ≤ x.fork)
    {high A : Nat} {events : List (BalanceEvent preset)} (fits : A < 2 ^ 64)
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (replayed : tail.balanceEvents high = .ok events)
    (bounded : BoundedBefore tail (UInt64.ofNat A))
    {a b : ForkedBeaconState preset} (step : Step config checks a b) (member : tail.Contains step)
    (i : Nat) : effectiveAt a i ≤ reserveAt x i + credits i events := by
  obtain ⟨pre, post, rfl⟩ := tail.contains_split step member
  have pa : .pq ≤ a.fork := Nat.le_trans px (fork_le_of_chainSteps pre.chainSteps)
  have coverA : (getCurrentEpoch a.state).toNat ≤ high + 1 := Nat.le_trans
    (UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps ((Run.nil.snoc step).append post).chainSteps)) cover
  obtain ⟨before, beforeOk, prefix_⟩ := Run.balanceEvents_prefix pre
    ((Run.nil.snoc step).append post) high events (by rw [← Run.snoc_append_eq]; exact replayed)
  have more := credits_le_of_prefix i prefix_
  by_cases inside : i < x.state.validators.data.size
  · have one := effectiveAt_le_reserveAt_add_credits pre px coverA beforeOk inside
    omega
  · have one := newKeys genesis shared pre px pa high A before fits coverA beforeOk
      (boundedBefore_prefix pre step post bounded) i (by omega)
    omega

/-- Past the registry of `x` the reserve at `x` is zero, since the balances match the registry. -/
theorem reserveAt_eq_zero {x : ForkedBeaconState preset} (matched : BalancesMatch x.state)
    {i : Nat} (outside : x.state.validators.data.size ≤ i) : reserveAt x i = 0 := by
  have balances : x.state.balances.data.size ≤ i := by
    unfold BalancesMatch at matched
    omega
  simp [reserveAt, effectiveAt, actualBalanceAt, Array.getElem?_eq_none outside,
    Array.getElem?_eq_none balances]

/-- **The whistleblower half of the recurrence.**

Each newly slashed key pays at most its effective balance over the quotient, its whistleblower and
proposer shares together.

That effective balance is at most the key's reserve at `x` and its credits, and the key cannot
withdraw at the end of the window.

So the payments, times the quotient, are at most the registry, the funded credits and the window's
rewards and payments. -/
theorem slashings_recurrence {g x y : ForkedBeaconState preset}
    (newKeys : NewKeysCredited config checks preset) (caps : CapOrder preset)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (quotient : 3 ≤ preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)
    (genesis : Genesis config checks g) (shared : Run config checks g x)
    (tail : Run config checks x y) (px : .pq ≤ x.fork)
    {high A : Nat} {events : List (BalanceEvent preset)} (fits : A < 2 ^ 64)
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (replayed : tail.balanceEvents high = .ok events)
    (bounded : BoundedBefore tail (UInt64.ofNat A))
    (short : high + 1 - (getCurrentEpoch x.state).toNat <
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    (funded : ∑ j ∈ unwithdrawn y, credits j events ≤
      fundedWithin config preset (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) A +
        creditsOf .rewards events + creditsOf .slashings events) :
    creditsOf .slashings events * (preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 2) ≤
      (stakeSeen config x px).registry +
        fundedWithin config preset (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) A +
        creditsOf .rewards events := by
  -- The recorded slashing credits are within their limits.
  obtain ⟨found, foundOk, limited⟩ := shared.balanceEvents_bounded tail genesis high
  rw [replayed] at foundOk
  obtain rfl := (Except.ok.inj foundOk).symm
  have observed : creditsOf .slashings events ≤
      (events.map fun e => if e.source = .slashings then e.creditLimit else 0).sum := by
    unfold creditsOf
    exact List.sum_le_sum fun e member => by
      split
      · exact (limited e member).1
      · exact Nat.le_refl _
  -- Each newly slashed key is charged its reserve and credits over the quotient.
  have charged := Apriori.Internal.slashing_credits_le shared tail genesis high cover
    (unwithdrawn y)
    (fun j => (reserveAt x j + credits j events) /
      preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)
    (fun {a b} step member i _ flip => by
      have pa : .pq ≤ a.fork := Nat.le_trans px (tail.fork_le_of_contains member)
      have electra : Fork.pectra ≤ a.fork := Nat.le_trans (by decide) pa
      refine ⟨newlySlashed_mem_unwithdrawn tail px caps delay cover short step member flip, ?_⟩
      have rate : (EthLib.Consensus.parameters preset a.fork).WHISTLEBLOWER_REWARD_QUOTIENT =
          preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA := by
        simp [EthLib.Consensus.parameters, electra]
      rw [rate]
      exact Nat.div_le_div_right
        (newlySlashed_effective_le newKeys genesis shared tail px fits cover replayed bounded
          step member i))
    replayed
  have pooled := Apriori.Internal.sum_div_le (unwithdrawn y)
    (fun j => reserveAt x j + credits j events) preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat
  -- The reserves of the keys that cannot withdraw are at most the registry at `x`.
  have matched := (Run.invariant (Genesis.invariant genesis) shared).balancesMatch
  have reserves : ∑ j ∈ unwithdrawn y, reserveAt x j ≤ (stakeSeen config x px).registry := by
    show _ ≤ reserveOf x (Finset.range x.state.validators.data.size)
    refine Finset.sum_le_sum_of_ne_zero fun j _ nonzero => ?_
    rw [Finset.mem_range]
    by_contra outside
    exact nonzero (reserveAt_eq_zero matched (Nat.le_of_not_lt outside))
  rw [Finset.sum_add_distrib] at pooled
  -- So the payments times the quotient are at most the reserves, credits and payments.
  set q := preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat
  set S := creditsOf .slashings events
  have whole : S ≤ ((stakeSeen config x px).registry +
      fundedWithin config preset (stakeSeen config x px)
        (high + 1 - (getCurrentEpoch x.state).toNat) A +
      creditsOf .rewards events + S) / q :=
    calc S ≤ _ := observed
      _ ≤ _ := charged
      _ ≤ _ := pooled
      _ ≤ _ := Nat.div_le_div_right (by omega)
  have times := (Nat.le_div_iff_mul_le (by omega)).mp whole
  have split : S * q = S * (q - 2) + S * 2 := by
    rw [← Nat.mul_add]
    congr 1
    omega
  omega

end EthLib.Consensus.DirectSafety
