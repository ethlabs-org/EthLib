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
# The whistleblower payments of a window, from the per-key funding parts

A key slashed in the window still cannot withdraw at its end, and it counts at most its reserve at
`x` and its credits.

So the whistleblower payments, times the quotient less two, are at most the registry, the funded
credits and the window's rewards.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The whistleblower payments of a window -/

/-- A strict prefix of a tail before a step inherits the ceiling of the tail. -/
theorem boundedBefore_prefix {x a b y : ForkedBeaconState preset} {A : Gwei}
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
  have strict : (getCurrentEpoch y.state).toNat < u.withdrawableEpoch.toNat := by
    rw [same]
    omega
  -- The set reads the withdrawable epoch strictly or not, and the strict bound gives either.
  refine ⟨inside, ?_⟩
  first
    | exact UInt64.lt_iff_toNat_lt.mpr strict
    | exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt strict)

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
