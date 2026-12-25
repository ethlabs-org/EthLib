module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.RingCeiling
public import EthLib.Consensus.Proofs.AccountableSafetyPq.TailChargesPricing
public import EthLib.Consensus.Proofs.AccountableSafetyPq.CoreBalancePricing
public import EthLib.Consensus.Proofs.CoreEntryProgress
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.EligibilityAppended
import EthLib.Consensus.Proofs.Transition.SlashedExit
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.DirectSafety.Apriori.Issuance
import EthLib.Consensus.Proofs.DirectSafety.Apriori.Whistleblower
import EthLib.Consensus.Proofs.Transition.RunAttestingSets
import EthLib.Consensus.Proofs.Transition.Totality.OrbitRewards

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
theorem newlySlashed_held {a b : ForkedBeaconState preset} (step : Step config checks a b)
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
    have size : run.result.validators.data.size = s.validators.data.size :=
      processBlock_validators_size pa run.processedOk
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
  obtain ⟨v, w, found, unslashed, later, slashed⟩ := newlySlashed_held step pa flip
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
  exact ⟨inside, UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt strict)⟩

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
  rw [← Except.ok.inj foundOk] at limited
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

/-! ## The eligible stake at each prefix -/

/-- The credits of one source grow as events are added. -/
theorem creditsOf_le_of_prefix (source : BalanceSource) {one two : List (BalanceEvent preset)}
    (prefix_ : one <+: two) : creditsOf source one ≤ creditsOf source two := by
  obtain ⟨rest, rfl⟩ := prefix_
  simp only [creditsOf, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-- The reserves at `x` of any positions are at most the registry at `x`.

Past the registry of `x` a reserve is zero. -/
theorem reserve_sum_le_registry {x : ForkedBeaconState preset} (px : .pq ≤ x.fork)
    (matched : BalancesMatch x.state) (S : Finset Nat) :
    ∑ j ∈ S, reserveAt x j ≤ (stakeSeen config x px).registry := by
  show _ ≤ reserveOf x (Finset.range x.state.validators.data.size)
  refine Finset.sum_le_sum_of_ne_zero fun j _ nonzero => ?_
  rw [Finset.mem_range]
  by_contra outside
  exact nonzero (reserveAt_eq_zero matched (Nat.le_of_not_lt outside))

/-- An eligible key counts at most its effective balance. -/
theorem eligibleWeight_le_effectiveAt (m : ForkedBeaconState preset) (j : Nat) :
    Apriori.Internal.eligibleWeight m.state j ≤ effectiveAt m j := by
  unfold Apriori.Internal.eligibleWeight effectiveAt
  cases m.state.validators.data[j]? with
  | none => exact Nat.le_refl _
  | some v =>
    simp only [Option.map_some, Option.getD_some]
    split <;> omega

/-- **An eligible key cannot withdraw yet.**

It is active at the previous epoch, so it exits at the current epoch or later and withdraws no
earlier. Or it is slashed with a withdrawable epoch after the previous epoch. -/
theorem mem_unwithdrawn_of_eligibleWeight {m : ForkedBeaconState preset}
    (ordered : ExitsOrdered m.state) {j : Nat}
    (nonzero : Apriori.Internal.eligibleWeight m.state j ≠ 0) : j ∈ unwithdrawn m := by
  have previous := getPreviousEpoch_toNat m.state
  cases found : m.state.validators.data[j]? with
  | none => simp [Apriori.Internal.eligibleWeight, found] at nonzero
  | some v =>
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    have orderedV := UInt64.le_iff_toNat_le.mp (ordered v (Array.mem_of_getElem? found))
    simp only [unwithdrawn, Finset.mem_filter, Finset.mem_range, found, Option.any_some,
      decide_eq_true_eq]
    refine ⟨inside, UInt64.le_iff_toNat_le.mpr ?_⟩
    cases eligible : isEligibleValidator m.fork (getPreviousEpoch m.state) v with
    | error e => simp [Apriori.Internal.eligibleWeight, found, eligible] at nonzero
    | ok b =>
      cases b with
      | false => simp [Apriori.Internal.eligibleWeight, found, eligible] at nonzero
      | true =>
        unfold isEligibleValidator at eligible
        split at eligible
        · rename_i active
          simp only [isActiveValidatorAtFork, isActiveValidator, Bool.and_eq_true,
            decide_eq_true_eq] at active
          have exits := UInt64.lt_iff_toNat_lt.mp active.2
          omega
        · split at eligible
          · cases next : Uint64.addChecked (getPreviousEpoch m.state) 1 with
            | error e =>
              simp [next, liftArith, liftAccessor, Except.mapError, bind, Except.bind]
                at eligible
            | ok r =>
              simp [next, liftArith, liftAccessor, Except.mapError, bind, Except.bind, pure,
                Except.pure] at eligible
              have sum := (Uint64.addChecked_ok_iff.mp next).2
              have later := UInt64.lt_iff_toNat_lt.mp eligible
              simp only [UInt64.toNat_one] at sum
              omega
          · cases eligible

/-- **E. The eligible stake at a prefix is at most the registry and the window's credits.**

A key counts its reserve at `x` and its credits by S1, or its credits by `NewKeysCredited`.

An eligible key cannot withdraw yet, so `CreditsFunded` at the prefix bounds those credits. -/
theorem eligibleWeight_le_funded (newKeys : NewKeysCredited config checks preset)
    (funded : CreditsFunded config checks preset) (caps : CapOrder preset)
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (bands : preset.IncrementWithinUpwardBand)
    (delays : config.UpgradeDelayFits)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g x y : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (shared : Run config checks g x) (tail : Run config checks x y) (px : .pq ≤ x.fork)
    {high A : Nat} {events : List (BalanceEvent preset)} (fits : A < 2 ^ 64)
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (replayed : tail.balanceEvents high = .ok events)
    (bounded : BoundedBefore tail (UInt64.ofNat A))
    {m : ForkedBeaconState preset} (pre : Run config checks x m) (rest : Run config checks m y)
    (split : pre.append rest = tail) {before : List (BalanceEvent preset)}
    (beforeOk : pre.balanceEvents high = .ok before) :
    ∑ j ∈ Finset.range m.state.validators.data.size, Apriori.Internal.eligibleWeight m.state j ≤
      (stakeSeen config x px).registry +
        fundedWithin config preset (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) A +
        creditsOf .rewards events + creditsOf .slashings events := by
  subst split
  have pm : .pq ≤ m.fork := Nat.le_trans px (fork_le_of_chainSteps pre.chainSteps)
  have coverM : (getCurrentEpoch m.state).toNat ≤ high + 1 :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)) cover
  obtain ⟨found, foundOk, prefix_⟩ := Run.balanceEvents_prefix pre rest high events replayed
  rw [Except.ok.inj (foundOk.symm.trans beforeOk)] at prefix_
  have boundedPre : BoundedBefore pre (UInt64.ofNat A) := fun pre' step' rest' same =>
    bounded pre' step' (rest'.append rest) (by rw [Run.append_assoc, same])
  -- Each key counts at most its reserve at `x` and its credits before `m`.
  have keyBound : ∀ j, effectiveAt m j ≤ reserveAt x j + credits j before := fun j => by
    by_cases inside : j < x.state.validators.data.size
    · exact effectiveAt_le_reserveAt_add_credits pre px coverM beforeOk inside
    · have := newKeys genesis shared pre px pm high A before fits coverM beforeOk boundedPre j
        (Nat.le_of_not_lt inside)
      omega
  have orderedM := (Run.invariant (Genesis.invariant genesis) (shared.append pre)).exitsOrdered
  have matched := (Run.invariant (Genesis.invariant genesis) shared).balancesMatch
  have credited := funded caps raised window bands delays delay twoSlots genesis shared pre px pm
    high A before fits coverM beforeOk boundedPre
  have rewards := creditsOf_le_of_prefix .rewards prefix_
  have slashings := creditsOf_le_of_prefix .slashings prefix_
  have reserves := reserve_sum_le_registry (config := config) px matched (unwithdrawn m)
  calc ∑ j ∈ Finset.range m.state.validators.data.size, Apriori.Internal.eligibleWeight m.state j
      ≤ ∑ j ∈ unwithdrawn m, Apriori.Internal.eligibleWeight m.state j :=
        Finset.sum_le_sum_of_ne_zero fun j _ nonzero =>
          mem_unwithdrawn_of_eligibleWeight orderedM nonzero
    _ ≤ ∑ j ∈ unwithdrawn m, (reserveAt x j + credits j before) :=
        Finset.sum_le_sum fun j _ => (eligibleWeight_le_effectiveAt m j).trans (keyBound j)
    _ = ∑ j ∈ unwithdrawn m, reserveAt x j + ∑ j ∈ unwithdrawn m, credits j before :=
        Finset.sum_add_distrib
    _ ≤ _ := by omega

/-! ## The orbit stake at each prefix -/

/-- **An orbit member of the previous or the current epoch cannot withdraw yet.**

It is active at its epoch, so it exits at the current epoch or later, and withdraws no earlier. -/
theorem orbitPositions_subset_unwithdrawn {m : ForkedBeaconState preset}
    (wellFormed : AttestingSetsWellFormed m.state) (ordered : ExitsOrdered m.state)
    (pm : .pq ≤ m.fork) {epoch : Epoch}
    (recent : epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) :
    orbitPositions m pm epoch ⊆ unwithdrawn m := by
  intro j member
  rw [orbitPositions] at member
  revert member
  cases read : getAttestingSet m.state pm epoch with
  | error e => intro member; simp at member
  | ok set =>
    intro member
    simp only [List.mem_toFinset, List.mem_map] at member
    obtain ⟨i, inOrbit, rfl⟩ := member
    have inArray : i ∈ set.orbit.data := Array.mem_toList_iff.mp inOrbit
    have perm := Base.mergeSort_perm (set.core.data.toList ++ set.orbit.data.toList)
      (fun a b => decide (a ≤ b))
    have inMembers : i ∈ set.members := perm.symm.subset (List.mem_append_right _ inOrbit)
    have inside := (wellFormed.orbit pm read).2 i inArray
    obtain ⟨v, found⟩ : ∃ v, m.state.validators.data[i.toNat]? = some v :=
      ⟨_, Array.getElem?_eq_getElem inside⟩
    have active := wellFormed.active pm epoch set read i inMembers v found
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
    have exits := UInt64.lt_iff_toNat_lt.mp active.2
    have orderedV := UInt64.le_iff_toNat_le.mp (ordered v (Array.mem_of_getElem? found))
    have previous := getPreviousEpoch_toNat m.state
    simp only [unwithdrawn, Finset.mem_filter, Finset.mem_range, found, Option.any_some,
      decide_eq_true_eq]
    refine ⟨inside, UInt64.le_iff_toNat_le.mpr ?_⟩
    rcases recent with rfl | rfl <;> omega

/-- **O. The orbit stake at a prefix is at most its seat price and the window's credits.**

`OrbitKeys` prices each seat and bounds its member by the price and its credits.

An orbit member cannot withdraw yet, so `CreditsFunded` at the prefix bounds those credits.

The price splits the orbits that `x` holds from the later ones, by the epoch. -/
theorem orbitEffective_le_price (funded : CreditsFunded config checks preset)
    (orbitKeys : OrbitKeys config checks preset) (caps : CapOrder preset)
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (bands : preset.IncrementWithinUpwardBand)
    (delays : config.UpgradeDelayFits)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {g x y : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (shared : Run config checks g x) (tail : Run config checks x y) (px : .pq ≤ x.fork)
    (py : .pq ≤ y.fork) {high A : Nat} {events : List (BalanceEvent preset)} (fits : A < 2 ^ 64)
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (replayed : tail.balanceEvents high = .ok events)
    (bounded : BoundedBefore tail (UInt64.ofNat A))
    {m : ForkedBeaconState preset} (pre : Run config checks x m) (rest : Run config checks m y)
    (split : pre.append rest = tail) (pm : .pq ≤ m.fork) {before : List (BalanceEvent preset)}
    (beforeOk : pre.balanceEvents high = .ok before) (epoch : Epoch)
    (recent : epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) :
    ∑ j ∈ orbitPositions m pm epoch, effectiveAt m j ≤
      orbitSeatPrice config preset x px (high + 1 - (getCurrentEpoch x.state).toNat) A epoch +
        fundedWithin config preset (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) A +
        creditsOf .rewards events + creditsOf .slashings events := by
  obtain ⟨ob, priced⟩ := orbitKeys bands genesis shared tail px py high A events fits cover
    replayed bounded
  obtain ⟨prices, perKey⟩ := priced pre rest split pm before beforeOk epoch recent
  subst split
  have coverM : (getCurrentEpoch m.state).toNat ≤ high + 1 :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)) cover
  obtain ⟨found, foundOk, prefix_⟩ := Run.balanceEvents_prefix pre rest high events replayed
  rw [Except.ok.inj (foundOk.symm.trans beforeOk)] at prefix_
  have boundedPre : BoundedBefore pre (UInt64.ofNat A) := fun pre' step' rest' same =>
    bounded pre' step' (rest'.append rest) (by rw [Run.append_assoc, same])
  have credited := funded caps raised window bands delays delay twoSlots genesis shared pre px pm
    high A before fits coverM beforeOk boundedPre
  have rewards := creditsOf_le_of_prefix .rewards prefix_
  have slashings := creditsOf_le_of_prefix .slashings prefix_
  have orderedM := (Run.invariant (Genesis.invariant genesis) (shared.append pre)).exitsOrdered
  have wellFormed : AttestingSetsWellFormed m.state :=
    (shared.append pre).attestingSetsWellFormed lookahead
      (.of_lt (by rw [genesis.phase0]; decide) _)
  have members := Finset.sum_le_sum_of_subset (f := fun j => credits j before)
    (orbitPositions_subset_unwithdrawn wellFormed orderedM pm recent)
  calc ∑ j ∈ orbitPositions m pm epoch, effectiveAt m j
      ≤ ∑ j ∈ orbitPositions m pm epoch, (ob epoch j + credits j before) :=
        Finset.sum_le_sum perKey
    _ = ∑ j ∈ orbitPositions m pm epoch, ob epoch j +
          ∑ j ∈ orbitPositions m pm epoch, credits j before := Finset.sum_add_distrib
    _ ≤ _ := by omega

/-! ## The rewards pass, one price per epoch crossed -/

open Apriori.Internal in
/-- **From PQ, a run's reward credits over `S`: its blocks' rewards and one price per epoch.**

Each epoch crossed pays the price of the weights at the slot that crosses it.

So the price may change from one epoch to the next.

Only the inputs of steps are read, never the end of the run. -/
theorem Run.rewardCredits_le_epochs {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : run.balanceEvents high = .ok events)
    (S : Finset Nat) (wellFormed : AttestingSetsWellFormed x.state)
    (E O : Nat → Nat) {T U : Nat} (positive : 0 < T)
    (reads : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (rest : Run config checks n y),
      (pre.snoc step).append rest = run →
      (m.state.RegistryIndexable ∧ BalancesMatch m.state) ∧
      ∑ j ∈ S, eligibleWeight m.state j ≤ E (epochAt m) ∧
      (∀ (late : .pq ≤ m.fork) set,
        getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
          orbitWeight m.state set S ≤ O (epochAt m) ∧
            set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) ∧
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat) :
    ∑ j ∈ S, (events.map (rewardCredit j)).sum ≤
      Run.blockRewardCredits S run +
        ∑ k ∈ Finset.range (epochAt y - epochAt x),
          epochRewardPrice preset (E (epochAt x + k)) (O (epochAt x + k)) T U := by
  induction run generalizing events with
  | nil =>
    cases replayed
    simp
  | @snoc m z pre step ih =>
    have forkM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have mz := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨earlier, earlierOk, last⟩ := replayed
    have prior := ih earlierOk fun pre' step' rest' same =>
      reads pre' step' (rest'.snoc step) (by rw [← same]; rfl)
    obtain ⟨⟨indexable, matched⟩, weight, orbit, floor⟩ := reads pre step .nil rfl
    have grow : ∑ k ∈ Finset.range (epochAt m - epochAt x),
          epochRewardPrice preset (E (epochAt x + k)) (O (epochAt x + k)) T U ≤
        ∑ k ∈ Finset.range (epochAt z - epochAt x),
          epochRewardPrice preset (E (epochAt x + k)) (O (epochAt x + k)) T U :=
      Finset.sum_le_sum_of_subset (Finset.range_subset.mpr (by simp only [epochAt]; omega))
    have blocks : Run.blockRewardCredits S (pre.snoc step) =
        Run.blockRewardCredits S pre + Step.blockRewardCredits S step := rfl
    rw [blocks]
    split at last
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at last
      obtain ⟨added, addedOk, rfl⟩ := last
      simp only [List.map_append, List.sum_append, Finset.sum_add_distrib]
      cases step with
      | block engine signed due ok =>
        have equal : ∑ j ∈ S, (added.map (rewardCredit j)).sum =
            Step.blockRewardCredits S (Step.block engine signed due ok) := by
          rw [sum_rewardCredit_eq]
          simp only [Step.blockRewardCredits, addedOk, Except.toOption, Option.getD_some]
        rw [equal]
        omega
      | slot ok =>
        have zero : Step.blockRewardCredits S (Step.slot ok) = 0 := rfl
        rw [zero, Nat.add_zero]
        rcases slot_events_pq ok forkM addedOk with
          rfl | ⟨cached, post, cachedOk, replayOk, rfl, next⟩
        · simp only [List.map_nil, List.sum_nil, Finset.sum_const_zero, Nat.add_zero]
          omega
        · have wellM := pre.attestingSetsWellFormed lookahead wellFormed
          have priced := epochReplay_rewardCredits_priced_of_matched (checks := checks) forkM
            lookahead cachedOk replayOk wellM indexable matched S weight
            (fun set read => (orbit forkM set read).1) floor positive
            (fun set read => (orbit forkM set read).2)
          have before : epochAt x ≤ epochAt m := xm
          have count : epochAt z - epochAt x = (epochAt m - epochAt x) + 1 := by
            have : epochAt m + 1 = epochAt z := next
            omega
          have top : ∑ k ∈ Finset.range (epochAt z - epochAt x),
                epochRewardPrice preset (E (epochAt x + k)) (O (epochAt x + k)) T U =
              ∑ k ∈ Finset.range (epochAt m - epochAt x),
                  epochRewardPrice preset (E (epochAt x + k)) (O (epochAt x + k)) T U +
                epochRewardPrice preset (E (epochAt m)) (O (epochAt m)) T U := by
            simp only [count, Finset.sum_range_succ, Nat.add_sub_cancel' before]
          omega
    · simp only [pure, Except.pure, Except.ok.injEq] at last
      subst last
      omega

end EthLib.Consensus.DirectSafety
