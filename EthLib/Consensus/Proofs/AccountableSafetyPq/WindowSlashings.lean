module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.RingCeiling
public import EthLib.Consensus.Proofs.AccountableSafetyPq.WindowPaid
public import EthLib.Consensus.Proofs.AccountableSafetyPq.TailChargesPricing
public import EthLib.Consensus.Proofs.AccountableSafetyPq.CoreBalancePricing
public import EthLib.Consensus.Proofs.CoreEntryProgress
public import EthLib.Consensus.Proofs.AccountableSafetyPq.ProposerCreditTight
public import EthLib.Consensus.Proofs.Transition.SetsKeptBlock
public import EthLib.Consensus.Proofs.Transition.RunKept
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

A key slashed in the window still cannot withdraw at its end.

It counts at most its reserve at `x` and its credits.

So consider the whistleblower payments times the quotient less two.

That product is at most the registry, the funded credits and the window's rewards.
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
theorem newlySlashed_mem_unwithdrawn {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    -- The state `x` is at PQ or later.
    (px : .pq ≤ x.fork)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {high : Nat}
    -- The epoch of `y` is at most `high + 1`.
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The window is shorter than the slashings vector.
    (short : high + 1 - (getCurrentEpoch x.state).toNat <
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {a b : ForkedBeaconState preset} (step : Step config checks a b)
    -- The tail contains the step.
    (member : tail.Contains step)
    {i : Nat}
    -- The step slashes the validator at `i`.
    (flip : NewlySlashed (a := a) (b := b) i) :
    -- That validator cannot withdraw yet at `y`.
    i ∈ unwithdrawn y := by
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
  exact ⟨inside, UInt64.lt_iff_toNat_lt.mpr strict⟩

/-- **A key slashed in the window counts at most its reserve at `x` and its credits.**

It is S1 for a key of the registry of `x`, and `NewKeysCredited` for a later one. -/
theorem newlySlashed_effective_le {g x y : ForkedBeaconState preset}
    -- K1: a key created after the window starts counts at most its credits since.
    (newKeys : NewKeysCredited config checks preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `x` is at PQ or later.
    (px : .pq ≤ x.fork)
    {high A : Nat} {events : List (BalanceEvent preset)}
    -- The bound `A` fits 64 bits.
    (fits : A < 2 ^ 64)
    -- The epoch of `y` is at most `high + 1`.
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The balance events of `tail` are `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- `A` bounds the total active balance in every part of the tail before its end.
    (bounded : BoundedBefore tail (UInt64.ofNat A))
    {a b : ForkedBeaconState preset} (step : Step config checks a b)
    -- The tail contains the step.
    (member : tail.Contains step)
    (i : Nat) :
    -- The effective balance at `a` is at most the reserve at `x` and the credits.
    effectiveAt a i ≤ reserveAt x i + credits i events := by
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

Each newly slashed key pays at most its effective balance over the quotient.

That counts its whistleblower and proposer shares together.

That effective balance is at most the key's reserve at `x` and its credits.

The key cannot withdraw at the end of the window.

So consider the payments times the quotient.

That product is at most the registry, the funded credits and the window's rewards and payments. -/
theorem slashings_recurrence {g x y : ForkedBeaconState preset}
    -- K1: a key created after the window starts counts at most its credits since.
    (newKeys : NewKeysCredited config checks preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The whistleblower quotient is at least 3.
    (quotient : 3 ≤ preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `x` is at PQ or later.
    (px : .pq ≤ x.fork)
    {high A : Nat} {events : List (BalanceEvent preset)}
    -- The bound `A` fits 64 bits.
    (fits : A < 2 ^ 64)
    -- The epoch of `y` is at most `high + 1`.
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The balance events of `tail` are `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- `A` bounds the total active balance in every part of the tail before its end.
    (bounded : BoundedBefore tail (UInt64.ofNat A))
    -- The window is shorter than the slashings vector.
    (short : high + 1 - (getCurrentEpoch x.state).toNat <
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    -- The credits of the keys that cannot withdraw yet fit what the window funds and pays.
    (funded : ∑ j ∈ unwithdrawn y, credits j events ≤
      fundedWithin config preset (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) A +
        creditsOf .rewards events + creditsOf .slashings events) :
    -- Whistleblower rewards times `q - 2` fit the registry, the funded credits and the rewards.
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

/-- **A validator active at the previous or the current epoch withdraws after the current epoch.**

It exits at the current epoch or later, and withdraws at least the withdrawal delay later.

An unassigned exit has the far future as its withdrawable epoch, which is after every epoch. -/
theorem withdrawable_after_of_active {m : ForkedBeaconState preset}
    -- No validator of `m` can withdraw before it exits.
    (ordered : ExitsOrdered m.state)
    -- Each assigned exit of `m` is at least the withdrawal delay before the withdrawable epoch.
    (delayed : ∀ (i : Nat) (v : Validator), m.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {i : Nat} {v : Validator}
    -- The validator at `i` in `m` is `v`.
    (found : m.state.validators.data[i]? = some v)
    {epoch : Epoch}
    -- `epoch` is the previous or the current epoch of `m`.
    (recent : epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state)
    -- It exits after `epoch`.
    (exits : epoch.toNat < v.exitEpoch.toNat) :
    -- It can withdraw only after the current epoch of `m`.
    (getCurrentEpoch m.state).toNat < v.withdrawableEpoch.toNat := by
  have previous := getPreviousEpoch_toNat m.state
  have orderedV := UInt64.le_iff_toNat_le.mp (ordered v (Array.mem_of_getElem? found))
  have top := getCurrentEpoch_succ_lt_farFuture twoSlots m.state
  by_cases far : v.exitEpoch = FAR_FUTURE_EPOCH
  · rw [far] at orderedV
    omega
  · have waits := delayed i v found far
    rcases recent with rfl | rfl <;> omega

/-- **An eligible key cannot withdraw yet.**

It is active at the previous epoch, so it exits at the current epoch or later.

It withdraws at least the withdrawal delay after that exit.

Or it is slashed with a withdrawable epoch after the previous epoch. -/
theorem mem_unwithdrawn_of_eligibleWeight {m : ForkedBeaconState preset}
    -- No validator of `m` can withdraw before it exits.
    (ordered : ExitsOrdered m.state)
    -- Each assigned exit of `m` is at least the withdrawal delay before the withdrawable epoch.
    (delayed : ∀ (i : Nat) (v : Validator), m.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {j : Nat}
    -- The validator at `j` has eligible weight at `m`.
    (nonzero : Apriori.Internal.eligibleWeight m.state j ≠ 0) :
    -- That validator cannot withdraw yet at `m`.
    j ∈ unwithdrawn m := by
  have previous := getPreviousEpoch_toNat m.state
  cases found : m.state.validators.data[j]? with
  | none => simp [Apriori.Internal.eligibleWeight, found] at nonzero
  | some v =>
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    simp only [unwithdrawn, Finset.mem_filter, Finset.mem_range, found, Option.any_some,
      decide_eq_true_eq]
    refine ⟨inside, UInt64.lt_iff_toNat_lt.mpr ?_⟩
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
          exact withdrawable_after_of_active ordered delayed delay twoSlots found (.inl rfl)
            (UInt64.lt_iff_toNat_lt.mp active.2)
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
theorem eligibleWeight_le_funded
    -- K1: a key created after the window starts counts at most its credits since.
    (newKeys : NewKeysCredited config checks preset)
    -- K2: keys that cannot withdraw yet are credited at most what the window funds and pays.
    (funded : CreditsFunded config checks preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The Electra cap is at most the Izar cap.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The preset has the seed lookaheads and the set window that the PQ rules need.
    (window : RingWindow preset)
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawability delays of the configuration fit the upgrade to PQ.
    (delays : config.UpgradeDelayFits)
    -- The withdrawability delay is at least one epoch.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g x y : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `x` is at PQ or later.
    (px : .pq ≤ x.fork)
    {high A : Nat} {events : List (BalanceEvent preset)}
    -- The bound `A` fits 64 bits.
    (fits : A < 2 ^ 64)
    -- The epoch of `y` is at most `high + 1`.
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The balance events of `tail` are `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- `A` bounds the total active balance in every part of the tail before its end.
    (bounded : BoundedBefore tail (UInt64.ofNat A))
    {m : ForkedBeaconState preset} (pre : Run config checks x m) (rest : Run config checks m y)
    -- The prefix and the rest make up the tail.
    (split : pre.append rest = tail)
    {before : List (BalanceEvent preset)}
    -- The balance events of the prefix are `before`.
    (beforeOk : pre.balanceEvents high = .ok before) :
    -- The eligible weight at `m` fits the registry of `x`, the funded credits and the payments.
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
  have delayedM := (shared.append pre).exit_withdrawable_delay_all genesis delays
  have matched := (Run.invariant (Genesis.invariant genesis) shared).balancesMatch
  have credited := funded caps raised window bands delays delay twoSlots genesis shared pre px pm
    high A before fits coverM beforeOk boundedPre
  have rewards := creditsOf_le_of_prefix .rewards prefix_
  have slashings := creditsOf_le_of_prefix .slashings prefix_
  have reserves := reserve_sum_le_registry (config := config) px matched (unwithdrawn m)
  calc ∑ j ∈ Finset.range m.state.validators.data.size, Apriori.Internal.eligibleWeight m.state j
      ≤ ∑ j ∈ unwithdrawn m, Apriori.Internal.eligibleWeight m.state j :=
        Finset.sum_le_sum_of_ne_zero fun j _ nonzero =>
          mem_unwithdrawn_of_eligibleWeight orderedM delayedM delay twoSlots nonzero
    _ ≤ ∑ j ∈ unwithdrawn m, (reserveAt x j + credits j before) :=
        Finset.sum_le_sum fun j _ => (eligibleWeight_le_effectiveAt m j).trans (keyBound j)
    _ = ∑ j ∈ unwithdrawn m, reserveAt x j + ∑ j ∈ unwithdrawn m, credits j before :=
        Finset.sum_add_distrib
    _ ≤ _ := by omega

/-! ## The orbit stake at each prefix -/

/-- **An orbit member of the previous or the current epoch cannot withdraw yet.**

It is active at its epoch, so it exits at the current epoch or later.

It withdraws at least the withdrawal delay after that exit. -/
theorem orbitPositions_subset_unwithdrawn {m : ForkedBeaconState preset}
    -- The attesting sets of `m` are well formed.
    (wellFormed : AttestingSetsWellFormed m.state)
    -- No validator of `m` can withdraw before it exits.
    (ordered : ExitsOrdered m.state)
    -- Each assigned exit of `m` is at least the withdrawal delay before the withdrawable epoch.
    (delayed : ∀ (i : Nat) (v : Validator), m.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The state `m` is at PQ or later.
    (pm : .pq ≤ m.fork)
    {epoch : Epoch}
    -- `epoch` is the previous or the current epoch of `m`.
    (recent : epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) :
    -- No member of the orbit of `epoch` can withdraw yet at `m`.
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
    simp only [unwithdrawn, Finset.mem_filter, Finset.mem_range, found, Option.any_some,
      decide_eq_true_eq]
    exact ⟨inside, UInt64.lt_iff_toNat_lt.mpr (withdrawable_after_of_active ordered delayed delay
      twoSlots found recent (UInt64.lt_iff_toNat_lt.mp active.2))⟩

/-- **O. The orbit stake at a prefix is at most its seat price and the window's credits.**

`OrbitKeys` prices each seat and bounds its member by the price and its credits.

An orbit member cannot withdraw yet, so `CreditsFunded` at the prefix bounds those credits.

The price splits the orbits that `x` holds from the later ones, by the epoch. -/
theorem orbitEffective_le_price
    -- K2: keys that cannot withdraw yet are credited at most what the window funds and pays.
    (funded : CreditsFunded config checks preset)
    -- K3: an orbit member counts at most the price of its seat and its credits.
    (orbitKeys : OrbitKeys config checks preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The Electra cap is at most the Izar cap.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The preset has the seed lookaheads and the set window that the PQ rules need.
    (window : RingWindow preset)
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawability delays of the configuration fit the upgrade to PQ.
    (delays : config.UpgradeDelayFits)
    -- The withdrawability delay is at least one epoch.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The longest seed lookahead exceeds the shortest one.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {g x y : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `x` is at PQ or later.
    (px : .pq ≤ x.fork)
    -- The state `y` is at PQ or later.
    (py : .pq ≤ y.fork)
    {high A : Nat} {events : List (BalanceEvent preset)}
    -- The bound `A` fits 64 bits.
    (fits : A < 2 ^ 64)
    -- The epoch of `y` is at most `high + 1`.
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The balance events of `tail` are `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- `A` bounds the total active balance in every part of the tail before its end.
    (bounded : BoundedBefore tail (UInt64.ofNat A))
    {m : ForkedBeaconState preset} (pre : Run config checks x m) (rest : Run config checks m y)
    -- The prefix and the rest make up the tail.
    (split : pre.append rest = tail)
    -- The state `m` is at PQ or later.
    (pm : .pq ≤ m.fork)
    {before : List (BalanceEvent preset)}
    -- The balance events of the prefix are `before`.
    (beforeOk : pre.balanceEvents high = .ok before)
    (epoch : Epoch)
    -- `epoch` is the previous or the current epoch of `m`.
    (recent : epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) :
    -- The orbit counts at most the price of its seats, the funded credits and the payments.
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
  have delayedM := (shared.append pre).exit_withdrawable_delay_all genesis delays
  have wellFormed : AttestingSetsWellFormed m.state :=
    (shared.append pre).attestingSetsWellFormed lookahead
      (.of_lt (by rw [genesis.phase0]; decide) _)
  have members := Finset.sum_le_sum_of_subset (f := fun j => credits j before)
    (orbitPositions_subset_unwithdrawn wellFormed orderedM delayedM delay twoSlots pm recent)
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
theorem Run.rewardCredits_le_epochs {x y : ForkedBeaconState preset} (run : Run config checks x y)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    -- The longest seed lookahead exceeds the shortest one.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    -- The balance events of `run` are `events`.
    (replayed : run.balanceEvents high = .ok events)
    (S : Finset Nat)
    -- The attesting sets of `x` are well formed.
    (wellFormed : AttestingSetsWellFormed x.state)
    (E O : Nat → Nat) {T U : Nat}
    -- The floor `T` is positive.
    (positive : 0 < T)
    -- At each step input, `E`, `O` and `U` bound the weights and candidates, and `T` is a floor.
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
    -- The reward credits of `S` fit those of the blocks and one reward price per epoch.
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
      Finset.sum_le_sum_of_subset (Finset.range_mono (by simp only [epochAt]; omega))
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


/-! ## The proposer credits of a block, at any weight per target epoch -/

end EthLib.Consensus.DirectSafety

namespace EthLib.Consensus

open Base Cryptography.Bls Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

open BlockLedger

/-- Two states with the same validators, slot and attesting sets keep attesting reads. -/
theorem readsAttesting_of_same_base {f : Fork} (pq : .pq ≤ f) {s t : BeaconState preset f}
    (validators : t.validators = s.validators) (slot : t.slot = s.slot) (sets : SetsKept s t)
    {base : Epoch → Nat → Nat} (held : BlockCredits.ReadsAttesting s pq base) :
    BlockCredits.ReadsAttesting t pq base := by
  have inRange : AttestingSetsInRange t := by
    apply AttestingSetsInRange.of_kept sets _ held.1
    rw [validators]
  refine ⟨inRange, ?_⟩
  intro index total reward target set recent read listed totalOk rewardOk
  have current : getCurrentEpoch t = getCurrentEpoch s := by
    simp only [getCurrentEpoch, slot]
  have previous : getPreviousEpoch t = getPreviousEpoch s := by
    simp only [getPreviousEpoch, current]
  rw [previous, current] at recent
  have readS : getAttestingSet s pq target = .ok set := by
    rw [← sets.getAttestingSet_eq pq]
    exact read
  have insideS : index.toNat < s.validators.data.size := held.1 pq target set readS index listed
  have totalS : ∃ config : Config, getBaseRewardTotal config s = .ok total := by
    obtain ⟨config, ok⟩ := totalOk
    refine ⟨config, ?_⟩
    rw [← ok]
    unfold getBaseRewardTotal getTotalActiveStake getTotalBalance getCurrentEpoch
    simp only [pq, ↓reduceIte]
    rw [validators, slot]
  have base' : getBaseReward t total index = getBaseReward s total index := by
    unfold getBaseReward getValidator
    rw [validators]
  rw [BlockCredits.attesterRewardAt_congr sets base'] at rewardOk
  exact held.2 index total reward target set recent readS listed totalS rewardOk

open DirectSafety in
/-- **From PQ, a block's attestation events credit `S` at most the flag growth over 448.**

Only the members of the target epoch's attesting set are weighed. -/
theorem attestations_rises_le_flags_base {f : Fork}
    -- The fork is PQ or later.
    (pq : .pq ≤ f)
    {checks : SignatureChecks} (parent : Slot)
    (limits : Attestation preset f → BeaconState preset f → Except TransitionError (Nat × Nat))
    (S : Finset Nat)
    -- Each position of `S` fits 64 bits.
    (fits : ∀ i ∈ S, i < 2 ^ 64)
    (base : Epoch → Nat → Nat) {count : Nat}
    -- The count `count` covers every 64-bit position.
    (big : 2 ^ 64 ≤ count) :
    -- Take a list of attestations that succeeds from `pre` and gives `post`.
    ∀ (atts : List (Attestation preset f)) {pre post : BalanceReplay preset f},
      atts.foldlM (fun pre att => recordBalance .rewards (limits att)
        (processAttestation config checks · parent att) pre) pre = .ok post →
      -- `base` bounds the rewards that the members of each recent attesting set read.
      BlockCredits.ReadsAttesting pre.1 pq base →
      -- The replay appends the events `added`.
      ∃ added, post.2 = pre.2 ++ added ∧
        -- Their credits to `S`, times 448, fit the growth of the recent flag sums.
        (added.map fun e => ∑ i ∈ S, StakeFall.creditAt i e).sum * 448 +
            BlockCredits.recentFlagSumEpoch pre.1 (Nat.le_trans (by decide) pq)
              base count ≤
          BlockCredits.recentFlagSumEpoch post.1 (Nat.le_trans (by decide) pq)
              base count ∧
        -- The validators, the slot and the attesting sets stay the same.
        post.1.validators = pre.1.validators ∧ post.1.slot = pre.1.slot ∧ SetsKept pre.1 post.1
  | [], pre, post, ok, _ => by
    cases ok
    exact ⟨[], by simp, by simp, rfl, rfl, SetsKept.refl _⟩
  | att :: rest, pre, post, ok, reads => by
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, first, tail⟩ := ok
    simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at first
    obtain ⟨⟨credit, debit⟩, -, after, computed, rfl⟩ := first
    have validators := (processAttestation_registry computed).1
    have slot := (frame_processAttestation computed).slot
    have sets := setsKept_processAttestation computed
    have step := attestation_rises_le_flags_attesting pq computed S fits _ big reads.2
    obtain ⟨added, split, flags, validators', slot', sets'⟩ :=
      attestations_rises_le_flags_base pq parent limits S fits base big rest tail
        (readsAttesting_of_same_base pq validators slot sets reads)
    refine ⟨⟨.rewards, ⟨f, pre.1⟩, ⟨f, after⟩, credit, debit⟩ :: added, ?_, ?_,
      validators'.trans validators, slot'.trans slot, sets.trans sets'⟩
    · rw [split]
      simp
    · have head : (∑ i ∈ S, StakeFall.creditAt i
          (⟨.rewards, ⟨f, pre.1⟩, ⟨f, after⟩, credit, debit⟩ : BalanceEvent preset)) =
          ∑ i ∈ S, (actualBalanceAt ⟨f, after⟩ i - actualBalanceAt ⟨f, pre.1⟩ i) := rfl
      simp only [List.map_cons, List.sum_cons]
      rw [head, Nat.add_mul]
      generalize ∑ i ∈ S, (actualBalanceAt ⟨f, after⟩ i - actualBalanceAt ⟨f, pre.1⟩ i) = A
        at step ⊢
      generalize (added.map fun e => ∑ i ∈ S, StakeFall.creditAt i e).sum = B at flags ⊢
      generalize BlockCredits.recentFlagSumEpoch pre.1 (Nat.le_trans (by decide) pq)
        base count = R0 at step ⊢
      generalize BlockCredits.recentFlagSumEpoch after (Nat.le_trans (by decide) pq)
        base count = R1 at step flags
      generalize BlockCredits.recentFlagSumEpoch post.1 (Nat.le_trans (by decide) pq)
        base count = R2 at flags ⊢
      calc A * 448 + B * 448 + R0 = B * 448 + (A * 448 + R0) := by ring
        _ ≤ B * 448 + R1 := Nat.add_le_add_left step _
        _ ≤ R2 := flags

open DirectSafety in
set_option maxHeartbeats 1000000 in
/-- **From PQ, a block's reward events credit `S` at most the growth of the flags over 448.**

Only the members of the target epoch's attesting set are weighed. -/
theorem block_rewards_le_flags_base {f : Fork}
    -- The fork is PQ or later.
    (pq : .pq ≤ f)
    {checks : SignatureChecks}
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ f)
    (engine : ExecutionEngine preset f) {s : BeaconState preset f} (block : BeaconBlock preset f)
    {post : BalanceReplay preset f}
    -- The block succeeds, and its replay gives `post`.
    (ok : gloasBlockBalanceReplay (config := config) (checks := checks) gloas engine s block =
      .ok post)
    (S : Finset Nat)
    -- Each position of `S` fits 64 bits.
    (fits : ∀ i ∈ S, i < 2 ^ 64)
    (base : Epoch → Nat → Nat) {count : Nat}
    -- The count `count` covers every 64-bit position.
    (big : 2 ^ 64 ≤ count)
    -- `base` bounds the rewards that the members of each recent attesting set read at `s`.
    (reads : BlockCredits.ReadsAttesting s pq
      base)
    -- The participation lists of `s` have one entry for each validator.
    (sized : ParticipationMatches s) :
    -- The reward credits of the block to `S`, times 448, fit the growth of the recent flag sums.
    ((post.2.filter fun e => decide (e.source = .rewards)).map
        fun e => ∑ i ∈ S, StakeFall.creditAt i e).sum * 448 +
        BlockCredits.recentFlagSumEpoch s (Nat.le_trans (by decide) pq)
          base count ≤
      BlockCredits.recentFlagSumEpoch post.1 (Nat.le_trans (by decide) pq)
        base count := by
  have altair : .altair ≤ f := Nat.le_trans (by decide) pq
  have bellatrix : .bellatrix ≤ f := Nat.le_trans (by decide) gloas
  simp only [gloasBlockBalanceReplay, bind_ok_iff] at ok
  obtain ⟨paid, paidOk, headed, headedOk, executed, executedOk, randao, randaoOk, voted,
    votedOk, proposed, proposedOk, attested, attestedOk, rewarded, rewardedOk, rest⟩ := ok
  have notEarly : ¬ f < .izar := fun izar => Nat.not_lt_of_le pq (Nat.lt_trans izar (by decide))
  simp only [notEarly, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at rest
  subst rest
  have parent := parentBalanceReplay_parent paidOk
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at headedOk randaoOk
  obtain ⟨headedState, headerOk, rfl⟩ := headedOk
  obtain ⟨randaoState, revealOk, rfl⟩ := randaoOk
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at executedOk
  obtain ⟨⟨wCredit, wDebit⟩, -, executedState, executionOk, rfl⟩ := executedOk
  have notHeze : ¬ f < .hegota := Nat.not_lt_of_le (Nat.le_trans (by decide) pq)
  simp only [notHeze, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at votedOk
  subst votedOk
  have started : OperationsInput config checks engine s block randaoState :=
    ⟨paid.1, headedState, executedState, randaoState,
      by simp only [gloas, ↓reduceDIte]; exact parent, headerOk,
      by simp only [bellatrix, ↓reduceDIte]; exact executionOk, revealOk,
      by simp only [notHeze, ↓reduceDIte, pure, Except.pure]⟩
  have readsV := (BlockCredits.steady_operationsInput started).readsAttesting
    (setsKept_operationsInput started) reads
  have flagsV : BlockCredits.FlagKeeps s randaoState :=
    BlockCredits.FlagKeeps.of_flags (frame_operationsInput started).toFrame.registryGrows
      (flags_operationsInput started)
  let KF := fun a b : BeaconState preset f => BlockCredits.Kept a b ∧ BlockCredits.FlagKeeps a b
  have keptProposed := recordFold_rel .slashings _ _ KF
    (fun a => ⟨BlockCredits.Kept.refl a, BlockCredits.FlagKeeps.refl a⟩)
    (fun one two => ⟨one.1.trans two.1, one.2.trans two.2⟩)
    (fun _ _ _ computed => ⟨BlockCredits.kept_processProposerSlashing computed, by
      obtain ⟨_, _, _, _, _, credited⟩ := BlockCredits.credited_processProposerSlashing computed
      exact credited.grow⟩) _ proposedOk
  have keptAttested := recordFold_rel .slashings _ _ KF
    (fun a => ⟨BlockCredits.Kept.refl a, BlockCredits.FlagKeeps.refl a⟩)
    (fun one two => ⟨one.1.trans two.1, one.2.trans two.2⟩)
    (fun _ _ _ computed => ⟨BlockCredits.kept_processAttesterSlashing computed, by
      obtain ⟨_, _, _, _, _, credited⟩ := BlockCredits.credited_processAttesterSlashing computed
      exact credited.grow⟩) _ attestedOk
  obtain ⟨⟨keptP, flagsP⟩, addedP, splitP, sourcesP⟩ := keptProposed
  obtain ⟨⟨keptA, flagsA⟩, addedA, splitA, sourcesA⟩ := keptAttested
  have readsA := keptA.readsAttesting (keptP.readsAttesting readsV)
  obtain ⟨addedR, splitR, paidFlags, -, -, -⟩ :=
    attestations_rises_le_flags_base pq _ _ S fits base big _ rewardedOk readsA
  have sameEpoch : getCurrentEpoch attested.1 = getCurrentEpoch s :=
    keptA.steady.epoch.trans (keptP.steady.epoch.trans
      (BlockCredits.steady_operationsInput started).epoch)
  have grow0 := recentFlagSumEpoch_mono_of_matches ((flagsV.trans flagsP).trans flagsA) sized
    altair base count sameEpoch
  have grow : BlockCredits.recentFlagSumEpoch s (Nat.le_trans (by decide) pq)
      base count ≤
      BlockCredits.recentFlagSumEpoch attested.1 (Nat.le_trans (by decide) pq)
        base count := by
    exact grow0
  have quiet : ∀ e ∈ attested.2, e.source ≠ .rewards := by
    intro e member
    rw [splitA, splitP] at member
    simp only [List.mem_append] at member
    rcases member with ((parentEv | withdrawal) | slashing) | slashing
    · rcases parentBalanceReplay_sources paidOk e parentEv with none | excess
      · cases none
      · rw [excess]; decide
    · simp only [List.mem_singleton] at withdrawal
      subst withdrawal
      simp
    · rw [sourcesP e slashing]; decide
    · rw [sourcesA e slashing]; decide
  have none : attested.2.filter (fun e => decide (e.source = .rewards)) = [] :=
    List.filter_eq_nil_iff.mpr fun e member => by simpa using quiet e member
  rw [splitR, List.filter_append, none, List.nil_append]
  have sub := sum_filter_le addedR (fun e => decide (e.source = .rewards))
    (fun e => ∑ i ∈ S, StakeFall.creditAt i e)
  generalize ((addedR.filter fun e => decide (e.source = .rewards)).map
    fun e => ∑ i ∈ S, StakeFall.creditAt i e).sum = A at sub paidFlags
  generalize (addedR.map fun e => ∑ i ∈ S, StakeFall.creditAt i e).sum = B at sub paidFlags
  generalize BlockCredits.recentFlagSumEpoch s (Nat.le_trans (by decide) pq)
    base count = R0 at grow paidFlags
  generalize BlockCredits.recentFlagSumEpoch attested.1 (Nat.le_trans (by decide) pq)
    base count = R1 at grow paidFlags
  generalize BlockCredits.recentFlagSumEpoch rewarded.1 (Nat.le_trans (by decide) pq)
    base count = R2 at paidFlags ⊢
  calc A * 448 + R0 ≤ B * 448 + R1 := Nat.add_le_add (Nat.mul_le_mul_right _ sub) grow
    _ ≤ R2 := paidFlags


/-- From PQ, an attestation raises no balance past the 64-bit positions.

It raises only the proposer's balance, and a proposer is a 64-bit index. -/
theorem processAttestation_balance_high {f : Fork} (pq : .pq ≤ f) {checks : SignatureChecks}
    {s t : BeaconState preset f} {att : Attestation preset f} {parent : Slot}
    (ok : processAttestation config checks s parent att = .ok t) {i : Nat} (high : 2 ^ 64 ≤ i) :
    actualBalanceAt ⟨f, t⟩ i = actualBalanceAt ⟨f, s⟩ i := by
  have altair : .altair ≤ f := Nat.le_trans (by decide) pq
  rw [processAttestation_of_altair altair] at ok
  obtain ⟨updated, proposer, reward, raised, raisedOk, written⟩ :=
    processAttestationAltair_writes ok
  have one := actualBalanceAt_increaseBalance raisedOk i
  have apart : proposer.toNat ≠ i := by
    have := proposer.toNat_lt
    omega
  simp only [apart, ↓reduceIte, Nat.add_zero] at one
  have kept : (setEpochParticipation s (att.data.target.epoch == getCurrentEpoch s)
      updated).balances = s.balances := by
    unfold setEpochParticipation
    split <;> rfl
  have balances : t.balances = raised.balances := by rw [written]
  simp only [actualBalanceAt] at one ⊢
  rw [kept] at one
  rw [balances]
  exact one

open DirectSafety in
/-- **From PQ, a block's reward events credit no position past the 64-bit ones.**

They are its attestations' proposer rewards. -/
theorem block_rewardEvents_high {f : Fork} (pq : .pq ≤ f) {checks : SignatureChecks}
    (gloas : .glamsterdam ≤ f) (engine : ExecutionEngine preset f) {s : BeaconState preset f}
    (block : BeaconBlock preset f) {post : BalanceReplay preset f}
    (ok : gloasBlockBalanceReplay (config := config) (checks := checks) gloas engine s block =
      .ok post) :
    ∀ e ∈ post.2, e.source = .rewards → ∀ i, 2 ^ 64 ≤ i → StakeFall.creditAt i e = 0 := by
  simp only [gloasBlockBalanceReplay, bind_ok_iff] at ok
  obtain ⟨paid, paidOk, headed, headedOk, executed, executedOk, randao, randaoOk, voted,
    votedOk, proposed, proposedOk, attested, attestedOk, rewarded, rewardedOk, rest⟩ := ok
  have notEarly : ¬ f < .izar := fun izar => Nat.not_lt_of_le pq (Nat.lt_trans izar (by decide))
  simp only [notEarly, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at rest
  subst rest
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at headedOk randaoOk
  obtain ⟨headedState, headerOk, rfl⟩ := headedOk
  obtain ⟨randaoState, revealOk, rfl⟩ := randaoOk
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at executedOk
  obtain ⟨⟨wCredit, wDebit⟩, -, executedState, executionOk, rfl⟩ := executedOk
  have notHeze : ¬ f < .hegota := Nat.not_lt_of_le (Nat.le_trans (by decide) pq)
  simp only [notHeze, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at votedOk
  subst votedOk
  obtain ⟨-, addedP, splitP, sourcesP⟩ := recordFold_rel .slashings _ _ (fun _ _ => True)
    (fun _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial) _ proposedOk
  obtain ⟨-, addedA, splitA, sourcesA⟩ := recordFold_rel .slashings _ _ (fun _ _ => True)
    (fun _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial) _ attestedOk
  have quiet : ∀ e ∈ attested.2, e.source ≠ .rewards := by
    intro e member
    rw [splitA, splitP] at member
    simp only [List.mem_append] at member
    rcases member with ((parentEv | withdrawal) | slashing) | slashing
    · rcases parentBalanceReplay_sources paidOk e parentEv with none | excess
      · cases none
      · rw [excess]; decide
    · simp only [List.mem_singleton] at withdrawal
      subst withdrawal
      simp
    · rw [sourcesP e slashing]; decide
    · rw [sourcesA e slashing]; decide
  refine foldlM_ok_invariant
    (fun p : BalanceReplay preset f => ∀ e ∈ p.2, e.source = .rewards →
      ∀ i, 2 ^ 64 ≤ i → StakeFall.creditAt i e = 0)
    (fun p att p' prior step => ?_) (fun e member source => absurd source (quiet e member))
    rewardedOk
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨⟨credit, debit⟩, -, after, computed, rfl⟩ := step
  intro e member source i high
  rcases List.mem_append.mp member with old | new
  · exact prior e old source i high
  · obtain rfl := List.mem_singleton.mp new
    simp only [StakeFall.creditAt]
    rw [processAttestation_balance_high pq computed high]
    exact Nat.sub_self _

/-- A heavier weight weighs a list of flags at least as much. -/
theorem flagSumOf_mono_base {fork : Fork} {low high : Nat → Nat}
    (le : ∀ j, low j ≤ high j) (count : Nat) (participation : EpochParticipation preset fork) :
    flagSumOf low count participation ≤ flagSumOf high count participation := by
  unfold flagSumOf
  refine List.sum_le_sum fun j _ => ?_
  rw [BlockCredits.flagTerm, BlockCredits.flagTerm]
  unfold flagValue
  refine List.sum_le_sum fun flag _ => ?_
  split
  · exact Nat.mul_le_mul_right _ (le j)
  · exact Nat.le_refl _

/-- **From PQ, a slot drops at most the previous list, at a weight that does not fall.**

At an epoch boundary the old current list becomes the previous one, weighed no lighter.

Inside an epoch nothing drops. -/
theorem slot_flagSum_base {z w : ForkedBeaconState preset}
    -- The slot step from `z` succeeds and gives `w`.
    (ok : advanceSlotAcross config checks z = .ok w)
    -- The state `z` is at PQ or later.
    (pq : .pq ≤ z.fork)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (before after : Epoch → Nat → Nat) (count : Nat)
    -- The participation lists of `z` have one entry for each validator.
    (sized : ParticipationMatches z.state)
    -- The first weight of the current epoch is at most the second one's.
    (rot : ∀ j, before (getCurrentEpoch z.state) j ≤ after (getCurrentEpoch z.state) j)
    -- Inside an epoch, that also holds for the previous epoch.
    (stay : epochAt w = epochAt z →
      ∀ j, before (getPreviousEpoch z.state) j ≤ after (getPreviousEpoch z.state) j) :
    -- The flag potential of `z` is at most that of `w` and a drop `d`.
    ∃ d, flagPotential (fun _ => before) z count ≤ flagPotential (fun _ => after) w count + d ∧
      -- The drop is at most the potential of the previous flag list.
      d ≤ previousFlagPotential (fun _ => before) z count ∧
      -- Inside an epoch the drop is zero.
      (epochAt w = epochAt z → d = 0) := by
  obtain ⟨fork, zs⟩ := z
  obtain ⟨after, afterOk, rfl⟩ := advanceSlotAcross_of_pq pq ok
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨run, rfl⟩ := advanceSlot_steps afterOk
  obtain ⟨w, cachedEq⟩ := processSlot_ok run.cachedOk
  have cachedFlags :
      (run.cached.previousEpochParticipation altair = zs.previousEpochParticipation altair) ∧
        run.cached.currentEpochParticipation altair = zs.currentEpochParticipation altair := by
    rw [cachedEq]
    exact ⟨rfl, rfl⟩
  have epochBound : (getCurrentEpoch zs).toNat + 1 < 2 ^ 64 := by
    have hlt := zs.slot.toNat_lt
    have hdiv : (getCurrentEpoch zs).toNat * preset.SLOTS_PER_EPOCH.toNat ≤ zs.slot.toNat := by
      rw [getCurrentEpoch_toNat]
      exact Nat.div_mul_le_self _ _
    have htwo : 2 * (getCurrentEpoch zs).toNat ≤
        (getCurrentEpoch zs).toNat * preset.SLOTS_PER_EPOCH.toNat := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left (getCurrentEpoch zs).toNat twoSlots
    omega
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨last, epochOk⟩ | ⟨inside, same⟩
  · -- The epoch moves the current list to the previous one and empties the current list.
    have sizedC : ParticipationMatches run.cached := by
      intro a
      rw [cachedEq]
      exact sized a
    have nextEpoch : getCurrentEpoch run.result = getCurrentEpoch zs + 1 := by
      have step := nextSlot_epoch_of_boundary (preset := preset) run.next_toNat last
      apply UInt64.toNat_inj.mp
      rw [getCurrentEpoch_toNat, Base.Uint64.toNat_add_of_lt (by simpa using epochBound),
        getCurrentEpoch_toNat]
      exact step
    have addNat : (getCurrentEpoch zs + 1).toNat = (getCurrentEpoch zs).toNat + 1 := by
      rw [Base.Uint64.toNat_add_of_lt (by simpa using epochBound)]
      simp
    have nextDiv : run.next.toNat / preset.SLOTS_PER_EPOCH.toNat =
        zs.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 := by
      have step := congrArg UInt64.toNat nextEpoch
      rw [addNat] at step
      simpa only [getCurrentEpoch_toNat] using step
    have prevEq : getPreviousEpoch run.result = getCurrentEpoch zs := by
      apply UInt64.toNat_inj.mp
      rw [getPreviousEpoch_toNat]
      have positive : getCurrentEpoch run.result ≠ 0 := by
        rw [nextEpoch]
        intro zero
        have z := congrArg UInt64.toNat zero
        rw [addNat] at z
        simp at z
      have prevBound : (getPreviousEpoch run.result).toNat + 1 < 2 ^ 64 := by
        rw [getPreviousEpoch_toNat]
        have current : (getCurrentEpoch run.result).toNat = (getCurrentEpoch zs).toNat + 1 := by
          rw [nextEpoch, addNat]
        omega
      have add := getPreviousEpoch_add_one positive
      have addNat' := congrArg UInt64.toNat add
      rw [Base.Uint64.toNat_add_of_lt prevBound, nextEpoch, addNat] at addNat'
      simp only [getCurrentEpoch_toNat, getPreviousEpoch_toNat, UInt64.toNat_one] at addNat' ⊢
      omega
    -- The new previous list weighs the old current one, at a weight no lighter.
    have rotZ := processEpoch_flagSum_ge altair epochOk sizedC (before (getCurrentEpoch zs)) count
    rw [cachedFlags.2] at rotZ
    have heavier : flagSumOf (before (getCurrentEpoch zs)) count
          (run.epoched.previousEpochParticipation altair) ≤
        flagSumOf (after (getCurrentEpoch zs)) count
          (run.epoched.previousEpochParticipation altair) :=
      flagSumOf_mono_base (fun j => rot j) count _
    refine ⟨previousFlagPotential (fun _ => before) ⟨fork, zs⟩ count, ?_, Nat.le_refl _, ?_⟩
    · simp only [flagPotential, previousFlagPotential, altair, ↓reduceDIte]
      rw [prevEq]
      change _ ≤ (flagSumOf _ count (run.epoched.previousEpochParticipation altair) + _) + _
      omega
    · intro sameEpoch
      exfalso
      have zero : run.next.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
        simpa only [UInt64.toNat_mod, UInt64.toNat_zero] using congrArg UInt64.toNat last
      have dvd : preset.SLOTS_PER_EPOCH.toNat ∣ zs.slot.toNat + 1 := by
        rw [← run.next_toNat]
        exact Nat.dvd_of_mod_eq_zero zero
      have step := sameEpoch
      simp only [epochAt, getCurrentEpoch_toNat, AdvanceSlotRun.result, run.next_toNat,
        Nat.succ_div, dvd, ↓reduceIte] at step
      omega
  · -- Inside an epoch the flags stay, and the weight does not fall.
    have sameEpoch : getCurrentEpoch run.result = getCurrentEpoch zs := by
      have step := nextSlot_epoch_of_inside (preset := preset) run.next_toNat inside
      apply UInt64.toNat_inj.mp
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact step
    have prevFlags : run.result.previousEpochParticipation altair =
        zs.previousEpochParticipation altair := by
      change run.epoched.previousEpochParticipation altair = _
      rw [same, cachedEq]
    have currFlags : run.result.currentEpochParticipation altair =
        zs.currentEpochParticipation altair := by
      change run.epoched.currentEpochParticipation altair = _
      rw [same, cachedEq]
    have prevSame : getPreviousEpoch run.result = getPreviousEpoch zs := by
      unfold getPreviousEpoch
      rw [sameEpoch]
    refine ⟨0, ?_, Nat.zero_le _, fun _ => rfl⟩
    simp only [flagPotential, altair, ↓reduceDIte, Nat.add_zero]
    change _ ≤ flagSumOf _ _ (run.result.previousEpochParticipation altair) +
      flagSumOf _ _ (run.result.currentEpochParticipation altair)
    rw [prevSame, sameEpoch, prevFlags, currFlags]
    have epochs : epochAt (⟨fork, run.result⟩ : ForkedBeaconState preset) =
        epochAt (⟨fork, zs⟩ : ForkedBeaconState preset) := by
      simp only [epochAt, sameEpoch]
    exact Nat.add_le_add (flagSumOf_mono_base (fun j => stay epochs j) _ _)
      (flagSumOf_mono_base (fun j => rot j) _ _)


/-- The weight of a position of an attesting set.

It is `coreB` for a member, and `U - 1` times `orbB` more for an orbit member. -/
def ringWeight (U : Nat) (coreB orbB : Nat → Nat) (set : AttestingSet preset) (j : Nat) : Nat :=
  (if j ∈ set.members.map (·.toNat) then coreB j else 0) +
    (if j ∈ set.orbit.data.toList.map (·.toNat) then (U - 1) * orbB j else 0)

/-- The ring weight of an epoch's attesting set at a state, and zero where no set is read. -/
def ringBase (U : Nat) (coreB : Nat → Nat) (orbB : Epoch → Nat → Nat) {fork : Fork}
    (s : BeaconState preset fork) (epoch : Epoch) (j : Nat) : Nat :=
  if pq : .pq ≤ fork then
    match getAttestingSet s pq epoch with
    | .ok set => ringWeight U coreB (orbB epoch) set j
    | .error _ => 0
  else 0

/-- **The ring weight bounds the rewards read at the members of a recent attesting set.**

A member reads the base reward of its effective balance, which `coreB` bounds.

An orbit member reads that reward scaled by candidates over seats, at most `U` times.

The first time is in `coreB`, and the other `U - 1` times are in `orbB`. -/
theorem reads_ring {fork : Fork}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    {s : BeaconState preset fork} {T U : Nat}
    -- The floor `T` is positive.
    (positive : 0 < T)
    (coreB : Nat → Nat) (orbB : Epoch → Nat → Nat)
    -- The base reward total of `s` is at least `T`.
    (floor : ∀ (config : Config) total, getBaseRewardTotal config s = .ok total →
      T ≤ total.toNat)
    -- A recent set with a nonempty orbit has at most `U` candidates per seat.
    (uplift : ∀ epoch set, (epoch = getPreviousEpoch s ∨ epoch = getCurrentEpoch s) →
      getAttestingSet s pq epoch = .ok set →
        0 < set.orbit.data.size →
          set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    -- `coreB` bounds the base reward of each validator at the floor `T`.
    (coreLe : ∀ (index : ValidatorIndex) v, s.validators.data[index.toNat]? = some v →
      balanceRewardAt preset T v.effectiveBalance.toNat ≤ coreB index.toNat)
    -- `orbB` bounds the base reward of each orbit member of a recent set at the floor `T`.
    (orbLe : ∀ epoch set, (epoch = getPreviousEpoch s ∨ epoch = getCurrentEpoch s) →
      getAttestingSet s pq epoch = .ok set →
        ∀ index ∈ set.orbit.data.toList, ∀ v, s.validators.data[index.toNat]? = some v →
          balanceRewardAt preset T v.effectiveBalance.toNat ≤ orbB epoch index.toNat) :
    -- The ring weight bounds the rewards that members of the recent attesting sets read at `s`.
    BlockCredits.ReadsMembers s pq (ringBase U coreB orbB s) := by
  intro index total reward target set recent read listed totalOk rewardOk
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have baseW : ringBase U coreB orbB s target index.toNat =
      ringWeight U coreB (orbB target) set index.toNat := by
    simp only [ringBase, dite_eq_left pq, read]
  rw [baseW]
  have inMembers : index.toNat ∈ set.members.map (·.toNat) := List.mem_map.mpr ⟨index, listed, rfl⟩
  obtain ⟨config, totalOk⟩ := totalOk
  simp only [attesterRewardAt, pq, ↓reduceDIte] at rewardOk
  unfold getAttesterBaseReward at rewardOk
  obtain ⟨baseReward, baseOk, rewardOk⟩ := bind_ok_iff.mp rewardOk
  obtain ⟨set', setOk, rewardOk⟩ := bind_ok_iff.mp rewardOk
  have sameSet : set' = set := by
    rw [read] at setOk
    exact (Except.ok.inj setOk).symm
  rw [sameSet] at rewardOk
  obtain ⟨v, per, found, perOk, baseValue⟩ := getBaseReward_eq_mul_of_altair altair baseOk
  have baseLe : baseReward.toNat ≤ balanceRewardAt preset T v.effectiveBalance.toNat := by
    rw [baseValue, balanceRewardAt]
    exact Nat.mul_le_mul (Nat.le_refl _)
      (perIncrement_le_floor positive (floor config total totalOk) perOk)
  have core := coreLe index v found
  split at rewardOk
  · simp only [pure, Except.pure, Except.ok.injEq] at rewardOk
    subst rewardOk
    simp only [ringWeight, inMembers, ↓reduceIte]
    omega
  · rename_i member
    have inOrbit : index ∈ set.orbit.data.toList := by simpa using member
    have inMap : index.toNat ∈ set.orbit.data.toList.map (·.toNat) :=
      List.mem_map.mpr ⟨index, inOrbit, rfl⟩
    simp only [ringWeight, inMembers, inMap, ↓reduceIte]
    have orb := orbLe target set recent read index inOrbit v found
    simp only [liftArith, mapError_ok_iff, bind_ok_iff] at rewardOk
    obtain ⟨product, productOk, seats, seatsOk, quotient⟩ := rewardOk
    obtain ⟨-, productValue⟩ := Uint64.mulChecked_ok_iff.mp productOk
    obtain ⟨nonzero, value⟩ := Uint64.divChecked_ok_iff.mp quotient
    obtain ⟨-, seatsValue⟩ := Uint64.ofNatChecked_ok_iff.mp seatsOk
    have seatsPos : 0 < set.orbit.data.size := by
      rcases Nat.eq_zero_or_pos set.orbit.data.size with zero | pos
      · exact absurd (UInt64.toNat_inj.mp (by rw [seatsValue, zero]; rfl)) nonzero
      · exact pos
    have count := uplift target set recent read seatsPos
    rw [value, productValue, seatsValue]
    have scaled : baseReward.toNat * U ≤
        coreB index.toNat + (U - 1) * orbB target index.toNat := by
      calc baseReward.toNat * U ≤ baseReward.toNat * (1 + (U - 1)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = baseReward.toNat + (U - 1) * baseReward.toNat := by ring
        _ ≤ coreB index.toNat + (U - 1) * orbB target index.toNat :=
            Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))
    calc baseReward.toNat * set.orbitCandidateCount.toNat / set.orbit.data.size
        ≤ baseReward.toNat * (U * set.orbit.data.size) / set.orbit.data.size :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ count)
      _ = baseReward.toNat * U := by
          rw [← Nat.mul_assoc, Nat.mul_div_cancel _ seatsPos]
      _ ≤ _ := scaled


/-- A heavier ring weight weighs each position at least as much. -/
theorem ringWeight_mono {U : Nat} {c c' o o' : Nat → Nat} (hc : ∀ j, c j ≤ c' j)
    (ho : ∀ j, o j ≤ o' j) (set : AttestingSet preset) (j : Nat) :
    ringWeight U c o set j ≤ ringWeight U c' o' set j := by
  unfold ringWeight
  refine Nat.add_le_add ?_ ?_
  · split
    · exact hc j
    · exact Nat.le_refl _
  · split
    · exact Nat.mul_le_mul_left _ (ho j)
    · exact Nat.le_refl _

/-- Two states that read the same set for an epoch weigh it the same, up to heavier weights. -/
theorem ringBase_le_of_set {fork : Fork} {s t : BeaconState preset fork} {e : Epoch}
    (same : ∀ pq : .pq ≤ fork, getAttestingSet t pq e = getAttestingSet s pq e)
    {U : Nat} {c c' : Nat → Nat} {o o' : Epoch → Nat → Nat} (hc : ∀ j, c j ≤ c' j)
    (ho : ∀ j, o e j ≤ o' e j) (j : Nat) :
    ringBase U c o s e j ≤ ringBase U c' o' t e j := by
  unfold ringBase
  by_cases pq : .pq ≤ fork
  · simp only [pq, ↓reduceDIte]
    rw [same pq]
    cases getAttestingSet s pq e with
    | error => exact Nat.le_refl _
    | ok set => exact ringWeight_mono hc ho set j
  · simp only [pq, ↓reduceDIte]
    exact Nat.le_refl _

open DirectSafety in
/-- **From PQ, a block's proposer credits, times 448, are paid by its flags at the ring weight.**

The weight after the block may be heavier, since the credits it reads only grow. -/
theorem block_ring_step {checks : SignatureChecks} (S : Finset Nat)
    -- Each position of `S` fits 64 bits.
    (fits : ∀ i ∈ S, i < 2 ^ 64)
    {count : Nat}
    -- The count `count` covers every 64-bit position.
    (big : 2 ^ 64 ≤ count)
    {U : Nat} {c c' : Nat → Nat} {o o' : Epoch → Nat → Nat}
    -- The core weight grows from `c` to `c'`.
    (hc : ∀ j, c j ≤ c' j)
    -- The orbit weight grows from `o` to `o'`.
    (ho : ∀ e j, o e j ≤ o' e j)
    {f : Fork} {s t : BeaconState preset f} {engine : ExecutionEngine preset f}
    {signed : SignedBeaconBlock preset f}
    -- No upgrade is due at `s`.
    {due : upgradeDue config ⟨f, s⟩ = false}
    -- The signed block succeeds at `s` and gives `t`.
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    -- The fork is PQ or later.
    (pqF : .pq ≤ f)
    -- The ring weight bounds the rewards that members of each recent attesting set read at `s`.
    (reads : BlockCredits.ReadsAttesting s pqF (ringBase U c o s))
    -- The participation lists of `s` have one entry for each validator.
    (sized : ParticipationMatches s) :
    -- The reward credits of the block, times 448, fit the growth of the ring potential.
    Step.blockRewardCredits S (Step.block engine signed due ok) * 448 +
        flagPotential (fun m => ringBase U c o m.state) ⟨f, s⟩ count ≤
      flagPotential (fun m => ringBase U c' o' m.state) ⟨f, t⟩ count := by
  have gloas : .glamsterdam ≤ f := Nat.le_trans (by decide) pqF
  have altair : .altair ≤ f := Nat.le_trans (by decide) pqF
  obtain ⟨events, replayed⟩ := (Step.block engine signed due ok).balanceEvents_ok_any_fork
  have replay := Step.balanceEvents_block_gloas gloas replayed
  have credit : Step.blockRewardCredits S (Step.block engine signed due ok) =
      (((events.filter fun e => decide (e.source = .rewards)).map
        fun e => ∑ i ∈ S, StakeFall.creditAt i e).sum) := by
    simp only [Step.blockRewardCredits, replayed, Except.toOption, Option.getD_some]
  have main := block_rewards_le_flags_base pqF gloas engine signed.message replay S fits
    (ringBase U c o s) big reads sized
  have sets : SetsKept s t := by
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    exact setsKept_processBlock run.processedOk
  have up : BlockCredits.recentFlagSumEpoch t altair (ringBase U c o s) count ≤
      BlockCredits.recentFlagSumEpoch t altair (ringBase U c' o' t) count := by
    unfold BlockCredits.recentFlagSumEpoch
    exact Nat.add_le_add
      (flagSumOf_mono_base (fun j =>
        ringBase_le_of_set (fun pq => sets.getAttestingSet_eq pq _) hc (ho _) j) _ _)
      (flagSumOf_mono_base (fun j =>
        ringBase_le_of_set (fun pq => sets.getAttestingSet_eq pq _) hc (ho _) j) _ _)
  rw [credit]
  have total := main.trans up
  simpa only [flagPotential, BlockCredits.recentFlagSumEpoch, dite_eq_left altair] using total

/-- **From PQ, a slot drops at most the previous list at the ring weight.**

The current epoch's set is the same after the slot, since the slot moves at most one epoch.

Inside an epoch every set is kept. -/
theorem slot_ring_step {z w : ForkedBeaconState preset}
    -- The slot step from `z` succeeds and gives `w`.
    (ok : advanceSlotAcross config checks z = .ok w)
    -- The state `z` is at PQ or later.
    (pq : .pq ≤ z.fork)
    -- The preset has the seed lookaheads and the set window that the PQ rules need.
    (window : RingWindow preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {U : Nat} {c c' : Nat → Nat} {o o' : Epoch → Nat → Nat}
    -- The core weight grows from `c` to `c'`.
    (hc : ∀ j, c j ≤ c' j)
    -- The orbit weight grows from `o` to `o'`.
    (ho : ∀ e j, o e j ≤ o' e j)
    (count : Nat)
    -- The participation lists of `z` have one entry for each validator.
    (sized : ParticipationMatches z.state) :
    -- The ring potential of `z` is at most that of `w` and a drop `d`.
    ∃ d, flagPotential (fun m => ringBase U c o m.state) z count ≤
        flagPotential (fun m => ringBase U c' o' m.state) w count + d ∧
      -- The drop is at most the potential of the previous flag list.
      d ≤ previousFlagPotential (fun m => ringBase U c o m.state) z count ∧
      -- Inside an epoch the drop is zero.
      (epochAt w = epochAt z → d = 0) := by
  have succ := (Step.slot ok).chainStep.epoch_le_succ
  obtain ⟨after, afterOk, rfl⟩ := advanceSlotAcross_of_pq pq ok
  have kept := runKept_advanceSlot afterOk
  have apart : RingApart z.state after (getCurrentEpoch z.state) :=
    RingApart.of_window window.lookahead window.three (by omega) succ
  exact slot_flagSum_base ok pq twoSlots (ringBase U c o z.state) (ringBase U c' o' after) count
    sized (fun j => ringBase_le_of_set (fun pq' => kept.attesting pq' _ apart) hc (ho _) j)
    (fun same j => ringBase_le_of_set
      (fun pq' => (kept.sameEpoch (UInt64.toNat_inj.mp same)).1.getAttestingSet_eq pq' _)
      hc (ho _) j)


/-- The base reward at the floor grows with the balance. -/
theorem balanceRewardAt_mono {T b b' : Nat} (le : b ≤ b') :
    balanceRewardAt preset T b ≤ balanceRewardAt preset T b' :=
  Nat.mul_le_mul_right _ (Nat.div_le_div_right le)

/-- The base rewards of some balances are at most the base reward of their sum. -/
theorem sum_balanceRewardAt_le {ι : Type} (M : Finset ι) (b : ι → Nat) (T : Nat) :
    ∑ j ∈ M, balanceRewardAt preset T (b j) ≤ balanceRewardAt preset T (∑ j ∈ M, b j) := by
  unfold balanceRewardAt
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (DirectSafety.Apriori.Internal.sum_div_le M b _)

/-- A list of flags weighs at most the ring weights of its set's members and orbit. -/
theorem flagSumOf_ringWeight_le {fork : Fork} (U : Nat) (c o : Nat → Nat)
    (set : AttestingSet preset) (count : Nat) (p : EpochParticipation preset fork) :
    flagSumOf (ringWeight U c o set) count p ≤
      (∑ j ∈ (set.members.map (·.toNat)).toFinset, c j +
          (U - 1) * ∑ j ∈ (set.orbit.data.toList.map (·.toNat)).toFinset, o j) *
        flagWeightTotal fork := by
  refine (flagSumOf_le _ count p).trans (Nat.mul_le_mul_right _ ?_)
  have finset (g : Nat → Nat) : ((List.range count).map g).sum =
      ∑ j ∈ Finset.range count, g j := by
    simp [Finset.sum, Finset.range, Multiset.range]
  rw [finset]
  have indicator (l : List Nat) (g : Nat → Nat) :
      ∑ j ∈ Finset.range count, (if j ∈ l then g j else 0) ≤ ∑ j ∈ l.toFinset, g j := by
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset fun j member =>
      List.mem_toFinset.mpr (Finset.mem_filter.mp member).2
  unfold ringWeight
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  exact Nat.add_le_add (indicator _ c) (indicator _ (fun j => (U - 1) * o j))

/-- The ring weight of an epoch's set weighs a list at most its members' and orbit's weights. -/
theorem flagSumOf_ringBase_le {fork : Fork}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    (U : Nat) (c : Nat → Nat) (o : Epoch → Nat → Nat) (s : BeaconState preset fork) (epoch : Epoch)
    (count : Nat) (p : EpochParticipation preset fork) {set : AttestingSet preset}
    -- The attesting set that `s` holds for `epoch` is `set`.
    (read : getAttestingSet s pq epoch = .ok set) :
    -- The flag sum fits the core weight of the members and `U - 1` times the orbit weight.
    flagSumOf (ringBase U c o s epoch) count p ≤
      (∑ j ∈ (set.members.map (·.toNat)).toFinset, c j +
          (U - 1) * ∑ j ∈ (set.orbit.data.toList.map (·.toNat)).toFinset, o epoch j) *
        flagWeightTotal fork := by
  have same : ringBase U c o s epoch = ringWeight U c (o epoch) set := by
    funext j
    simp only [ringBase, dite_eq_left pq, read]
  rw [same]
  exact flagSumOf_ringWeight_le U c (o epoch) set count p

end EthLib.Consensus

namespace EthLib.Consensus.DirectSafety

open Base StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## Proposer credits over a run, one drop per epoch crossed -/

/-- **A quantity on the prefixes of a run telescopes, with one drop per epoch crossed.**

Each step pays `q · 448` out of the growth of `Φ`, less a drop `d`.

The drop is zero inside an epoch, and at most `L` of the epoch that a step leaves. -/
theorem Run.telescope_epochs {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (q : (z y : ForkedBeaconState preset) → Step config checks z y → Nat)
    (Φ : ∀ {m : ForkedBeaconState preset}, Run config checks x m → Nat) (L : Nat → Nat)
    -- Each step costs at most the growth of `Φ` and a drop up to `L`, zero inside an epoch.
    (each : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (rest : Run config checks n y),
      (pre.snoc step).append rest = run →
      ∃ d, q m n step * 448 + Φ pre ≤ Φ (pre.snoc step) + d ∧ d ≤ L (epochAt m) ∧
        (epochAt n = epochAt m → d = 0)) :
    -- The steps cost at most the growth of `Φ` and one drop per epoch.
    Run.stepSum q run * 448 + Φ (Run.nil : Run config checks x x) ≤
      Φ run + ∑ k ∈ Finset.range (epochAt y - epochAt x), L (epochAt x + k) := by
  induction run with
  | nil => simp [Run.stepSum]
  | @snoc z w pre step ih =>
    have prior := ih fun pre' step' rest' same =>
      each pre' step' (rest'.snoc step) (by rw [← same]; rfl)
    obtain ⟨d, paid, small, zero⟩ := each pre step .nil rfl
    have xz : epochAt x ≤ epochAt z :=
      UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have zw : epochAt z ≤ epochAt w :=
      UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    have succ : epochAt w ≤ epochAt z + 1 := step.chainStep.epoch_le_succ
    have sumSnoc : Run.stepSum q (pre.snoc step) = Run.stepSum q pre + q z w step := rfl
    rw [sumSnoc]
    by_cases moved : epochAt w = epochAt z
    · rw [zero moved, Nat.add_zero] at paid
      rw [moved]
      calc (Run.stepSum q pre + q z w step) * 448 + Φ (Run.nil : Run config checks x x)
          = (Run.stepSum q pre * 448 + Φ (Run.nil : Run config checks x x)) +
              q z w step * 448 := by rw [Nat.add_mul]; ac_rfl
        _ ≤ (Φ pre + ∑ k ∈ Finset.range (epochAt z - epochAt x), L (epochAt x + k)) +
              q z w step * 448 := Nat.add_le_add_right prior _
        _ = (q z w step * 448 + Φ pre) +
              ∑ k ∈ Finset.range (epochAt z - epochAt x), L (epochAt x + k) := by ac_rfl
        _ ≤ Φ (pre.snoc step) +
              ∑ k ∈ Finset.range (epochAt z - epochAt x), L (epochAt x + k) :=
            Nat.add_le_add_right paid _
    · have next : epochAt w = epochAt z + 1 := by
        have := Nat.lt_of_le_of_ne zw (Ne.symm moved)
        exact Nat.le_antisymm succ this
      have count' : epochAt w - epochAt x = (epochAt z - epochAt x) + 1 := by
        rw [next, Nat.sub_add_comm xz]
      have more : ∑ k ∈ Finset.range (epochAt w - epochAt x), L (epochAt x + k) =
          ∑ k ∈ Finset.range (epochAt z - epochAt x), L (epochAt x + k) + L (epochAt z) := by
        rw [count', Finset.sum_range_succ, Nat.add_sub_cancel' xz]
      rw [more]
      calc (Run.stepSum q pre + q z w step) * 448 + Φ (Run.nil : Run config checks x x)
          = (Run.stepSum q pre * 448 + Φ (Run.nil : Run config checks x x)) +
              q z w step * 448 := by rw [Nat.add_mul]; ac_rfl
        _ ≤ (Φ pre + ∑ k ∈ Finset.range (epochAt z - epochAt x), L (epochAt x + k)) +
              q z w step * 448 := Nat.add_le_add_right prior _
        _ = (q z w step * 448 + Φ pre) +
              ∑ k ∈ Finset.range (epochAt z - epochAt x), L (epochAt x + k) := by ac_rfl
        _ ≤ (Φ (pre.snoc step) + d) +
              ∑ k ∈ Finset.range (epochAt z - epochAt x), L (epochAt x + k) :=
            Nat.add_le_add_right paid _
        _ ≤ (Φ (pre.snoc step) + L (epochAt z)) +
              ∑ k ∈ Finset.range (epochAt z - epochAt x), L (epochAt x + k) :=
            Nat.add_le_add_right (Nat.add_le_add_left small _) _
        _ = Φ (pre.snoc step) + (∑ k ∈ Finset.range (epochAt z - epochAt x),
              L (epochAt x + k) + L (epochAt z)) := by ac_rfl

/-- **From PQ, a run's proposer credits, times 448, at a ring weight read from each prefix.**

The weight of a prefix only grows along the run, as the credits it reads do.

At each step's input the weight bounds the attester rewards.

At each step's input the previous list is also at most `L` of its epoch. -/
theorem Run.proposerCredits_le_ring {x y : ForkedBeaconState preset} (run : Run config checks x y)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    -- The preset has the seed lookaheads and the set window that the PQ rules need.
    (window : RingWindow preset)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (S : Finset Nat)
    -- Each position of `S` fits 64 bits.
    (fits : ∀ i ∈ S, i < 2 ^ 64)
    {count : Nat}
    -- The count `count` covers every 64-bit position.
    (big : 2 ^ 64 ≤ count)
    (U : Nat) (cw : ∀ {m : ForkedBeaconState preset}, Run config checks x m → Nat → Nat)
    (ow : ∀ {m : ForkedBeaconState preset}, Run config checks x m → Epoch → Nat → Nat)
    (L : Nat → Nat)
    -- Each step of the run can only raise the weights `cw` and `ow`.
    (grows : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (rest : Run config checks n y),
      (pre.snoc step).append rest = run →
      (∀ j, cw pre j ≤ cw (pre.snoc step) j) ∧ ∀ e j, ow pre e j ≤ ow (pre.snoc step) e j)
    -- At each step input, the weights bound the rewards, and `L` bounds the previous flag list.
    (held : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n) (rest : Run config checks n y),
      (pre.snoc step).append rest = run →
      (∀ pqM : .pq ≤ m.fork, BlockCredits.ReadsAttesting m.state pqM
        (ringBase U (cw pre) (ow pre) m.state)) ∧
      ParticipationMatches m.state ∧
      previousFlagPotential (fun m' => ringBase U (cw pre) (ow pre) m'.state) m count ≤
        L (epochAt m)) :
    -- The block reward credits of `S`, times 448, fit the last potential and one drop per epoch.
    Run.blockRewardCredits S run * 448 +
        flagPotential (fun m' => ringBase U (cw (Run.nil : Run config checks x x))
          (ow (Run.nil : Run config checks x x)) m'.state) x count ≤
      flagPotential (fun m' => ringBase U (cw run) (ow run) m'.state) y count +
        ∑ k ∈ Finset.range (epochAt y - epochAt x), L (epochAt x + k) := by
  refine Run.telescope_epochs run (fun _ _ step => Step.blockRewardCredits S step)
    (fun {m} pre => flagPotential (fun m' => ringBase U (cw pre) (ow pre) m'.state) m count) L ?_
  intro m n pre step rest split
  obtain ⟨hc, ho⟩ := grows pre step rest split
  obtain ⟨reads, sized, bound⟩ := held pre step rest split
  have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
  cases step with
  | @block f s t engine signed due ok =>
    refine ⟨0, ?_, Nat.zero_le _, fun _ => rfl⟩
    rw [Nat.add_zero]
    exact block_ring_step S fits big hc ho pqM (reads pqM) sized
  | slot ok =>
    obtain ⟨d, drop, small, zero⟩ := slot_ring_step ok pqM window twoSlots hc ho count sized
    refine ⟨d, ?_, small.trans bound, zero⟩
    show Step.blockRewardCredits S (Step.slot ok) * 448 + _ ≤ _
    rw [show Step.blockRewardCredits S (Step.slot ok) = 0 from rfl, Nat.zero_mul, Nat.zero_add]
    exact drop

/-! ## The reward credits of a run lie at its 64-bit positions -/

/-- The rewards pass credits no position past the 64-bit ones.

Each reward raises the balance of one validator index. -/
theorem replayRewards_rewardEvents_high {f : Fork} {pass : BeaconState preset f}
    {rewarded : BalanceReplay preset f}
    (ok : replayRewards (config := config) (pass, []) = .ok rewarded) :
    ∀ e ∈ rewarded.2, e.source = .rewards → ∀ i, 2 ^ 64 ≤ i → StakeFall.creditAt i e = 0 := by
  refine replayRewards_induction (config := config)
    (fun p : BalanceReplay preset f => ∀ e ∈ p.2, e.source = .rewards →
      ∀ i, 2 ^ 64 ≤ i → StakeFall.creditAt i e = 0)
    (fun {pre post index reward} prior ok' => ?_)
    (fun {source pre post index penalty} penalty prior ok' => ?_) (by simp) ok
  · simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok'
    obtain ⟨_, _, after, afterOk, rfl⟩ := ok'
    intro e member source i high
    rcases List.mem_append.mp member with old | new
    · exact prior e old source i high
    · obtain rfl := List.mem_singleton.mp new
      simp only [StakeFall.creditAt]
      have apart : index.toNat ≠ i := by
        have := index.toNat_lt
        omega
      rw [actualBalanceAt_increaseBalance (liftAccessor_ok.mp afterOk) i]
      simp [apart]
  · simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok'
    obtain ⟨_, _, after, afterOk, rfl⟩ := ok'
    intro e member source' i high
    rcases List.mem_append.mp member with old | new
    · exact prior e old source' i high
    · obtain rfl := List.mem_singleton.mp new
      rcases penalty with same | same <;> rw [same] at source' <;> cases source'

/-- **From PQ, the reward events of a run credit no position past the 64-bit ones.** -/
theorem Run.rewardEvents_high {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (pq : .pq ≤ x.fork) {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : run.balanceEvents high = .ok events) :
    ∀ e ∈ events, e.source = .rewards → ∀ i, 2 ^ 64 ≤ i → StakeFall.creditAt i e = 0 := by
  induction run generalizing events with
  | nil =>
    cases replayed
    simp
  | @snoc m z pre step ih =>
    have forkM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨earlier, earlierOk, last⟩ := replayed
    have prior := ih earlierOk
    split at last
    swap
    · simp only [pure, Except.pure, Except.ok.injEq] at last
      subst last
      exact prior
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at last
    obtain ⟨added, addedOk, rfl⟩ := last
    have fresh : ∀ e ∈ added, e.source = .rewards → ∀ i, 2 ^ 64 ≤ i →
        StakeFall.creditAt i e = 0 := by
      cases step with
      | @block f s t engine signed due ok =>
        have gloas : .glamsterdam ≤ f := Nat.le_trans (by decide) forkM
        exact block_rewardEvents_high forkM gloas engine signed.message
          (Step.balanceEvents_block_gloas gloas addedOk)
      | slot ok =>
        rcases slot_events_pq ok forkM addedOk with
          rfl | ⟨cached, post, cachedOk, replayOk, rfl, -⟩
        · simp
        · have altair : .altair ≤ m.fork := Nat.le_trans (by decide) forkM
          obtain ⟨just, pass, rewarded, later, -, -, rewardedOk, split, laterSources, -⟩ :=
            Apriori.Internal.epochReplay_events altair (epochBalanceReplay_trace replayOk)
          intro e member source i high
          rw [split] at member
          rcases List.mem_append.mp member with early | late
          · exact replayRewards_rewardEvents_high rewardedOk e early source i high
          · rcases laterSources e late with s | s | s | ⟨_, s⟩ <;> rw [s] at source <;>
              cases source
    intro e member source i high
    rcases List.mem_append.mp member with old | new
    · exact prior e old source i high
    · exact fresh e new source i high

open Apriori.Internal in
/-- **The reward credits of some events are their reward credits at the 64-bit positions.**

It holds when no reward event credits a position past them. -/
theorem creditsOf_rewards_le {events : List (BalanceEvent preset)}
    (high : ∀ e ∈ events, e.source = .rewards → ∀ i, 2 ^ 64 ≤ i →
      StakeFall.creditAt i e = 0) :
    creditsOf .rewards events ≤
      ∑ j ∈ Finset.range (2 ^ 64), (events.map (rewardCredit j)).sum := by
  rw [sum_rewardCredit_eq]
  induction events with
  | nil => simp [creditsOf]
  | cons e rest ih =>
    have tail := ih fun e' member => high e' (.tail _ member)
    simp only [creditsOf, List.map_cons, List.sum_cons, List.filter_cons] at tail ⊢
    by_cases source : e.source = .rewards
    · simp only [source, ↓reduceIte, decide_true, List.map_cons, List.sum_cons]
      refine Nat.add_le_add ?_ tail
      unfold BalanceEvent.credits
      calc ∑ i ∈ Finset.range e.after.state.balances.data.size, StakeFall.creditAt i e
          = ∑ i ∈ (Finset.range e.after.state.balances.data.size).filter (· < 2 ^ 64),
              StakeFall.creditAt i e := by
            refine (Finset.sum_filter_of_ne fun i _ positive => ?_).symm
            exact Nat.lt_of_not_le fun beyond => positive (high e (.head _) source i beyond)
        _ ≤ ∑ i ∈ Finset.range (2 ^ 64), StakeFall.creditAt i e :=
            Finset.sum_le_sum_of_subset fun i member => by
              simp only [Finset.mem_filter, Finset.mem_range] at member ⊢
              exact member.2
    · simp only [source, ↓reduceIte, decide_false, Nat.zero_add]
      exact tail

/-! ## The ring weight of a list, at the funded stake -/

/-- **A member of a recent attesting set cannot withdraw yet.**

It is active at its epoch, so it exits at the current epoch or later.

It withdraws at least the withdrawal delay after that exit. -/
theorem members_subset_unwithdrawn {m : ForkedBeaconState preset}
    -- The attesting sets of `m` are well formed.
    (wellFormed : AttestingSetsWellFormed m.state)
    -- No validator of `m` can withdraw before it exits.
    (ordered : ExitsOrdered m.state)
    -- Each assigned exit of `m` is at least the withdrawal delay before the withdrawable epoch.
    (delayed : ∀ (i : Nat) (v : Validator), m.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The state `m` is at PQ or later.
    (pm : .pq ≤ m.fork)
    {epoch : Epoch}
    -- `epoch` is the previous or the current epoch of `m`.
    (recent : epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state)
    {set : AttestingSet preset}
    -- The attesting set that `m` holds for `epoch` is `set`.
    (read : getAttestingSet m.state pm epoch = .ok set) :
    -- No member of the set can withdraw yet at `m`.
    (set.members.map (·.toNat)).toFinset ⊆ unwithdrawn m := by
  intro j member
  simp only [List.mem_toFinset, List.mem_map] at member
  obtain ⟨i, inMembers, rfl⟩ := member
  have inside := wellFormed.inRange pm epoch set read i inMembers
  obtain ⟨v, found⟩ : ∃ v, m.state.validators.data[i.toNat]? = some v :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  have active := wellFormed.active pm epoch set read i inMembers v found
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
  simp only [unwithdrawn, Finset.mem_filter, Finset.mem_range, found, Option.any_some,
    decide_eq_true_eq]
  exact ⟨inside, UInt64.lt_iff_toNat_lt.mpr (withdrawable_after_of_active ordered delayed delay
    twoSlots found recent (UInt64.lt_iff_toNat_lt.mp active.2))⟩

/-- **The credits of keys that cannot withdraw yet, at a prefix, are funded or paid.**

It is `CreditsFunded` at the prefix, and the credits of the prefix grow to those of the tail. -/
theorem credits_le_funded
    -- K2: keys that cannot withdraw yet are credited at most what the window funds and pays.
    (funded : CreditsFunded config checks preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The Electra cap is at most the Izar cap.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The preset has the seed lookaheads and the set window that the PQ rules need.
    (window : RingWindow preset)
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawability delays of the configuration fit the upgrade to PQ.
    (delays : config.UpgradeDelayFits)
    -- The withdrawability delay is at least one epoch.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g x y : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `x` is at PQ or later.
    (px : .pq ≤ x.fork)
    {high A : Nat} {events : List (BalanceEvent preset)}
    -- The bound `A` fits 64 bits.
    (fits : A < 2 ^ 64)
    -- The epoch of `y` is at most `high + 1`.
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The balance events of `tail` are `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- `A` bounds the total active balance in every part of the tail before its end.
    (bounded : BoundedBefore tail (UInt64.ofNat A))
    {m : ForkedBeaconState preset} (pre : Run config checks x m) (rest : Run config checks m y)
    -- The prefix and the rest make up the tail.
    (split : pre.append rest = tail)
    {before : List (BalanceEvent preset)}
    -- The balance events of the prefix are `before`.
    (beforeOk : pre.balanceEvents high = .ok before)
    {M : Finset Nat}
    -- No validator of `M` can withdraw yet at `m`.
    (sub : M ⊆ unwithdrawn m) :
    -- The credits of `M` up to `m` fit what the window funds and pays.
    ∑ j ∈ M, credits j before ≤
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
  have credited := funded caps raised window bands delays delay twoSlots genesis shared pre px pm
    high A before fits coverM beforeOk boundedPre
  have rewards := creditsOf_le_of_prefix .rewards prefix_
  have slashings := creditsOf_le_of_prefix .slashings prefix_
  have members := Finset.sum_le_sum_of_subset (f := fun j => credits j before) sub
  omega

/-- **A recent flag list at the ring weight, at funded stake.**

The members of the epoch's set cannot withdraw yet, so their stake is at most `Eb`.

The orbit's stake is at most `Ob`. -/
theorem flagSum_ring_le {m : ForkedBeaconState preset}
    -- The state `m` is at PQ or later.
    (pm : .pq ≤ m.fork)
    -- The attesting sets of `m` are well formed.
    (wellFormed : AttestingSetsWellFormed m.state)
    -- No validator of `m` can withdraw before it exits.
    (ordered : ExitsOrdered m.state)
    -- Each assigned exit of `m` is at least the withdrawal delay before the withdrawable epoch.
    (delayed : ∀ (i : Nat) (v : Validator), m.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (U T count : Nat) (bc : Nat → Nat) (bo : Epoch → Nat → Nat) {epoch : Epoch}
    -- `epoch` is the previous or the current epoch of `m`.
    (recent : epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state)
    {Eb Ob : Nat}
    -- The core weight of validators that cannot withdraw yet is at most `Eb`.
    (core : ∀ M, M ⊆ unwithdrawn m → ∑ j ∈ M, bc j ≤ Eb)
    -- The orbit weight of the members of the orbit of `epoch` is at most `Ob`.
    (orb : ∑ j ∈ orbitPositions m pm epoch, bo epoch j ≤ Ob)
    (p : EpochParticipation preset m.fork) :
    -- The flag sum of `epoch` fits the prices of the two weight bounds.
    flagSumOf (ringBase U (fun j => balanceRewardAt preset T (bc j))
        (fun e j => balanceRewardAt preset T (bo e j)) m.state epoch) count p ≤
      (balanceRewardAt preset T Eb + (U - 1) * balanceRewardAt preset T Ob) *
        flagWeightTotal m.fork := by
  cases read : getAttestingSet m.state pm epoch with
  | error e =>
    have zero : ringBase U (fun j => balanceRewardAt preset T (bc j))
        (fun e j => balanceRewardAt preset T (bo e j)) m.state epoch = fun _ => 0 := by
      funext j
      simp only [ringBase, dite_eq_left pm, read]
    rw [zero]
    refine (flagSumOf_le _ count p).trans ?_
    simp
  | ok set =>
    refine (flagSumOf_ringBase_le pm U _ _ m.state epoch count p read).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add ?_ (Nat.mul_le_mul_left _ ?_)))
    · refine (sum_balanceRewardAt_le _ bc T).trans (balanceRewardAt_mono (core _ ?_))
      exact members_subset_unwithdrawn wellFormed ordered delayed delay twoSlots pm recent read
    · refine (sum_balanceRewardAt_le _ (bo epoch) T).trans (balanceRewardAt_mono ?_)
      have same : (set.orbit.data.toList.map (·.toNat)).toFinset = orbitPositions m pm epoch := by
        simp only [orbitPositions, read]
      rw [same]
      exact orb

/-! ## The proposer credits of a window -/

/-- The previous epoch of a state, as the epoch numbered one below its own. -/
theorem previousEpoch_eq_ofNat (m : ForkedBeaconState preset) :
    getPreviousEpoch m.state = UInt64.ofNat (epochAt m - 1) := by
  apply UInt64.toNat_inj.mp
  have small : (getCurrentEpoch m.state).toNat < 2 ^ 64 := (getCurrentEpoch m.state).toNat_lt
  have size : UInt64.size = 2 ^ 64 := rfl
  rw [getPreviousEpoch_toNat, UInt64.toNat_ofNat_of_lt' (by simp only [epochAt]; omega)]

/-- The current epoch of a state, as the epoch one below the next one. -/
theorem currentEpoch_eq_ofNat (m : ForkedBeaconState preset) :
    getCurrentEpoch m.state = UInt64.ofNat (epochAt m + 1 - 1) := by
  rw [Nat.add_sub_cancel]
  exact UInt64.ofNat_toNat.symm

/-- The seat price of the orbit that a state of epoch `e` reads as its previous epoch. -/
noncomputable def ringSeatPrice (config : Config) (preset : Preset) (x : ForkedBeaconState preset)
    (px : .pq ≤ x.fork) (W A e : Nat) : Nat :=
  orbitSeatPrice config preset x px W A (UInt64.ofNat (e - 1))

/-- What one previous list at the ring weight can pay a proposer at epoch `e`, times 448.

The members hold at most the registry and `F`, and the orbit its seat price and `F`. -/
noncomputable def ringDrop (config : Config) (preset : Preset) (x : ForkedBeaconState preset)
    (px : .pq ≤ x.fork) (W A T U F e : Nat) : Nat :=
  (balanceRewardAt preset T ((stakeSeen config x px).registry + F) +
      (U - 1) * balanceRewardAt preset T (ringSeatPrice config preset x px W A e + F)) *
    flagWeightTotal Fork.pq

/-- **At each prefix of a tail, the facts that its reads need.**

A key counts at most its reserve at `x` and its credits, by S1 or by `NewKeysCredited`. -/
theorem prefix_facts
    -- K1: a key created after the window starts counts at most its credits since.
    (newKeys : NewKeysCredited config checks preset)
    {g x y : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `x` is at PQ or later.
    (px : .pq ≤ x.fork)
    {high A : Nat} {events : List (BalanceEvent preset)}
    -- The bound `A` fits 64 bits.
    (fits : A < 2 ^ 64)
    -- The epoch of `y` is at most `high + 1`.
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The balance events of `tail` are `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- `A` bounds the total active balance in every part of the tail before its end.
    (bounded : BoundedBefore tail (UInt64.ofNat A))
    {m : ForkedBeaconState preset} (pre : Run config checks x m) (rest : Run config checks m y)
    -- The prefix and the rest make up the tail.
    (split : pre.append rest = tail)
    {before : List (BalanceEvent preset)}
    -- The balance events of the prefix are `before`.
    (beforeOk : pre.balanceEvents high = .ok before) :
    -- The state `m` is at PQ or later, and its epoch is at most `high + 1`.
    .pq ≤ m.fork ∧ (getCurrentEpoch m.state).toNat ≤ high + 1 ∧
      -- The bound `A` holds in the prefix, and its events are the first events of the tail.
      BoundedBefore pre (UInt64.ofNat A) ∧ before <+: events ∧
      -- Each key counts at most its reserve at `x` and its credits so far.
      ∀ j, effectiveAt m j ≤ reserveAt x j + credits j before := by
  subst split
  have pm : .pq ≤ m.fork := Nat.le_trans px (fork_le_of_chainSteps pre.chainSteps)
  have coverM : (getCurrentEpoch m.state).toNat ≤ high + 1 :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)) cover
  obtain ⟨found, foundOk, prefix_⟩ := Run.balanceEvents_prefix pre rest high events replayed
  rw [Except.ok.inj (foundOk.symm.trans beforeOk)] at prefix_
  have boundedPre : BoundedBefore pre (UInt64.ofNat A) := fun pre' step' rest' same =>
    bounded pre' step' (rest'.append rest) (by rw [Run.append_assoc, same])
  refine ⟨pm, coverM, boundedPre, prefix_, fun j => ?_⟩
  by_cases inside : j < x.state.validators.data.size
  · exact effectiveAt_le_reserveAt_add_credits pre px coverM beforeOk inside
  · have := newKeys genesis shared pre px pm high A before fits coverM beforeOk boundedPre j
      (Nat.le_of_not_lt inside)
    omega

/-- **A recent flag list of a prefix, at the prefix's ring weight, is at most one drop.** -/
theorem prefix_flagSum_le
    -- K2: keys that cannot withdraw yet are credited at most what the window funds and pays.
    (funded : CreditsFunded config checks preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The Electra cap is at most the Izar cap.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The preset has the seed lookaheads and the set window that the PQ rules need.
    (window : RingWindow preset)
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawability delays of the configuration fit the upgrade to PQ.
    (delays : config.UpgradeDelayFits)
    -- The withdrawability delay is at least one epoch.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g x y : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `x` is at PQ or later.
    (px : .pq ≤ x.fork)
    {high A : Nat} {events : List (BalanceEvent preset)}
    -- The bound `A` fits 64 bits.
    (fits : A < 2 ^ 64)
    -- The epoch of `y` is at most `high + 1`.
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The balance events of `tail` are `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- `A` bounds the total active balance in every part of the tail before its end.
    (bounded : BoundedBefore tail (UInt64.ofNat A))
    (ob : Epoch → Nat → Nat) (U T count : Nat) {m : ForkedBeaconState preset}
    (pre : Run config checks x m) (rest : Run config checks m y)
    -- The prefix and the rest make up the tail.
    (split : pre.append rest = tail)
    -- The state `m` is at PQ or later.
    (pm : .pq ≤ m.fork)
    {before : List (BalanceEvent preset)}
    -- The balance events of the prefix are `before`.
    (beforeOk : pre.balanceEvents high = .ok before)
    {epoch : Epoch}
    -- `epoch` is the previous or the current epoch of `m`.
    (recent : epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state)
    {e : Nat}
    -- `epoch` is the epoch before `e`.
    (named : epoch = UInt64.ofNat (e - 1))
    -- The orbit prices of `epoch` sum to at most the price of its seats.
    (prices : ∑ j ∈ orbitPositions m pm epoch, ob epoch j ≤
      orbitSeatPrice config preset x px (high + 1 - (getCurrentEpoch x.state).toNat) A epoch)
    (p : EpochParticipation preset m.fork) :
    -- The flag sum of `epoch` at `m` is at most one drop at `e`.
    flagSumOf (ringBase U (fun j => balanceRewardAt preset T (reserveAt x j + credits j before))
        (fun e j => balanceRewardAt preset T (ob e j + credits j before)) m.state epoch) count p ≤
      ringDrop config preset x px (high + 1 - (getCurrentEpoch x.state).toNat) A T U
        (fundedWithin config preset (stakeSeen config x px)
            (high + 1 - (getCurrentEpoch x.state).toNat) A +
          creditsOf .rewards events + creditsOf .slashings events) e := by
  have ordered := (Run.invariant (Genesis.invariant genesis) (shared.append pre)).exitsOrdered
  have delayedM := (shared.append pre).exit_withdrawable_delay_all genesis delays
  have wellFormed : AttestingSetsWellFormed m.state :=
    (shared.append pre).attestingSetsWellFormed window.seedRoom
      (.of_lt (by rw [genesis.phase0]; decide) _)
  have matched := (Run.invariant (Genesis.invariant genesis) shared).balancesMatch
  have credited := fun {M : Finset Nat} (sub : M ⊆ unwithdrawn m) =>
    credits_le_funded funded caps raised window bands delays delay twoSlots genesis shared tail px
      fits cover replayed bounded pre rest split beforeOk sub
  have weight : flagWeightTotal m.fork = flagWeightTotal Fork.pq := by
    simp [flagWeightTotal, pm]
  have price : orbitSeatPrice config preset x px (high + 1 - (getCurrentEpoch x.state).toNat) A
      epoch =
        ringSeatPrice config preset x px (high + 1 - (getCurrentEpoch x.state).toNat) A e := by
    unfold ringSeatPrice
    rw [named]
  refine (flagSum_ring_le pm wellFormed ordered delayedM delay twoSlots U T count
    (fun j => reserveAt x j + credits j before) (fun e j => ob e j + credits j before) recent
    (Eb := (stakeSeen config x px).registry +
      (fundedWithin config preset (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) A +
        creditsOf .rewards events + creditsOf .slashings events))
    (Ob := ringSeatPrice config preset x px (high + 1 - (getCurrentEpoch x.state).toNat) A e +
      (fundedWithin config preset (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) A +
        creditsOf .rewards events + creditsOf .slashings events))
    (fun M sub => ?_) ?_ p).trans ?_
  · rw [Finset.sum_add_distrib]
    have := reserve_sum_le_registry (config := config) px matched M
    have := credited sub
    omega
  · rw [Finset.sum_add_distrib, ← price]
    have := credited
      (orbitPositions_subset_unwithdrawn wellFormed ordered delayedM delay twoSlots pm recent)
    omega
  · unfold ringDrop
    rw [weight]

/-- **The proposer credits of a window, times 448, are at most one drop per epoch and two more.**

Each epoch crossed drops its previous list, and the end holds two lists.

The weight of a prefix reads the reserves at `x`, the orbit seat prices and the credits so far. -/
theorem Run.proposerCredits_le_window
    -- K1: a key created after the window starts counts at most its credits since.
    (newKeys : NewKeysCredited config checks preset)
    -- K2: keys that cannot withdraw yet are credited at most what the window funds and pays.
    (funded : CreditsFunded config checks preset)
    -- K3: an orbit member counts at most the price of its seat and its credits.
    (orbitKeys : OrbitKeys config checks preset)
    -- S4: each later orbit has a bounded number of candidates per seat.
    (uplifted : SeatsUplifted config checks preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The Electra cap is at most the Izar cap.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The preset has the seed lookaheads and the set window that the PQ rules need.
    (window : RingWindow preset)
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawability delays of the configuration fit the upgrade to PQ.
    (delays : config.UpgradeDelayFits)
    -- The withdrawability delay is at least one epoch.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g x y : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    (shared : Run config checks g x) (tail : Run config checks x y)
    -- The state `x` is at PQ or later.
    (px : .pq ≤ x.fork)
    -- The state `y` is at PQ or later.
    (py : .pq ≤ y.fork)
    {high A : Nat} {events : List (BalanceEvent preset)}
    -- The bound `A` fits 64 bits.
    (fits : A < 2 ^ 64)
    -- The epoch of `y` is at most `high + 1`.
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The balance events of `tail` are `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- `A` bounds the total active balance in every part of the tail before its end.
    (bounded : BoundedBefore tail (UInt64.ofNat A))
    {T : Nat}
    -- The floor `T` is positive.
    (positive : 0 < T)
    -- The total active stake is at least `T` at each state of `tail` before its end.
    (floor : FlooredBefore tail T) :
    -- All block reward credits, times 448, fit a drop at the end, one after it and one per epoch.
    Run.blockRewardCredits (Finset.range (2 ^ 64)) tail * 448 ≤
      ringDrop config preset x px (high + 1 - (getCurrentEpoch x.state).toNat) A T
          (upliftWithin config preset (stakeSeen config x px)
            (high + 1 - (getCurrentEpoch x.state).toNat))
          (fundedWithin config preset (stakeSeen config x px)
              (high + 1 - (getCurrentEpoch x.state).toNat) A +
            creditsOf .rewards events + creditsOf .slashings events) (epochAt y) +
        ringDrop config preset x px (high + 1 - (getCurrentEpoch x.state).toNat) A T
          (upliftWithin config preset (stakeSeen config x px)
            (high + 1 - (getCurrentEpoch x.state).toNat))
          (fundedWithin config preset (stakeSeen config x px)
              (high + 1 - (getCurrentEpoch x.state).toNat) A +
            creditsOf .rewards events + creditsOf .slashings events) (epochAt y + 1) +
        ∑ k ∈ Finset.range (epochAt y - epochAt x),
          ringDrop config preset x px (high + 1 - (getCurrentEpoch x.state).toNat) A T
            (upliftWithin config preset (stakeSeen config x px)
              (high + 1 - (getCurrentEpoch x.state).toNat))
            (fundedWithin config preset (stakeSeen config x px)
                (high + 1 - (getCurrentEpoch x.state).toNat) A +
              creditsOf .rewards events + creditsOf .slashings events) (epochAt x + k) := by
  obtain ⟨ob, priced⟩ := orbitKeys bands genesis shared tail px py high A events fits cover
    replayed bounded
  have main := Run.proposerCredits_le_ring tail px window twoSlots (Finset.range (2 ^ 64))
    (fun _ member => Finset.mem_range.mp member) (count := 2 ^ 64) (le_refl _)
    (upliftWithin config preset (stakeSeen config x px)
      (high + 1 - (getCurrentEpoch x.state).toNat))
    (fun {_} pre j => balanceRewardAt preset T
      (reserveAt x j + credits j ((pre.balanceEvents high).toOption.getD [])))
    (fun {_} pre e j => balanceRewardAt preset T
      (ob e j + credits j ((pre.balanceEvents high).toOption.getD [])))
    (fun e => ringDrop config preset x px (high + 1 - (getCurrentEpoch x.state).toNat) A T
      (upliftWithin config preset (stakeSeen config x px)
        (high + 1 - (getCurrentEpoch x.state).toNat))
      (fundedWithin config preset (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) A +
        creditsOf .rewards events + creditsOf .slashings events) e)
    (fun {m n} pre step rest split => by
      obtain ⟨later, laterOk, -⟩ := Run.balanceEvents_prefix (pre.snoc step) rest high events
        (by rw [split]; exact replayed)
      obtain ⟨earlier, earlierOk, pref⟩ :=
        Run.balanceEvents_prefix pre (Run.nil.snoc step) high later laterOk
      have one : (pre.balanceEvents high).toOption.getD [] = earlier := by
        simp [earlierOk, Except.toOption]
      have two : ((pre.snoc step).balanceEvents high).toOption.getD [] = later := by
        simp [laterOk, Except.toOption]
      rw [one, two]
      exact ⟨fun j => balanceRewardAt_mono (Nat.add_le_add_left (credits_le_of_prefix j pref) _),
        fun _ j => balanceRewardAt_mono (Nat.add_le_add_left (credits_le_of_prefix j pref) _)⟩)
    (fun {m n} pre step rest split => by
      have split' : pre.append ((Run.nil.snoc step).append rest) = tail := by
        rw [← Run.snoc_append_eq]
        exact split
      obtain ⟨before, beforeOk, -⟩ := Run.balanceEvents_prefix pre _ high events
        (by rw [split']; exact replayed)
      obtain ⟨pm, coverM, boundedPre, -, keyBound⟩ := prefix_facts newKeys genesis shared tail px
        fits cover replayed bounded pre _ split' beforeOk
      have hpe : (pre.balanceEvents high).toOption.getD [] = before := by
        simp [beforeOk, Except.toOption]
      rw [hpe]
      have wellFormed : AttestingSetsWellFormed m.state :=
        (shared.append pre).attestingSetsWellFormed window.seedRoom
          (.of_lt (by rw [genesis.phase0]; decide) _)
      have altairM : Fork.altair ≤ m.fork := Nat.le_trans (by decide) pm
      refine ⟨fun pqM => ⟨wellFormed.inRange, reads_ring pqM positive _ _
          (fun _ total ok => floor pre step rest split total ok)
          (fun epoch set _ read _ => uplifted genesis shared pre px pm high A before fits coverM
            beforeOk boundedPre epoch set read)
          (fun index v found => ?_) (fun epoch set recent read index inOrbit v found => ?_)⟩,
        ((shared.append pre).shaped genesis caps (fun _ => raised)).participationMatches, ?_⟩
      · have key := keyBound index.toNat
        simp only [effectiveAt, found, Option.map_some, Option.getD_some] at key
        exact balanceRewardAt_mono key
      · have member : index.toNat ∈ orbitPositions m pm epoch := by
          simp only [orbitPositions, read, List.mem_toFinset, List.mem_map]
          exact ⟨index, inOrbit, rfl⟩
        have key := (priced pre _ split' pm before beforeOk epoch recent).2 index.toNat member
        simp only [effectiveAt, found, Option.map_some, Option.getD_some] at key
        exact balanceRewardAt_mono key
      · simp only [previousFlagPotential, dite_eq_left altairM]
        exact prefix_flagSum_le funded caps raised window bands delays delay twoSlots
          genesis shared tail px fits cover replayed bounded ob _ T (2 ^ 64) pre _ split' pm
          beforeOk (Or.inl rfl) (previousEpoch_eq_ofNat m)
          (priced pre _ split' pm before beforeOk _ (Or.inl rfl)).1 _)
  have hpe : (tail.balanceEvents high).toOption.getD [] = events := by
    simp [replayed, Except.toOption]
  rw [hpe] at main
  have altairY : Fork.altair ≤ y.fork := Nat.le_trans (by decide) py
  have endBound := Nat.add_le_add
    (prefix_flagSum_le funded caps raised window bands delays delay twoSlots genesis
      shared tail px fits cover replayed bounded ob
      (upliftWithin config preset (stakeSeen config x px)
        (high + 1 - (getCurrentEpoch x.state).toNat)) T (2 ^ 64) tail .nil rfl py replayed
      (Or.inl rfl) (previousEpoch_eq_ofNat y)
      (priced tail .nil rfl py events replayed _ (Or.inl rfl)).1
      (y.state.previousEpochParticipation altairY))
    (prefix_flagSum_le funded caps raised window bands delays delay twoSlots genesis
      shared tail px fits cover replayed bounded ob
      (upliftWithin config preset (stakeSeen config x px)
        (high + 1 - (getCurrentEpoch x.state).toNat)) T (2 ^ 64) tail .nil rfl py replayed
      (Or.inr rfl) (currentEpoch_eq_ofNat y)
      (priced tail .nil rfl py events replayed _ (Or.inr rfl)).1
      (y.state.currentEpochParticipation altairY))
  refine (Nat.le_add_right _ _).trans (main.trans (Nat.add_le_add_right ?_ _))
  simp only [flagPotential, dite_eq_left altairY]
  exact endBound

/-! ## The arithmetic of the window's rewards -/

/-- The flag rewards price, times the root it divides by, is at most `7 / 8` of the stake's reward.
-/
theorem flagRewardPrice_mul_root_le (E T : Nat) :
    flagRewardPrice preset E T * T.sqrt ≤ 7 * (preset.BASE_REWARD_FACTOR.toNat * E) / 8 := by
  unfold flagRewardPrice
  have weights : (participationFlagWeight .pq ⟨0, by decide⟩).toNat +
      (participationFlagWeight .pq ⟨1, by decide⟩).toNat +
      (participationFlagWeight .pq ⟨2, by decide⟩).toNat = 56 := by decide
  have denominator : WEIGHT_DENOMINATOR.toNat = 64 := by decide
  rw [weights, denominator]
  have exact : 56 * preset.BASE_REWARD_FACTOR.toNat * E / 64 =
      7 * (preset.BASE_REWARD_FACTOR.toNat * E) / 8 := by
    rw [show 56 * preset.BASE_REWARD_FACTOR.toNat * E =
      8 * (7 * (preset.BASE_REWARD_FACTOR.toNat * E)) by ring,
      show (64 : Nat) = 8 * 8 from rfl, Nat.mul_div_mul_left _ _ (by decide)]
  rw [← exact]
  rcases Nat.eq_zero_or_pos T.sqrt with zero | positive
  · rw [zero, Nat.mul_zero]
    exact Nat.zero_le _
  · refine (Nat.le_div_iff_mul_le (by decide)).mpr ?_
    calc 56 * preset.BASE_REWARD_FACTOR.toNat * E / (64 * T.sqrt) * T.sqrt * 64
        = 56 * preset.BASE_REWARD_FACTOR.toNat * E / (64 * T.sqrt) * (64 * T.sqrt) := by ring
      _ ≤ 56 * preset.BASE_REWARD_FACTOR.toNat * E := Nat.div_mul_le_self _ _

/-- Take the base reward of a balance at the floor, times the root of the floor.

That product is at most the factor times the balance. -/
theorem balanceRewardAt_mul_root_le (T b : Nat) :
    balanceRewardAt preset T b * T.sqrt ≤ preset.BASE_REWARD_FACTOR.toNat * b := by
  unfold balanceRewardAt
  calc b / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat / T.sqrt) *
        T.sqrt
      = b / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
          (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat / T.sqrt *
            T.sqrt) := Nat.mul_assoc _ _ _
    _ ≤ b / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
          (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat) :=
        Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = b / preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
          preset.BASE_REWARD_FACTOR.toNat := by ring
    _ ≤ b * preset.BASE_REWARD_FACTOR.toNat :=
        Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ = preset.BASE_REWARD_FACTOR.toNat * b := Nat.mul_comm _ _

/-- **The charges of `c + 2` epochs fit `earned`.**

Each epoch is charged its members' stake and `U - 1` times its orbit's.

Two orbits are held at `x` and priced at their reserves, and the later ones at the seats. -/
theorem window_arith {c W F U reg fund RS late held seats : Nat} (cW : c ≤ W) (U1 : 1 ≤ U)
    (seatsLe : seats ≤ held + (c + 2) * late) :
    (c + 2) * (F * (reg + fund + RS)) + (U - 1) * (F * (seats + (c + 2) * (fund + RS))) ≤
      (W + 2) * F * (reg + fund) + (W + 2) * F * (U - 1) * (late + fund) +
        2 * F * (U - 1) * held + (W + 2) * F * U * RS := by
  obtain ⟨u, rfl⟩ : ∃ u, U = u + 1 := ⟨U - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, W = c + d := ⟨W - c, by omega⟩
  simp only [Nat.add_sub_cancel]
  calc (c + 2) * (F * (reg + fund + RS)) + u * (F * (seats + (c + 2) * (fund + RS)))
      ≤ (c + 2) * (F * (reg + fund + RS)) +
          u * (F * (held + (c + 2) * late + (c + 2) * (fund + RS))) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.add_le_add_right seatsLe _))) _
    _ ≤ (c + 2) * (F * (reg + fund + RS)) +
          u * (F * (held + (c + 2) * late + (c + 2) * (fund + RS))) +
        (d * F * (reg + fund) + d * F * u * (late + fund) + F * u * held + d * F * u * RS +
          d * F * RS) := Nat.le_add_right _ _
    _ = (c + d + 2) * F * (reg + fund) + (c + d + 2) * F * u * (late + fund) +
          2 * F * u * held + (c + d + 2) * F * (u + 1) * RS := by ring

/-- **The epoch passes and the proposers together charge each epoch once.**

A pass pays `7 / 8` of its epoch's charge, and the proposers `1 / 8` of each list they drop.

The end holds two lists, each charged in full here. -/
theorem rewards_arith {R B r c E1 E2 : Nat} {p D Y : Nat → Nat}
    (rewards : R ≤ B + ∑ k ∈ Finset.range c, p k)
    (proposers : B * 448 ≤ E1 + E2 + ∑ k ∈ Finset.range c, D k)
    (passes : ∀ k, p k * r ≤ 7 * Y k / 8) (drops : ∀ k, D k * r ≤ 56 * Y k)
    (end1 : E1 * r ≤ 56 * Y c) (end2 : E2 * r ≤ 56 * Y (c + 1)) :
    R * r ≤ ∑ k ∈ Finset.range (c + 2), Y k := by
  have passSum : (∑ k ∈ Finset.range c, p k) * r ≤ 7 * (∑ k ∈ Finset.range c, Y k) / 8 := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun k _ => passes k).trans ?_
    refine (Apriori.Internal.sum_div_le _ _ _).trans (Nat.div_le_div_right ?_)
    rw [Finset.mul_sum]
  have dropSum : (E1 + E2 + ∑ k ∈ Finset.range c, D k) * r ≤
      56 * (Y c + Y (c + 1) + ∑ k ∈ Finset.range c, Y k) := by
    rw [Nat.add_mul, Nat.add_mul, Finset.sum_mul, Nat.mul_add, Nat.mul_add, Finset.mul_sum]
    exact Nat.add_le_add (Nat.add_le_add end1 end2)
      (Finset.sum_le_sum fun k _ => drops k)
  have blocks : B * r ≤ (Y c + Y (c + 1) + ∑ k ∈ Finset.range c, Y k) / 8 := by
    refine (Nat.le_div_iff_mul_le (by decide)).mpr ?_
    have := Nat.mul_le_mul_right r proposers
    have : B * r * 8 * 56 ≤ 56 * (Y c + Y (c + 1) + ∑ k ∈ Finset.range c, Y k) := by
      calc B * r * 8 * 56 = B * 448 * r := by ring
        _ ≤ _ := Nat.mul_le_mul_right r proposers
        _ ≤ _ := dropSum
    omega
  have total : R * r ≤ B * r + (∑ k ∈ Finset.range c, p k) * r := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right r rewards
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  omega

/-- One epoch pass's reward price, times the root, is at most `7 / 8` of its epoch's charge. -/
theorem epochRewardPrice_mul_root_le (E O T U : Nat) :
    epochRewardPrice preset E O T U * T.sqrt ≤
      7 * (preset.BASE_REWARD_FACTOR.toNat * E +
        (U - 1) * (preset.BASE_REWARD_FACTOR.toNat * O)) / 8 := by
  unfold epochRewardPrice
  rw [Nat.add_mul, Nat.mul_assoc]
  have first := flagRewardPrice_mul_root_le (preset := preset) E T
  have second := Nat.mul_le_mul_left (U - 1) (flagRewardPrice_mul_root_le (preset := preset) O T)
  have inner := Nat.mul_div_le_mul_div_assoc (U - 1)
    (7 * (preset.BASE_REWARD_FACTOR.toNat * O)) 8
  have spread : 7 * (preset.BASE_REWARD_FACTOR.toNat * E +
      (U - 1) * (preset.BASE_REWARD_FACTOR.toNat * O)) =
      7 * (preset.BASE_REWARD_FACTOR.toNat * E) +
        (U - 1) * (7 * (preset.BASE_REWARD_FACTOR.toNat * O)) := by ring
  rw [spread]
  generalize (U - 1) * (7 * (preset.BASE_REWARD_FACTOR.toNat * O)) = Q at inner ⊢
  generalize (U - 1) * (flagRewardPrice preset O T * T.sqrt) = Z at second ⊢
  generalize (U - 1) * (7 * (preset.BASE_REWARD_FACTOR.toNat * O) / 8) = Z' at second inner
  generalize flagRewardPrice preset E T * T.sqrt = X at first ⊢
  generalize preset.BASE_REWARD_FACTOR.toNat * E = P at first ⊢
  omega

/-- One drop, times the root, is at most 56 times its epoch's charge. -/
theorem ringDrop_mul_root_le (config : Config) (x : ForkedBeaconState preset) (px : .pq ≤ x.fork)
    (W A T U F e : Nat) :
    ringDrop config preset x px W A T U F e * T.sqrt ≤
      56 * (preset.BASE_REWARD_FACTOR.toNat * ((stakeSeen config x px).registry + F) +
        (U - 1) * (preset.BASE_REWARD_FACTOR.toNat *
          (ringSeatPrice config preset x px W A e + F))) := by
  unfold ringDrop
  have weight : flagWeightTotal Fork.pq = 56 := by decide
  rw [weight]
  have first := balanceRewardAt_mul_root_le (preset := preset) T
    ((stakeSeen config x px).registry + F)
  have second := Nat.mul_le_mul_left (U - 1) (balanceRewardAt_mul_root_le (preset := preset) T
    (ringSeatPrice config preset x px W A e + F))
  calc (balanceRewardAt preset T ((stakeSeen config x px).registry + F) +
          (U - 1) * balanceRewardAt preset T (ringSeatPrice config preset x px W A e + F)) * 56 *
        T.sqrt
      = 56 * (balanceRewardAt preset T ((stakeSeen config x px).registry + F) * T.sqrt +
          (U - 1) * (balanceRewardAt preset T (ringSeatPrice config preset x px W A e + F) *
            T.sqrt)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add first second)

/-! ## The recurrences of a window -/

open Apriori.Internal in
/-- **The recurrences of the window, from the per-key funding parts, S4 and the parameter facts.**

The rewards are the epoch passes' and the blocks' proposer credits.

A pass pays `7 / 8` of an epoch's charge and the proposers `1 / 8`.

The charges of the window's epochs fit `earned`, with the window's own payments on top. -/
theorem windowRecurrence_of_parts
    -- K1: a key created after the window starts counts at most its credits since.
    (newKeys : NewKeysCredited config checks preset)
    -- K2: keys that cannot withdraw yet are credited at most what the window funds and pays.
    (funded : CreditsFunded config checks preset)
    -- K3: an orbit member counts at most the price of its seat and its credits.
    (orbitKeys : OrbitKeys config checks preset)
    -- S4: each later orbit has a bounded number of candidates per seat.
    (uplifted : SeatsUplifted config checks preset)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The Electra cap is at most the Izar cap.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The preset has the seed lookaheads and the set window that the PQ rules need.
    (window : RingWindow preset)
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawability delays of the configuration fit the upgrade to PQ.
    (delays : config.UpgradeDelayFits)
    -- The withdrawability delay is at least one epoch.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The whistleblower quotient is at least 3.
    (quotient : 3 ≤ preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat) :
    -- `WindowRecurrence` holds for the preset and the configuration.
    WindowRecurrence config checks preset := by
  intro g x y genesis shared tail px py high A events fits cover replayed bounded
  dsimp only
  intro short T enough floor
  have positive : 0 < T := Nat.sqrt_pos.mp (by omega)
  refine ⟨?_, slashings_recurrence newKeys caps (by omega) quotient genesis shared tail px fits
    cover replayed bounded short (funded caps raised window bands delays delay twoSlots genesis
      shared tail px py high A events fits cover replayed bounded)⟩
  have conv := creditsOf_rewards_le (Run.rewardEvents_high tail px replayed)
  have wellX : AttestingSetsWellFormed x.state :=
    shared.attestingSetsWellFormed window.seedRoom (.of_lt (by rw [genesis.phase0]; decide) _)
  have epochs := Run.rewardCredits_le_epochs tail px window.seedRoom replayed
    (Finset.range (2 ^ 64)) wellX
    (fun _ => (stakeSeen config x px).registry +
      (fundedWithin config preset (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) A +
        creditsOf .rewards events + creditsOf .slashings events))
    (fun e => ringSeatPrice config preset x px (high + 1 - (getCurrentEpoch x.state).toNat) A e +
      (fundedWithin config preset (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) A +
        creditsOf .rewards events + creditsOf .slashings events))
    (T := T) (U := upliftWithin config preset (stakeSeen config x px)
      (high + 1 - (getCurrentEpoch x.state).toNat)) positive
    (fun {m n} pre step rest split => by
      have split' : pre.append ((Run.nil.snoc step).append rest) = tail := by
        rw [← Run.snoc_append_eq]
        exact split
      obtain ⟨before, beforeOk, -⟩ := Run.balanceEvents_prefix pre _ high events
        (by rw [split']; exact replayed)
      obtain ⟨pm, coverM, boundedPre, -, -⟩ := prefix_facts newKeys genesis shared tail px
        fits cover replayed bounded pre _ split' beforeOk
      have inv := Run.invariant (Genesis.invariant genesis) (shared.append pre)
      refine ⟨⟨inv.registryIndexable, inv.balancesMatch⟩, ?_, fun late set read => ⟨?_, ?_⟩,
        floor pre step rest split⟩
      · have whole := eligibleWeight_le_funded newKeys funded caps raised window bands delays
          delay twoSlots genesis shared tail px fits cover replayed bounded pre _ split' beforeOk
        have restrict : ∑ j ∈ Finset.range (2 ^ 64), eligibleWeight m.state j ≤
            ∑ j ∈ Finset.range m.state.validators.data.size, eligibleWeight m.state j :=
          Finset.sum_le_sum_of_ne_zero fun j _ nonzero => Finset.mem_range.mpr (by
            by_contra outside
            exact nonzero (by
              simp [eligibleWeight, Array.getElem?_eq_none (Nat.le_of_not_lt outside)]))
        omega
      · have positions : orbitPositions m late (getPreviousEpoch m.state) =
            (set.orbit.data.toList.map (·.toNat)).toFinset := by
          simp only [orbitPositions, read]
        have toPositions : orbitWeight m.state set (Finset.range (2 ^ 64)) ≤
            ∑ j ∈ orbitPositions m late (getPreviousEpoch m.state), effectiveAt m j := by
          unfold orbitWeight
          rw [← Finset.sum_filter, positions]
          refine (Finset.sum_le_sum_of_subset fun j member =>
            List.mem_toFinset.mpr (Finset.mem_filter.mp member).2).trans ?_
          exact Finset.sum_le_sum fun j _ => eligibleWeight_le_effectiveAt m j
        have price := orbitEffective_le_price funded orbitKeys caps raised window bands delays
          delay twoSlots window.seedRoom genesis shared tail px py fits cover replayed bounded pre
          _ split' late beforeOk (getPreviousEpoch m.state) (Or.inl rfl)
        have seat : orbitSeatPrice config preset x px
            (high + 1 - (getCurrentEpoch x.state).toNat) A (getPreviousEpoch m.state) =
            ringSeatPrice config preset x px (high + 1 - (getCurrentEpoch x.state).toNat) A
              (epochAt m) := by
          unfold ringSeatPrice
          rw [← previousEpoch_eq_ofNat]
        rw [seat] at price
        omega
      · exact uplifted genesis shared pre px late high A before fits coverM beforeOk boundedPre
          _ set read)
  have props := Run.proposerCredits_le_window newKeys funded orbitKeys uplifted caps raised window
    bands delays delay twoSlots genesis shared tail px py fits cover replayed bounded positive floor
  have xy : epochAt x ≤ epochAt y :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  have yFits : (getCurrentEpoch y.state).toNat < 2 ^ 64 := (getCurrentEpoch y.state).toNat_lt
  have ey : epochAt x + (epochAt y - epochAt x) = epochAt y := by omega
  have ey' : epochAt x + (epochAt y - epochAt x + 1) = epochAt y + 1 := by omega
  have arith := rewards_arith (r := T.sqrt) (c := epochAt y - epochAt x)
    (p := fun k => epochRewardPrice preset ((stakeSeen config x px).registry +
        (fundedWithin config preset (stakeSeen config x px)
            (high + 1 - (getCurrentEpoch x.state).toNat) A +
          creditsOf .rewards events + creditsOf .slashings events))
      (ringSeatPrice config preset x px (high + 1 - (getCurrentEpoch x.state).toNat) A
          (epochAt x + k) +
        (fundedWithin config preset (stakeSeen config x px)
            (high + 1 - (getCurrentEpoch x.state).toNat) A +
          creditsOf .rewards events + creditsOf .slashings events)) T
      (upliftWithin config preset (stakeSeen config x px)
        (high + 1 - (getCurrentEpoch x.state).toNat)))
    (D := fun k => ringDrop config preset x px (high + 1 - (getCurrentEpoch x.state).toNat) A T
      (upliftWithin config preset (stakeSeen config x px)
        (high + 1 - (getCurrentEpoch x.state).toNat))
      (fundedWithin config preset (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) A +
        creditsOf .rewards events + creditsOf .slashings events) (epochAt x + k))
    (Y := fun k => preset.BASE_REWARD_FACTOR.toNat * ((stakeSeen config x px).registry +
        (fundedWithin config preset (stakeSeen config x px)
            (high + 1 - (getCurrentEpoch x.state).toNat) A +
          creditsOf .rewards events + creditsOf .slashings events)) +
      (upliftWithin config preset (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) - 1) *
        (preset.BASE_REWARD_FACTOR.toNat *
          (ringSeatPrice config preset x px (high + 1 - (getCurrentEpoch x.state).toNat) A
              (epochAt x + k) +
            (fundedWithin config preset (stakeSeen config x px)
                (high + 1 - (getCurrentEpoch x.state).toNat) A +
              creditsOf .rewards events + creditsOf .slashings events))))
    (conv.trans epochs) props (fun k => epochRewardPrice_mul_root_le _ _ T _)
    (fun k => ringDrop_mul_root_le config x px _ A T _ _ (epochAt x + k))
    (by rw [ey]; exact ringDrop_mul_root_le config x px _ A T _ _ (epochAt y))
    (by rw [ey']; exact ringDrop_mul_root_le config x px _ A T _ _ (epochAt y + 1))
  refine arith.trans ?_
  -- The seat prices of the window's epochs: two held orbits, then the later seats.
  have seatsLe : ∑ k ∈ Finset.range (epochAt y - epochAt x + 2),
      ringSeatPrice config preset x px (high + 1 - (getCurrentEpoch x.state).toNat) A
        (epochAt x + k) ≤
      (stakeSeen config x px).heldOrbits + (epochAt y - epochAt x + 2) *
        ((stakeSeen config x px).seats +
          entriesWithin config preset (stakeSeen config x px)
            (high + 1 - (getCurrentEpoch x.state).toNat) A / 2 +
          config.ORBIT_SIZE.toNat * preset.upwardBand) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have later : ∀ k ∈ Finset.range (epochAt y - epochAt x),
        ringSeatPrice config preset x px (high + 1 - (getCurrentEpoch x.state).toNat) A
          (epochAt x + (k + 1 + 1)) =
        (stakeSeen config x px).seats +
          entriesWithin config preset (stakeSeen config x px)
            (high + 1 - (getCurrentEpoch x.state).toNat) A / 2 +
          config.ORBIT_SIZE.toNat * preset.upwardBand := by
      intro k member
      have small := Finset.mem_range.mp member
      have size : UInt64.size = 2 ^ 64 := rfl
      have bound : epochAt x + (k + 1 + 1) - 1 < UInt64.size := by
        simp only [epochAt] at small xy yFits ⊢
        omega
      have notHeld : ¬ (UInt64.ofNat (epochAt x + (k + 1 + 1) - 1)).toNat ≤
          (getCurrentEpoch x.state).toNat := by
        rw [UInt64.toNat_ofNat_of_lt' bound]
        simp only [epochAt]
        omega
      unfold ringSeatPrice orbitSeatPrice
      simp only [notHeld, ↓reduceIte]
    rw [Finset.sum_congr rfl later, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have first : ringSeatPrice config preset x px (high + 1 - (getCurrentEpoch x.state).toNat) A
        (epochAt x + 0) = reserveOf x (orbitPositions x px (getPreviousEpoch x.state)) := by
      unfold ringSeatPrice orbitSeatPrice
      rw [Nat.add_zero, ← previousEpoch_eq_ofNat]
      have held0 : (getPreviousEpoch x.state).toNat ≤ (getCurrentEpoch x.state).toNat := by
        rw [getPreviousEpoch_toNat]
        omega
      simp only [held0, ↓reduceIte]
    have second : ringSeatPrice config preset x px (high + 1 - (getCurrentEpoch x.state).toNat) A
        (epochAt x + (0 + 1)) = reserveOf x (orbitPositions x px (getCurrentEpoch x.state)) := by
      unfold ringSeatPrice orbitSeatPrice
      rw [show epochAt x + (0 + 1) - 1 = epochAt x + 1 - 1 by rfl, ← currentEpoch_eq_ofNat]
      simp only [le_refl, ↓reduceIte]
    have held : (stakeSeen config x px).heldOrbits =
        reserveOf x (orbitPositions x px (getPreviousEpoch x.state)) +
          reserveOf x (orbitPositions x px (getCurrentEpoch x.state)) := rfl
    rw [first, second, held]
    have more := Nat.mul_le_mul_right ((stakeSeen config x px).seats +
        entriesWithin config preset (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) A / 2 +
        config.ORBIT_SIZE.toNat * preset.upwardBand)
      (show epochAt y - epochAt x ≤ epochAt y - epochAt x + 2 by omega)
    omega
  have total := window_arith (c := epochAt y - epochAt x)
    (W := high + 1 - (getCurrentEpoch x.state).toNat) (F := preset.BASE_REWARD_FACTOR.toNat)
    (U := upliftWithin config preset (stakeSeen config x px)
      (high + 1 - (getCurrentEpoch x.state).toNat))
    (reg := (stakeSeen config x px).registry)
    (fund := fundedWithin config preset (stakeSeen config x px)
      (high + 1 - (getCurrentEpoch x.state).toNat) A)
    (RS := creditsOf .rewards events + creditsOf .slashings events)
    (by simp only [epochAt] at xy ⊢; omega)
    (by unfold upliftWithin; exact le_max_of_le_left (le_max_left _ _)) seatsLe
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_eq_mul]
  unfold earned
  dsimp only
  refine le_of_eq_of_le ?_ total
  ring

end EthLib.Consensus.DirectSafety
