module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.StakeCeiling
public import EthLib.Consensus.Proofs.RingGrowth
public import EthLib.Consensus.Proofs.Transition.FfgStake
public import EthLib.Consensus.Proofs.StakeFall.Ledger

/-!
# The parts of the ceiling on the attesting stake

`ringCeiling` bounds the attesting stake of a window if some facts about runs hold.

This module states them as propositions.

**None of them is proved here.**

- `RingSplit`: the ring's stake is the ring at `x`, what entered and what was credited.
- `RingFunded`: what the ring's members were credited.
- `SeatsUplifted`: the candidates per orbit seat.
- `WindowPaid`: the rewards and the whistleblower payments.
- `TotalFloored`: a floor on the total active stake, which the rewards read.
- `EligibleFunded`: the eligible stake of the registry, which the rewards are paid on.
- `OrbitFunded`: the eligible stake of an orbit drawn after `x`.
- `WindowLost`: what the total can lose, which the floor reads.

`ringStake_le_growth` and `ringStake_le_growth_update` derive the growth bound from them.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- `TailCeiling` for each part of a run that ends before the run does.

The end is left out, since its bound is what the parts prove.

Every churn that a later total reads was read at such a part. -/
def BoundedBefore {x u : ForkedBeaconState preset} (tail : Run config checks x u) (A : Gwei) :
    Prop :=
  ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m) (step : Step config checks m n)
    (rest : Run config checks n u), (pre.snoc step).append rest = tail → TailCeiling pre A

/-- The total active stake is at least `T` at each state of a run before its end. -/
def FlooredBefore {x u : ForkedBeaconState preset} (tail : Run config checks x u) (T : Nat) :
    Prop :=
  ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m) (step : Step config checks m n)
    (rest : Run config checks n u), (pre.snoc step).append rest = tail →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat

/-- The positions of the attesting set that a state reads for its current epoch.

It is empty where the read fails.

The bounds below use it only at a state whose total active balance reads, so that read succeeds. -/
def ringOf (s : ForkedBeaconState preset) (pq : .pq ≤ s.fork) : Finset Nat :=
  match getAttestingSet s.state pq (getCurrentEpoch s.state) with
  | .ok set => set.members.toFinset.image (·.toNat)
  | .error _ => ∅

/-- `s` is an update input of the last step of a prefix of the tail.

The prefix ends with that step, and `before` is its replay.

The ceiling reads each such input with the replay up to its step, not the replay of the tail.

A key of the ring at `s` can be withdrawn later in the tail, and take deposits outside the churn. -/
def UpdateInput {x y : ForkedBeaconState preset} (tail : Run config checks x y) (high : Nat)
    (s : ForkedBeaconState preset) (before : List (BalanceEvent preset)) : Prop :=
  ∃ (a m : ForkedBeaconState preset) (pre : Run config checks x a) (step : Step config checks a m)
    (rest : Run config checks m y), (pre.snoc step).append rest = tail ∧
    (∃ mid, Run.UpdateAt ((Run.nil (first := a)).snoc step) mid s.state) ∧
    (pre.snoc step).balanceEvents high = .ok before

/-- **From PQ the total active balance is the ring's effective stake, or one increment.**

The read of the total succeeds only if the read of the attesting set does.

So the empty fallback of `ringOf` never meets a total that reads. -/
theorem getTotalActiveBalance_ringOf {s : ForkedBeaconState preset} (ps : .pq ≤ s.fork)
    {total : Gwei} (ok : getTotalActiveBalance s.state = .ok total) :
    (∑ i ∈ ringOf s ps, effectiveAt s i) < 2 ^ 64 ∧
      total.toNat = max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
        (∑ i ∈ ringOf s ps, effectiveAt s i) := by
  obtain ⟨fork, state⟩ := s
  unfold getTotalActiveBalance getActiveValidatorIndicesChecked at ok
  simp only [ps, ↓reduceDIte] at ok
  cases read : getAttestingSet state ps (getCurrentEpoch state) with
  | error e => simp [read, bind, Except.bind] at ok
  | ok set =>
    simp only [read, bind, Except.bind, pure, Except.pure] at ok
    obtain ⟨-, fits, value⟩ := getTotalBalance_ok_iff_stake.mp ok
    -- The ring is the image of the members, and an index names one position.
    have ring : (∑ i ∈ ringOf ⟨fork, state⟩ ps, effectiveAt ⟨fork, state⟩ i) =
        Models.stake (fun index => balanceAt state index.toNat) set.members.toFinset := by
      unfold ringOf
      simp only [read]
      rw [Finset.sum_image fun a _ b _ same => UInt64.toNat_inj.mp same]
      rfl
    rw [ring]
    exact ⟨fits, value⟩

/-- Credits only grow as events are added.

So a replay bounds the credits of each of its prefixes. -/
theorem credits_le_of_prefix (i : Nat) {one two : List (BalanceEvent preset)}
    (prefix_ : one <+: two) : credits i one ≤ credits i two := by
  obtain ⟨rest, rfl⟩ := prefix_
  rw [credits_append]
  exact Nat.le_add_right _ _

/-- A statement on each tail from a PQ state of a run from genesis.

It may assume the ceiling only before the end of the tail.

The claim reads the last replayed epoch `high` and the window `W`.

It also reads the stake `A` that the churns read. -/
def OnWindow (config : Config) (checks : SignatureChecks) (preset : Preset)
    (claim : ∀ {x y : ForkedBeaconState preset} (_ : Run config checks x y)
      (_ : .pq ≤ x.fork) (_ : .pq ≤ y.fork) (_ : Nat) (_ : Nat) (_ : Nat)
      (_ : List (BalanceEvent preset)), Prop) : Prop :=
  ∀ {g x y : ForkedBeaconState preset}, Genesis config checks g → Run config checks g x →
    ∀ (tail : Run config checks x y) (px : .pq ≤ x.fork) (py : .pq ≤ y.fork) (high A : Nat)
      (events : List (BalanceEvent preset)),
      A < 2 ^ 64 → (getCurrentEpoch y.state).toNat ≤ high + 1 →
      tail.balanceEvents high = .ok events → BoundedBefore tail (UInt64.ofNat A) →
      claim tail px py high (high + 1 - (getCurrentEpoch x.state).toNat) A events

/-- **S2.** The ring of a later state splits into the ring at `x`, entrants and credits.

A later state is the end of the tail or an update input inside it.

An update input reads the credits of the replay up to its step. -/
def RingSplit (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  OnWindow config checks preset fun {x y} tail px py high W A events =>
    (∑ i ∈ ringOf y py, effectiveAt y i ≤
      (stakeSeen config x px).ring + preset.upwardBand * config.CORE_SIZE.toNat +
        entriesWithin config preset (stakeSeen config x px) W A +
        ∑ i ∈ ringOf y py, credits i events) ∧
    ∀ (s : ForkedBeaconState preset) (ps : .pq ≤ s.fork) before, UpdateInput tail high s before →
      ∑ i ∈ ringOf s ps, effectiveAt s i ≤
        (stakeSeen config x px).ring + preset.upwardBand * config.CORE_SIZE.toNat +
          entriesWithin config preset (stakeSeen config x px) W A +
          ∑ i ∈ ringOf s ps, credits i before

/-- The credits of the events of one source, over all keys. -/
def creditsOf (source : BalanceSource) (events : List (BalanceEvent preset)) : Nat :=
  (events.map fun e => if e.source = source then e.credits else 0).sum

/-- **S3.** The ring's members gain at most deposits, consolidations and what is newly paid.

A source moves at most its booked price, the upward band and its own credits since the booking.

Along a chain, each credit goes back to the booking or the credit that paid it.

The booked amounts are read by the epoch of the consolidation queue, not by the time of booking.

A source can pass on what it earned, and it has left the ring by then.

So a reward counts once, for the source or for a member. -/
def RingFunded (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  CapOrder preset →
  preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR →
  RingWindow preset → preset.IncrementWithinUpwardBand → config.UpgradeDelayFits →
  1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
  2 ≤ preset.SLOTS_PER_EPOCH.toNat →
  OnWindow config checks preset fun {x y} tail px py high W A events =>
    (∑ i ∈ ringOf y py, credits i events ≤
      fundedWithin config preset (stakeSeen config x px) W A +
        creditsOf .rewards events + creditsOf .slashings events) ∧
    ∀ (s : ForkedBeaconState preset) (ps : .pq ≤ s.fork) before, UpdateInput tail high s before →
      ∑ i ∈ ringOf s ps, credits i before ≤
        fundedWithin config preset (stakeSeen config x px) W A +
          creditsOf .rewards events + creditsOf .slashings events

/-- **S4.** The orbit of each later epoch has at most this many candidates per seat. -/
def SeatsUplifted (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  OnWindow config checks preset fun {x y} _ px py _ W _ _ =>
    ∀ epoch set, getAttestingSet y.state py epoch = .ok set →
      set.orbitCandidateCount.toNat ≤
        upliftWithin config preset (stakeSeen config x px) W * set.orbit.data.size

/-- **S5, S6.** Rewards and whistleblower payments, given a floor `T` on the total.

The root of the floor must pass what rewards on earlier rewards use up. -/
def WindowPaid (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  OnWindow config checks preset fun {x _y} tail px _ _ W A events =>
    let o := stakeSeen config x px
    ∀ T, rootSpend config preset o W < Nat.sqrt T → FlooredBefore tail T →
      creditsOf .rewards events ≤
          paidWithin config preset o W A (Nat.sqrt T) ∧
        creditsOf .slashings events ≤
          slashingWithin config preset o W A (Nat.sqrt T)

/-- **S7.** The total active stake stays above the floor, for every divisor from 2 on.

It holds at a state whose registry is within its limit, which the withdrawal sweep reads. -/
def TotalFloored (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  OnWindow config checks preset fun {x y} _ px _ _ W A _ =>
    y.state.RegistryWithinLimit →
    ∀ d, 2 ≤ d → ∀ total, getBaseRewardTotal config y.state = .ok total →
      totalFloor config preset d (stakeSeen config x px) W A ≤ total.toNat

/-- **The stake not yet withdrawable** is bounded by the reserves at `x` and the window's credits.

Proposer rewards read the base reward at the previous or the current epoch.

So a fresh activation earns, and `earned` reads every key that is not yet withdrawable. -/
def EligibleFunded (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  OnWindow config checks preset fun {x y} _ px _ _ W A events =>
    ∑ j ∈ (Finset.range y.state.validators.data.size).filter (fun j =>
        (y.state.validators.data[j]?).any fun v =>
          decide (getCurrentEpoch y.state < v.withdrawableEpoch)),
        effectiveAt y j ≤
      (stakeSeen config x px).registry + fundedWithin config preset (stakeSeen config x px) W A +
        creditsOf .rewards events + creditsOf .slashings events

/-- **The stake of an orbit drawn after `x`** is what `earned` prices for an orbit seat.

It is the seats at `x`, the core members that the entries displaced and their bands.

The window's credits come on top.

It holds for the orbits of the previous and the current epoch, which the rewards read. -/
def OrbitFunded (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  OnWindow config checks preset fun {x y} _ px py _ W A events =>
    ∀ epoch, (epoch = getPreviousEpoch y.state ∨ epoch = getCurrentEpoch y.state) →
      (getCurrentEpoch x.state).toNat + 1 ≤ epoch.toNat →
      ∑ j ∈ orbitPositions y py epoch, effectiveAt y j ≤
        (stakeSeen config x px).seats +
          entriesWithin config preset (stakeSeen config x px) W A / 2 +
          config.ORBIT_SIZE.toNat * preset.upwardBand +
          fundedWithin config preset (stakeSeen config x px) W A +
          creditsOf .rewards events + creditsOf .slashings events

/-- **The total loses at most what the flags and slashings take**, given a floor `T` on the total.

A slashed key pays at least what its whistleblower is paid, which the preset fact gives. -/
def WindowLost (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1 ≤
      preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat →
  CapOrder preset → preset.IncrementWithinUpwardBand → ExitChurnOrder config →
  StakeFall.windowTerm preset ≤ 2 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat →
  OnWindow config checks preset fun {x y} tail px _ _ W A _ =>
    let o := stakeSeen config x px
    y.state.RegistryWithinLimit →
    ∀ T, rootSpend config preset o W < Nat.sqrt T → FlooredBefore tail T →
      ∀ total, getBaseRewardTotal config y.state = .ok total →
        keptBeforeFlags config preset o W A ≤ total.toNat +
          paidWithin config preset o W A (Nat.sqrt T) +
          slashingWithin config preset o W A (Nat.sqrt T)

/-- **The parts fit the growth** at the end of a tail whose earlier totals stay above the floor. -/
theorem ringStake_le_growth (split : RingSplit config checks preset)
    (funded : RingFunded config checks preset) (paid : WindowPaid config checks preset)
    (caps : CapOrder preset)
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (bands : preset.IncrementWithinUpwardBand)
    (delays : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g x y : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (shared : Run config checks g x) (tail : Run config checks x y) (px : .pq ≤ x.fork)
    (py : .pq ≤ y.fork) {high A : Nat} {events : List (BalanceEvent preset)} (fits : A < 2 ^ 64)
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (replayed : tail.balanceEvents high = .ok events)
    (bounded : BoundedBefore tail (UInt64.ofNat A))
    (floor : FlooredBefore tail (totalFloor config preset floorDivisor (stakeSeen config x px)
      (high + 1 - (getCurrentEpoch x.state).toNat) A))
    (total : ∑ i ∈ ringOf y py, effectiveAt y i < 2 ^ 64) :
    ∑ i ∈ ringOf y py, effectiveAt y i ≤
      ringGrowth config preset (stakeSeen config x px)
        (high + 1 - (getCurrentEpoch x.state).toNat) A := by
  have one := (split genesis shared tail px py high A events fits cover replayed bounded).1
  have two := (funded caps raised window bands delays withdrawDelay twoSlots genesis shared tail px py high A events
    fits cover replayed bounded).1
  by_cases enough : rootSpend config preset (stakeSeen config x px)
      (high + 1 - (getCurrentEpoch x.state).toNat) <
      Nat.sqrt (totalFloor config preset floorDivisor (stakeSeen config x px)
        (high + 1 - (getCurrentEpoch x.state).toNat) A)
  · obtain ⟨three, four⟩ :=
      paid genesis shared tail px py high A events fits cover replayed bounded _ enough floor
    unfold ringGrowth
    dsimp only at one two three four ⊢
    omega
  · -- Without enough root the growth passes every total.
    have full : paidWithin config preset (stakeSeen config x px)
        (high + 1 - (getCurrentEpoch x.state).toNat) A
        (Nat.sqrt (totalFloor config preset floorDivisor (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) A)) = 2 ^ 64 := by
      unfold paidWithin
      exact ite_eq_left (Nat.le_of_not_lt enough)
    unfold ringGrowth
    dsimp only
    omega

/-- **The parts fit the growth** at an update input of the last step of a prefix of the tail.

The ring there reads the replay up to its step, and the payments read the replay of the tail. -/
theorem ringStake_le_growth_update (split : RingSplit config checks preset)
    (funded : RingFunded config checks preset) (paid : WindowPaid config checks preset)
    (caps : CapOrder preset)
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (bands : preset.IncrementWithinUpwardBand)
    (delays : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g x y : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (shared : Run config checks g x) (tail : Run config checks x y) (px : .pq ≤ x.fork)
    (py : .pq ≤ y.fork) {high A : Nat} {events : List (BalanceEvent preset)} (fits : A < 2 ^ 64)
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (replayed : tail.balanceEvents high = .ok events)
    (bounded : BoundedBefore tail (UInt64.ofNat A))
    (floor : FlooredBefore tail (totalFloor config preset floorDivisor (stakeSeen config x px)
      (high + 1 - (getCurrentEpoch x.state).toNat) A))
    (s : ForkedBeaconState preset) (ps : .pq ≤ s.fork) {before : List (BalanceEvent preset)}
    (input : UpdateInput tail high s before)
    (total : ∑ i ∈ ringOf s ps, effectiveAt s i < 2 ^ 64) :
    ∑ i ∈ ringOf s ps, effectiveAt s i ≤
      ringGrowth config preset (stakeSeen config x px)
        (high + 1 - (getCurrentEpoch x.state).toNat) A := by
  have one := (split genesis shared tail px py high A events fits cover replayed bounded).2
    s ps before input
  have two := (funded caps raised window bands delays withdrawDelay twoSlots genesis shared tail px py high A events
    fits cover replayed bounded).2 s ps before input
  by_cases enough : rootSpend config preset (stakeSeen config x px)
      (high + 1 - (getCurrentEpoch x.state).toNat) <
      Nat.sqrt (totalFloor config preset floorDivisor (stakeSeen config x px)
        (high + 1 - (getCurrentEpoch x.state).toNat) A)
  · obtain ⟨three, four⟩ :=
      paid genesis shared tail px py high A events fits cover replayed bounded _ enough floor
    unfold ringGrowth
    dsimp only at one two three four ⊢
    omega
  · -- Without enough root the growth passes every total.
    have full : paidWithin config preset (stakeSeen config x px)
        (high + 1 - (getCurrentEpoch x.state).toNat) A
        (Nat.sqrt (totalFloor config preset floorDivisor (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) A)) = 2 ^ 64 := by
      unfold paidWithin
      exact ite_eq_left (Nat.le_of_not_lt enough)
    unfold ringGrowth
    dsimp only
    omega

end EthLib.Consensus.DirectSafety
