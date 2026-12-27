module

public import EthLib.Consensus.Proofs.HonestCoreQuorumLight
public import EthLib.Consensus.Proofs.AccountableSafetyPq.CoreBalance
public import EthLib.Consensus.Proofs.AccountableSafetyPq.CoreBalancePricing
import EthLib.Consensus.Proofs.Transition.RunAttestingSets

/-!
# The rise and fall premises of the honest core quorum (pq-orbit-swarm task 457)

`quorum_of_x` and `quorum_of_genesis_top` take the rise and the fall as premises over all runs.

This module discharges them on a run from genesis, through the window ledger of task 381.

A core of a later state `t` within two epochs of `s` has each member in the registry at `s`.

That comes from the activity that a run from PQ keeps up to `activityFixedEpoch s`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## A core member of a later state is in the registry at an earlier one -/

/-- From PQ, a position active at an epoch at most two after `s` at a later state is active at `s`.

A run from PQ keeps the activity of each epoch up to `activityFixedEpoch s`.

With `2 ≤ MAX_SEED_LOOKAHEAD`, that fixed epoch is at least two epochs after `s`. -/
theorem Run.isActiveAt_of_late {s t : ForkedBeaconState preset} (run : Run config checks s t)
    (pq : .pq ≤ s.fork) (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) {epoch : Epoch}
    (early : epoch.toNat ≤ (getCurrentEpoch s.state).toNat + 2) {i : Nat}
    (active : isActiveAt t.state epoch i = true) : isActiveAt s.state epoch i = true := by
  have kept := activeKept_of_chainSteps_of_pq run.chainSteps (Nat.le_trans (by decide) pq)
  have fixed : epoch ≤ activityFixedEpoch s.state := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
    have := epoch.toNat_lt
    omega
  rw [← kept epoch fixed i]
  exact active

/-- From PQ, each member of the core of `t`'s epoch is in the registry at an earlier `s`.

`t` is within two epochs of `s`, and its attesting sets are well formed, as a run keeps them.

A validator added after `s` is not active by then, so it is in no core. -/
theorem Run.core_lt_size {s t : BeaconState preset .pq}
    (run : Run config checks ⟨.pq, s⟩ ⟨.pq, t⟩)
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) (sets : AttestingSetsWellFormed t)
    (early : (getCurrentEpoch t).toNat ≤ (getCurrentEpoch s).toNat + 2)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet)
    {v : ValidatorIndex} (member : v ∈ attestingSet.core.data) :
    v.toNat < s.validators.data.size := by
  have listed : v ∈ attestingSet.members := by
    unfold AttestingSet.members
    exact Base.mem_mergeSort.mpr (List.mem_append_left _ (by simpa using member))
  have inside := sets.inRange (by decide) _ attestingSet read v listed
  obtain ⟨w, found⟩ : ∃ w, t.validators.data[v.toNat]? = some w :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  have activeT : isActiveAt t (getCurrentEpoch t) v.toNat = true :=
    isActiveAt_eq_true_iff.mpr
      ⟨w, found, sets.active (by decide) _ attestingSet read v listed w found⟩
  have activeS := run.isActiveAt_of_late (Nat.le_refl _) seedLookahead early activeT
  obtain ⟨_, foundS, -⟩ := isActiveAt_eq_true_iff.mp activeS
  exact (Array.getElem?_eq_some_iff.mp foundS).1

/-- A member of the core of `t`'s epoch has not exited by that epoch. -/
theorem core_exit_late {t : BeaconState preset .pq} (sets : AttestingSetsWellFormed t)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet)
    {v : ValidatorIndex} (member : v ∈ attestingSet.core.data) :
    ∃ w, t.validators.data[v.toNat]? = some w ∧
      (getCurrentEpoch t).toNat ≤ w.exitEpoch.toNat := by
  have listed : v ∈ attestingSet.members := by
    unfold AttestingSet.members
    exact Base.mem_mergeSort.mpr (List.mem_append_left _ (by simpa using member))
  have found := Array.getElem?_eq_getElem (sets.inRange (by decide) _ attestingSet read v listed)
  have active := sets.active (by decide) _ attestingSet read v listed _ found
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
  exact ⟨_, found, Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp active.2)⟩

/-! ## The rise of one position, with the opening surplus only below its maximum -/

/-- The balance above the effective one and the upward band, for a position below its maximum.

At its maximum a position cannot rise, so its surplus there costs the quorum nothing.

`openingSurplusAt` counts that surplus too, for the accountable-safety bounds. -/
def belowCapSurplusAt (s : ForkedBeaconState preset) (i : Nat) : Nat :=
  if effectiveAt s i < StakeFall.capAt s i then
    actualBalanceAt s i - (effectiveAt s i + preset.upwardBand)
  else 0

/-- The surplus below the maximum, summed over the registry positions of `s`. -/
noncomputable def belowCapSurplus (s : ForkedBeaconState preset) : Nat :=
  ∑ i ∈ Finset.range s.state.validators.data.size, belowCapSurplusAt s i

/-- From Izar, the surplus below the maximum is at most the whole opening surplus. -/
theorem belowCapSurplus_le_openingSurplus {x : ForkedBeaconState preset} (izar : .izar ≤ x.fork) :
    belowCapSurplus x ≤ openingSurplus x := by
  unfold belowCapSurplus openingSurplus StakeFall.registrySurplus
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [belowCapSurplusAt, openingSurplusAt, izar, ↓reduceIte, StakeFall.surplus,
    StakeFall.pointAt]
  split <;> omega

/-- Within the hysteresis bands, as at the first state of an epoch, that surplus is zero. -/
theorem belowCapSurplus_eq_zero_of_hysteresis {x : ForkedBeaconState preset}
    (held : Hysteresis x.state) (matched : BalancesMatch x.state) : belowCapSurplus x = 0 := by
  unfold belowCapSurplus
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold belowCapSurplusAt
  split
  · rename_i below
    have up := StakeFall.actualBalanceAt_le_of_hysteresis held matched below
    omega
  · rfl

/-- **A rise along a balance path costs its credits, one band and the surplus below the maximum.**

The path runs from `x` through `m` to `u`, and the rise from `m` to `u` is bounded.

At every point the effective value is at or above the maximum, or these charges cover the balance.

At or above the maximum, no update raises the effective value further. -/
theorem StakeFall.BalancePath.rise_of_belowCap {p : Preset} {x m u : StakeFall.BalancePoint}
    {a b : Nat} (bands : p.IncrementWithinUpwardBand) (pre : StakeFall.BalancePath p x m a)
    (tail : StakeFall.BalancePath p m u b) :
    u.effective ≤ m.effective + (a + b) + p.upwardBand +
      (if x.effective < x.cap then x.balance - (x.effective + p.upwardBand) else 0) := by
  -- The last term covers the balance at `x`, unless `x` is at its maximum.
  have opening : x.cap ≤ x.effective ∨ x.balance ≤ x.effective + p.upwardBand +
      (if x.effective < x.cap then x.balance - (x.effective + p.upwardBand) else 0) := by
    split <;> omega
  generalize (if x.effective < x.cap then x.balance - (x.effective + p.upwardBand) else 0) = S
    at opening ⊢
  -- The same holds at `m`, with the credits before it.
  have atM : m.cap ≤ m.effective ∨ m.balance ≤ m.effective + p.upwardBand + S + a := by
    clear tail
    induction pre with
    | nil => omega
    | move _ _ ih => dsimp at ih ⊢; omega
    | update _ ok ih =>
      dsimp at ih ⊢
      rcases updatedEffectiveBalance_band bands ok with within | capped
      · omega
      · exact .inl (UInt64.le_iff_toNat_le.mp capped)
  -- After `m`, an update keeps the effective value or sets it within the maximum.
  have atU : u.cap = m.cap ∧ u.effective ≤ max m.effective m.cap := by
    clear atM
    induction tail with
    | nil => exact ⟨rfl, Nat.le_max_left _ _⟩
    | move _ _ ih => exact ih
    | update _ ok ih =>
      dsimp at ih ⊢
      rcases updatedEffectiveBalance_eq_or_le ok with rfl | ⟨-, capped⟩
      · exact ih
      · have := UInt64.le_iff_toNat_le.mp capped
        omega
  have funded := tail.funded
  omega

/-- From PQ, a position rises from a state `m` of a tail from `x` to its end `u` by its charges.

This is `position_rise`, with the surplus at `x` counted only below the maximum.

A position absent at `x` starts with zero balance, so its credits cover its later balance. -/
theorem position_rise_of_belowCap {g x m u : ForkedBeaconState preset}
    -- A run leads from a genesis state through `x` and `m` to `u`.
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (pre : Run config checks x m) (rest : Run config checks m u)
    -- The state `x` is from PQ, and the increment fits the upward band.
    (pq : .pq ≤ x.fork) (bands : preset.IncrementWithinUpwardBand)
    -- The position is in the registry of `m`.
    {i : Nat} (insideM : i < m.state.validators.data.size)
    -- The replay covers the epoch of `u`.
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    -- These are its events.
    (replayed : (pre.append rest).balanceEvents high = .ok events) :
    -- Then the position rises from `m` to `u` by at most these charges.
    effectiveAt u i ≤ effectiveAt m i + StakeFall.credits i events + StakeFall.windowTerm preset +
      belowCapSurplusAt x i := by
  obtain ⟨first, one, -⟩ := history.balanceEvents_bounded pre genesis high
  obtain ⟨last, two, -⟩ := (history.append pre).balanceEvents_bounded rest genesis high
  have both := Apriori.Internal.balanceEvents_append pre rest high one two
  rw [replayed, Except.ok.injEq] at both
  subst events
  have late : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
  have covered := Nat.le_trans (UInt64.le_iff_toNat_le.mp
    (currentEpoch_le_of_chainSteps rest.chainSteps)) cover
  obtain ⟨b, paid, path⟩ := StakeFall.run_balancePath rest late cover two i insideM
  rw [StakeFall.credits_append]
  unfold StakeFall.windowTerm
  by_cases inside : i < x.state.validators.data.size
  · obtain ⟨a, funded, prior⟩ := StakeFall.run_balancePath pre pq covered one i inside
    have rise : effectiveAt u i ≤ effectiveAt m i + (a + b) + preset.upwardBand +
        belowCapSurplusAt x i := prior.rise_of_belowCap bands path
    omega
  · have matched := (history.invariant genesis.invariant).balancesMatch
    have outside : x.state.balances.data.size ≤ i := by rw [matched]; omega
    have level := StakeFall.run_level pre pq covered one i
    have zero : actualBalanceAt x i = 0 := by
      simp [actualBalanceAt, Array.getElem?_eq_none outside]
    have rise := path.funded
    simp only [StakeFall.pointAt] at rise
    omega

/-! ## The rise of each subset of a core -/

/-- The charges of the rise of the members `S` over a tail from `x`.

`position_rise_of_belowCap` bounds each member's rise by its share of them.

Each member pays its credits, the window term and its surplus at `x` below its maximum.

`events` starts at `x`, so it holds the credits paid before the rise starts too. -/
noncomputable def subsetRiseCharges (x : BeaconState preset .pq)
    (events : List (BalanceEvent preset)) (S : Finset ValidatorIndex) : Nat :=
  ∑ v ∈ S, (StakeFall.credits v.toNat events + StakeFall.windowTerm preset +
    belowCapSurplusAt ⟨.pq, x⟩ v.toNat)

/-- From PQ, each subset `S` of the core of `t` rises from `s` by at most its charges from `x`.

`s` is on a run from `x`, and `t` is within two epochs of `s` on a run from `s`.

The events are the replay of the run from `x` to `t`.

This is the shape of `subsetRises`; `S` the whole core gives the net `rises`. -/
theorem subsetRise_le_charges {g : ForkedBeaconState preset}
    -- A run leads from a genesis state through `x` and `s` to `t`.
    (genesis : Genesis (config := config) (checks := checks) g) {x s t : BeaconState preset .pq}
    (history : Run config checks g ⟨.pq, x⟩) (pre : Run config checks ⟨.pq, x⟩ ⟨.pq, s⟩)
    (rest : Run config checks ⟨.pq, s⟩ ⟨.pq, t⟩)
    -- The increment is at most the upward band.
    (bands : preset.IncrementWithinUpwardBand)
    -- An exit takes effect at least two epochs later, and the attesting sets of `t` are in order.
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) (sets : AttestingSetsWellFormed t)
    -- The end `t` is at most two epochs after `s`.
    (early : (getCurrentEpoch t).toNat ≤ (getCurrentEpoch s).toNat + 2)
    -- The replay covers the epoch of `t`.
    {high : Nat} (cover : (getCurrentEpoch t).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    (replayed : (pre.append rest).balanceEvents high = .ok events)
    -- `S` is a part of the core that `t` reads for its epoch.
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet)
    {S : Finset ValidatorIndex} (sub : S ⊆ attestingSet.core.data.toList.toFinset) :
    -- Then `S` rises from `s` to `t` by at most its charges.
    stake (fun v => balanceAt t v.toNat) S ≤
      stake (fun v => balanceAt s v.toNat) S + subsetRiseCharges x events S := by
  unfold stake subsetRiseCharges
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v member => ?_
  have inCore : v ∈ attestingSet.core.data := by simpa using sub member
  have inside := rest.core_lt_size seedLookahead sets early read inCore
  have one := position_rise_of_belowCap genesis history pre rest (Nat.le_refl _) bands
    inside cover replayed
  show effectiveAt ⟨.pq, t⟩ v.toNat ≤ effectiveAt ⟨.pq, s⟩ v.toNat + _
  omega

/-! ## The fall of the honest members of a core -/

/-- The penalties and partials of the middle of three runs are at most those of all three. -/
theorem charged_middle_le {g a b c d : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g a) (first : Run config checks a b)
    (middle : Run config checks b c) (last : Run config checks c d) {high : Nat}
    {events inner : List (BalanceEvent preset)}
    (replayed : (first.append (middle.append last)).balanceEvents high = .ok events)
    (innerOk : middle.balanceEvents high = .ok inner) (i : Nat) :
    StakeFall.penalties i inner ≤ StakeFall.penalties i events ∧
      StakeFall.partials i inner ≤ StakeFall.partials i events := by
  obtain ⟨one, oneOk, -⟩ := history.balanceEvents_bounded first genesis high
  obtain ⟨three, threeOk, -⟩ :=
    (history.append (first.append middle)).balanceEvents_bounded last genesis high
  have two := Apriori.Internal.balanceEvents_append middle last high innerOk threeOk
  have whole := Apriori.Internal.balanceEvents_append first (middle.append last) high oneOk two
  rw [replayed, Except.ok.injEq] at whole
  subst whole
  simp only [StakeFall.penalties, StakeFall.partials, List.map_append, List.sum_append]
  omega

/-- **From Izar, no position of a run from genesis has an opening sweep excess.**

The excess counts only a validator whose effective balance is above its stored maximum.

`Run.effectiveBalance_le_maxEffectiveBalance` shows that a run from genesis has none. -/
theorem Run.openingSweepExcessAt_eq_zero {g x : ForkedBeaconState preset}
    (history : Run config checks g x)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (izar : .izar ≤ x.fork) (i : Nat) : StakeFall.openingSweepExcessAt x i = 0 := by
  have capped : effectiveAt x i ≤ StakeFall.capAt x i := by
    cases found : x.state.validators.data[i]? with
    | none => simp [effectiveAt, found]
    | some v =>
      have bound := history.effectiveBalance_le_maxEffectiveBalance genesis caps izar v
        (Array.mem_of_getElem? found)
      simpa [effectiveAt, StakeFall.capAt, capAt, found, maxEffectiveBalanceAtFork, izar]
        using UInt64.le_iff_toNat_le.mp bound
  unfold StakeFall.openingSweepExcessAt
  split
  · rename_i over
    exact absurd over.2 (Nat.not_lt.mpr capped)
  · rfl

/-- From PQ, a position falls from a state `s` of a tail from `x` to its end `t` by its charges.

They are its penalties and partials, the window term, and its deficit at `x`.

This is task 381's `position_fall`, started at a later state `s`.

`events` starts at `x`, not at `s`, and the position must be in the registry at `x`.

So a fall that is prepared between `x` and `s` is charged too.

At the first state of `t`'s epoch the position is present and cannot withdraw.

The registry there is within its limit. -/
theorem position_fall_between {g x s t : ForkedBeaconState preset}
    -- A run leads from a genesis state through `x` and `s` to `t`.
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (pre : Run config checks x s) (rest : Run config checks s t)
    -- The state `x` is from PQ, the caps are in order, and the increment fits the upward band.
    (pq : .pq ≤ x.fork) (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    -- The position is in the registry of `x`.
    {i : Nat} (insideX : i < x.state.validators.data.size)
    -- The replay covers the epoch of `t`.
    {high : Nat} (cover : (getCurrentEpoch t.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    (replayed : (pre.append rest).balanceEvents high = .ok events)
    -- At the first state of `t`'s epoch the position is present and cannot withdraw.
    (entry : ∀ {R : ForkedBeaconState preset}, Run config checks x R → Run config checks R t →
      getCurrentEpoch R.state = getCurrentEpoch t.state →
      i < R.state.validators.data.size ∧ (∀ w, R.state.validators.data[i]? = some w →
        getCurrentEpoch R.state < w.withdrawableEpoch ∧
          (w.slashed = true → getCurrentEpoch R.state < w.exitEpoch)) ∧
        R.state.RegistryWithinLimit) :
    -- Then the position falls from `s` to `t` by at most these charges.
    effectiveAt s i ≤ effectiveAt t i + StakeFall.penalties i events +
      StakeFall.partials i events + StakeFall.windowTerm preset + openingDeficitAt x i := by
  have insideS : i < s.state.validators.data.size :=
    Nat.lt_of_lt_of_le insideX (registryGrows_of_chainSteps pre.chainSteps)
  by_cases laterT : getCurrentEpoch s.state < getCurrentEpoch t.state
  swap
  · -- In one epoch the effective balance stays.
    have same : getCurrentEpoch t.state = getCurrentEpoch s.state :=
      UInt64.le_antisymm (UInt64.not_lt.mp laterT) (currentEpoch_le_of_chainSteps rest.chainSteps)
    have kept : effectiveAt t i = effectiveAt s i := rest.effectiveKept_of_same_epoch same i insideS
    omega
  -- The tail enters the epoch of `t` at `R`, where the bands hold.
  obtain ⟨t', R, r1, okR, r2, splitR, entered, epochR⟩ := rest.lastEpochEntry laterT
  let seg := r1.snoc (.slot okR)
  have pqS : .pq ≤ s.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
  have atR := StakeFall.hysteresis_of_pq_boundary okR
    (Nat.le_trans pqS (fork_le_of_chainSteps r1.chainSteps)) bands entered
  obtain ⟨insideR, unwithdrawnR, withinR⟩ := entry (pre.append seg) r2 epochR
  have keptT : effectiveAt t i = effectiveAt R i :=
    r2.effectiveKept_of_same_epoch epochR.symm i insideR
  have coverR : (getCurrentEpoch R.state).toNat ≤ high + 1 := by rw [epochR]; exact cover
  have coverS : (getCurrentEpoch s.state).toNat ≤ high + 1 := by
    have := UInt64.lt_iff_toNat_lt.mp laterT
    omega
  -- The events up to `s`, then up to `R`, then up to `t`.
  obtain ⟨first, firstOk, -⟩ := history.balanceEvents_bounded pre genesis high
  obtain ⟨second, secondOk, -⟩ := (history.append pre).balanceEvents_bounded seg genesis high
  obtain ⟨third, thirdOk, -⟩ :=
    (history.append (pre.append seg)).balanceEvents_bounded r2 genesis high
  have joined := Apriori.Internal.balanceEvents_append pre (seg.append r2) high firstOk
    (Apriori.Internal.balanceEvents_append seg r2 high secondOk thirdOk)
  rw [show seg.append r2 = rest from splitR, replayed, Except.ok.injEq] at joined
  subst joined
  -- The effective balance at `s` is the one at `x`, or within the floor at `s` and the charges.
  have level := StakeFall.run_effective_le_level_of_withdrawable genesis history pre seg pq caps
    withinR insideX unwithdrawnR coverS firstOk
  -- From `x` to `s` and from `s` to `R`, the floor falls by the charges only.
  have floorS := StakeFall.run_floor_of_withdrawable genesis history pre seg pq caps withinR
    insideX unwithdrawnR (Nat.le_refl _) coverS firstOk
  have floorR := StakeFall.run_floor_of_withdrawable genesis (history.append pre) seg .nil pqS caps
    withinR insideS unwithdrawnR (Nat.le_refl _) coverR secondOk
  -- At `x` the floor is below the effective balance by the band and the deficit.
  have noExcess := history.openingSweepExcessAt_eq_zero genesis caps
    (Nat.le_trans (by decide) pq) i
  have opening := StakeFall.opening_floor (s := x) (i := i)
    (show .izar ≤ x.fork from Nat.le_trans (by decide) pq)
    (d := preset.downwardBand + openingDeficitAt x i) (by unfold openingDeficitAt; omega)
  -- At `R` the floor is within the effective balance and the upward band.
  have matchedR :=
    ((history.append (pre.append seg)).invariant genesis.invariant).balancesMatch
  have closing : min (actualBalanceAt R i) (StakeFall.capAt R i) ≤
      effectiveAt R i + preset.upwardBand := by
    by_cases below : effectiveAt R i < StakeFall.capAt R i
    · have up := StakeFall.actualBalanceAt_le_of_hysteresis atR matchedR below
      omega
    · omega
  have paid := StakeFall.charged_eq i (first ++ (second ++ third))
  rw [StakeFall.charged_append, StakeFall.charged_append] at paid
  unfold StakeFall.windowTerm
  omega

/-- From PQ, a member of the core of `t` meets the entry condition of `position_fall_between`.

At the first state `R` of `t`'s epoch it is present and active.

Exits are ordered, so it cannot withdraw there.

The registry at `R` fits the limit by `x`'s room. -/
theorem core_entry {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) {x t : BeaconState preset .pq}
    (history : Run config checks g ⟨.pq, x⟩)
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) (sets : AttestingSetsWellFormed t)
    {horizon : Epoch} (room : AnchorRegistryRoom preset x horizon)
    (inHorizon : (getCurrentEpoch t).toNat ≤ horizon.toNat)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet)
    {v : ValidatorIndex} (member : v ∈ attestingSet.core.data)
    {R : ForkedBeaconState preset} (first : Run config checks ⟨.pq, x⟩ R)
    (second : Run config checks R ⟨.pq, t⟩) (same : getCurrentEpoch R.state = getCurrentEpoch t) :
    v.toNat < R.state.validators.data.size ∧ (∀ w, R.state.validators.data[v.toNat]? = some w →
      getCurrentEpoch R.state < w.withdrawableEpoch ∧
        (w.slashed = true → getCurrentEpoch R.state < w.exitEpoch)) ∧
      R.state.RegistryWithinLimit := by
  have pqR : .pq ≤ R.fork := fork_le_of_chainSteps first.chainSteps
  have listed : v ∈ attestingSet.members := by
    unfold AttestingSet.members
    exact Base.mem_mergeSort.mpr (List.mem_append_left _ (by simpa using member))
  have insideT := sets.inRange (by decide) _ attestingSet read v listed
  obtain ⟨w, foundT⟩ : ∃ w, t.validators.data[v.toNat]? = some w :=
    ⟨_, Array.getElem?_eq_getElem insideT⟩
  have activeT : isActiveAt t (getCurrentEpoch t) v.toNat = true :=
    isActiveAt_eq_true_iff.mpr
      ⟨w, foundT, sets.active (by decide) _ attestingSet read v listed w foundT⟩
  have activeR := second.isActiveAt_of_late pqR seedLookahead (by rw [same]; omega) activeT
  rw [← same] at activeR
  obtain ⟨wR, foundR, isActive⟩ := isActiveAt_eq_true_iff.mp activeR
  have ordered := ((history.append first).invariant genesis.invariant).exitsOrdered wR
    (Array.mem_of_getElem? foundR)
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at isActive
  refine ⟨(Array.getElem?_eq_some_iff.mp foundR).1, fun w' found' => ?_, ?_⟩
  · rw [foundR, Option.some.injEq] at found'
    subst found'
    exact ⟨UInt64.lt_of_lt_of_le isActive.2 ordered, fun _ => isActive.2⟩
  · have forkLe : R.fork ≤ Fork.pq := by
      have atR := pqR
      revert atR
      cases R.fork <;> decide
    have size := (run_validators_size_le_of_gloas (x := ⟨.pq, x⟩)
      (show Fork.glamsterdam ≤ Fork.pq by decide) first forkLe).2
    have epochs : (getCurrentEpoch R.state).toNat ≤ horizon.toNat := by rw [same]; exact inHorizon
    have more : preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        ((getCurrentEpoch R.state).toNat - (getCurrentEpoch x).toNat) ≤
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat * (horizon.toNat - (getCurrentEpoch x).toNat) :=
      Nat.mul_le_mul_left _ (by omega)
    unfold AnchorRegistryRoom at room
    show R.state.validators.data.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat
    simp only at size
    omega

/-- The charges of the fall of the members `S`, per `position_fall_between`.

Each member pays its penalties, its partials and the window term.

It also pays its opening deficit at `x`. -/
noncomputable def subsetFallCharges (x : BeaconState preset .pq)
    (events : List (BalanceEvent preset)) (S : Finset ValidatorIndex) : Nat :=
  ∑ v ∈ S, (StakeFall.penalties v.toNat events + StakeFall.partials v.toNat events +
    StakeFall.windowTerm preset + openingDeficitAt ⟨.pq, x⟩ v.toNat)

/-- From PQ, each subset `S` of the core of `t` falls from `s` by at most its charges from `x`.

`s` is on a run from `x` and `t` on a run from `s`, by epoch `horizon`, with `x`'s registry room.

`S` as the honest members of the core gives the premise `falls` of `quorum_of_x`. -/
theorem subsetFall_le_charges {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) {x s t : BeaconState preset .pq}
    (history : Run config checks g ⟨.pq, x⟩) (pre : Run config checks ⟨.pq, x⟩ ⟨.pq, s⟩)
    (rest : Run config checks ⟨.pq, s⟩ ⟨.pq, t⟩) (caps : CapOrder preset)
    (bands : preset.IncrementWithinUpwardBand)
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) (sets : AttestingSetsWellFormed t)
    (early : (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2)
    {horizon : Epoch} (room : AnchorRegistryRoom preset x horizon)
    (inHorizon : (getCurrentEpoch t).toNat ≤ horizon.toNat)
    {high : Nat} (cover : (getCurrentEpoch t).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    (replayed : (pre.append rest).balanceEvents high = .ok events)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet)
    {S : Finset ValidatorIndex} (sub : ∀ v ∈ S, v ∈ attestingSet.core.data) :
    stake (fun v => balanceAt s v.toNat) S ≤
      stake (fun v => balanceAt t v.toNat) S + subsetFallCharges x events S := by
  unfold stake subsetFallCharges
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v member => ?_
  have inside := (pre.append rest).core_lt_size seedLookahead sets early read (sub v member)
  have one := position_fall_between genesis history pre rest (Nat.le_refl _) caps bands inside
    cover replayed fun first second same =>
      core_entry genesis history seedLookahead sets room inHorizon read (sub v member) first
        second same
  show effectiveAt ⟨.pq, s⟩ v.toNat ≤ effectiveAt ⟨.pq, t⟩ v.toNat + _
  omega

/-! ## The premises of the honest core quorum, from the window sums

The run-level sums of task 459 enter as named predicates, so its lemmas replace them unchanged.

Each takes a tail from `x` that ends by epoch `x + 2`, and its replay.

It bounds a sum over a set `S` of at most `K` members by a constant. -/

/-- Task 459's `Run.penalties_sum_le`, unslashed form: the penalties of `S` are at most `Pen`.

`S` has at most `K` members, all in the registry of `x`, none slashed at the tail's end. -/
def PenaltiesWithin (config : Config) (checks : SignatureChecks) (x : BeaconState preset .pq)
    (K Pen : Nat) : Prop :=
  ∀ {t : BeaconState preset .pq} (tail : Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩) {high : Nat}
    {events : List (BalanceEvent preset)}, tail.balanceEvents high = .ok events →
    (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
    ∀ S : Finset ValidatorIndex, S.card ≤ K → (∀ v ∈ S, v.toNat < x.validators.data.size) →
      (∀ v ∈ S, ∀ w, t.validators.data[v.toNat]? = some w → w.slashed = false) →
      ∑ v ∈ S, StakeFall.penalties v.toNat events ≤ Pen

/-- The partial withdrawals paid to `S` are at most `Par`. -/
def PartialsWithin (config : Config) (checks : SignatureChecks) (x : BeaconState preset .pq)
    (K Par : Nat) : Prop :=
  ∀ {t : BeaconState preset .pq} (tail : Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩) {high : Nat}
    {events : List (BalanceEvent preset)}, tail.balanceEvents high = .ok events →
    (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
    ∀ S : Finset ValidatorIndex, S.card ≤ K → ∑ v ∈ S, StakeFall.partials v.toNat events ≤ Par

/-- The credits of `S` are at most `Cred`.

They are every balance increase that the replay books, so they include block rewards.

Those are the proposer's rewards for attestations and the rewards of a slashing's reporter.

It asks only of tails that end with no honest validator slashed. -/
def CreditsWithin (config : Config) (checks : SignatureChecks) (x : BeaconState preset .pq)
    (honest : Finset ValidatorIndex) (K Cred : Nat) : Prop :=
  ∀ {t : BeaconState preset .pq} (tail : Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩) {high : Nat}
    {events : List (BalanceEvent preset)}, tail.balanceEvents high = .ok events →
    (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
    HonestUnslashed honest t →
    ∀ S : Finset ValidatorIndex, S.card ≤ K → ∑ v ∈ S, StakeFall.credits v.toNat events ≤ Cred

/-- `CreditsWithin` for validators whose exit epoch is the tail's last epoch or later.

The deposit churn does not limit deposits to a validator that can withdraw.

So a bound on every set must also cover all such deposits, and this one need not.

A core member exits after that epoch, so the honest core quorum needs only this form.

The replay is the one through the epoch after `x`'s, which covers every such tail.

`coreCreditsWithin_card` and `coreCreditsWithin_of_reserves` prove it on a run from genesis. -/
def CoreCreditsWithin (config : Config) (checks : SignatureChecks) (x : BeaconState preset .pq)
    (honest : Finset ValidatorIndex) (K Cred : Nat) : Prop :=
  ∀ {t : BeaconState preset .pq} (tail : Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩)
    {events : List (BalanceEvent preset)},
    tail.balanceEvents ((getCurrentEpoch x).toNat + 1) = .ok events →
    (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
    HonestUnslashed honest t →
    ∀ S : Finset ValidatorIndex, S.card ≤ K →
      (∀ v ∈ S, ∃ w, t.validators.data[v.toNat]? = some w ∧
        (getCurrentEpoch t).toNat ≤ w.exitEpoch.toNat) →
      ∑ v ∈ S, StakeFall.credits v.toNat events ≤ Cred

/-- A bound on the credits of every set bounds those of the validators that exit late enough. -/
theorem CreditsWithin.core {x : BeaconState preset .pq} {honest : Finset ValidatorIndex}
    {K Cred : Nat} (credits : CreditsWithin config checks x honest K Cred) :
    CoreCreditsWithin config checks x honest K Cred :=
  fun tail _ replayed within clean S card _ => credits tail replayed within clean S card

/-- **From PQ, `PenaltiesWithin` on a run from genesis.**

It follows from task 459's `Run.penalties_sum_le_of_room`.

The window is at most two epochs, so its penalties are at most two epoch prices read at two.

The scores at `x` are at most `bound`, and the eligible weight of `K` positions is at most `E`.

The registry of `x` leaves room for the deposits up to `horizon`, two epochs or more past `x`.

At each state until epoch `x + 2` the base-reward total is at least `T > 0`.

There the previous set has at most `U ≥ 1` candidates a seat. -/
theorem penaltiesWithin_of_genesis {g : ForkedBeaconState preset} {x : BeaconState preset .pq}
    -- A run from a genesis state reaches `x`.
    (genesis : Genesis config checks g) (history : Run config checks g ⟨.pq, x⟩)
    -- An exit takes effect after the seeds that are already fixed.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The registry has room for the deposits until `horizon`, two epochs or more past `x`.
    {horizon : Epoch} (room : AnchorRegistryRoom preset x horizon)
    (inHorizon : (getCurrentEpoch x).toNat + 2 ≤ horizon.toNat)
    -- The scores at `x` are at most `bound`. The next four premises end at epoch `x + 2`.
    {K bound E O T U : Nat} (scored : ScoresAtMost bound ⟨.pq, x⟩) (positive : 0 < T)
    -- Any `K` validators have an eligible weight of at most `E`.
    (weight : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∀ S : Finset ValidatorIndex, S.card ≤ K →
        ∑ v ∈ S, Apriori.Internal.eligibleWeight m.state v.toNat ≤ E)
    -- They weigh at most `O` in the previous orbit.
    (orbitLe : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∀ S : Finset ValidatorIndex, S.card ≤ K → ∀ (late : .pq ≤ m.fork) set,
        getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
          orbitWeight m.state set (S.image UInt64.toNat) ≤ O)
    -- The total stake that sets the base reward is at least `T`.
    (floor : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    -- The previous orbit was drawn from at most `U` candidates a seat.
    (uplift : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∀ (late : .pq ≤ m.fork) set,
        getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
          set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    -- Then `K` unslashed validators pay at most two epoch prices.
    PenaltiesWithin config checks x K (2 * epochPenaltyPrice preset config E O T U bound 2) := by
  intro t tail high events replayed within S card inside unslashed
  -- A state from which the tail goes on is in the window too.
  have early : ∀ {m : ForkedBeaconState preset}, Run config checks m ⟨.pq, t⟩ →
      (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch x).toNat + 2 := fun rest =>
    Nat.le_trans (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)) within
  have sum := Run.penalties_sum_le_of_room genesis history tail lookahead room
    (UInt64.le_iff_toNat_le.mpr (by omega)) replayed S inside (fun v member flagged => by
      unfold slashedFlagAt at flagged
      obtain ⟨w, found, isSlashed⟩ := Option.map_eq_some_iff.mp flagged
      rw [unslashed v member w found] at isSlashed
      cases isSlashed)
    scored positive (fun pre rest _ => weight pre (early rest) S card)
    (fun pre rest _ => orbitLe pre (early rest) S card)
    (fun pre rest _ => floor pre (early rest)) (fun pre rest _ => uplift pre (early rest))
  have epochs : epochAt (⟨.pq, t⟩ : ForkedBeaconState preset) -
      epochAt (⟨.pq, x⟩ : ForkedBeaconState preset) ≤ 2 := by
    simp only [epochAt]
    omega
  exact sum.trans (Nat.mul_le_mul epochs (epochPenaltyPrice_monotone E O T U bound epochs))

/-- **From PQ, `PenaltiesWithin` with `E` from the caps and `O` from the orbit's size.**

On a run from genesis each eligible weight is at most the cap, so `E` is `K` caps.

The previous orbit has at most `ORBIT_SIZE` members, so `O` is `ORBIT_SIZE` caps.

That is task 459's `eligibleWeight_le_max`. -/
theorem penaltiesWithin_card {g : ForkedBeaconState preset} {x : BeaconState preset .pq}
    -- A run from a genesis state reaches `x`.
    (genesis : Genesis config checks g) (history : Run config checks g ⟨.pq, x⟩)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- Balances from `x` on are within Izar's maximum only if that is at least Electra's.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- An exit takes effect after the seeds that are already fixed.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The registry has room for the deposits until `horizon`, two epochs or more past `x`.
    {horizon : Epoch} (room : AnchorRegistryRoom preset x horizon)
    (inHorizon : (getCurrentEpoch x).toNat + 2 ≤ horizon.toNat)
    -- The scores at `x` are at most `bound`. The next two premises end at epoch `x + 2`.
    {K bound T U : Nat} (scored : ScoresAtMost bound ⟨.pq, x⟩) (positive : 0 < T)
    -- The total stake that sets the base reward is at least `T`.
    (floor : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    -- The previous orbit was drawn from at most `U` candidates a seat.
    (uplift : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m →
      (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∀ (late : .pq ≤ m.fork) set,
        getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
          set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    -- Then `K` unslashed validators pay at most two epoch prices.
    PenaltiesWithin config checks x K
      (2 * epochPenaltyPrice preset config (K * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
        (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T U bound 2) := by
  -- Each eligible weight of a state from `x` is at most the cap.
  have capped : ∀ {m : ForkedBeaconState preset}, Run config checks ⟨.pq, x⟩ m → ∀ j,
      Apriori.Internal.eligibleWeight m.state j ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat :=
    fun run j => eligibleWeight_le_max genesis (history.append run) caps (fun _ => raised)
      (fork_le_of_chainSteps run.chainSteps) j
  intro t tail
  refine penaltiesWithin_of_genesis (K := K) (E := K * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
    (O := config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) genesis history
    lookahead room inHorizon scored positive (fun {m} run _ S card => ?_)
    (fun {m} run _ S _ late set read => orbitWeight_le_orbitSize genesis (history.append run) caps
      (fun _ => raised) late read _) floor uplift tail
  · calc ∑ v ∈ S, Apriori.Internal.eligibleWeight m.state v.toNat
        ≤ ∑ _v ∈ S, preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat :=
          Finset.sum_le_sum fun v _ => capped run _
      _ = S.card * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ K * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := Nat.mul_le_mul_right _ card

/-- The opening deficits of the registry positions of `x`. -/
noncomputable def positionsDeficit (x : ForkedBeaconState preset) : Nat :=
  ∑ i ∈ Finset.range x.state.validators.data.size, openingDeficitAt x i

/-- Within the hysteresis bands, as at the first state of an epoch, those deficits are zero. -/
theorem positionsDeficit_eq_zero_of_hysteresis {x : ForkedBeaconState preset}
    (held : Hysteresis x.state) (matched : BalancesMatch x.state) : positionsDeficit x = 0 :=
  Finset.sum_eq_zero fun i _ => by
    have down := StakeFall.effectiveAt_le_of_hysteresis held matched i
    unfold openingDeficitAt
    omega

/-- A sum over validator indices within `n` is at most the sum over the positions below `n`. -/
theorem sum_toNat_le_range {S : Finset ValidatorIndex} {n : Nat} (f : Nat → Nat)
    (inside : ∀ v ∈ S, v.toNat < n) : ∑ v ∈ S, f v.toNat ≤ ∑ i ∈ Finset.range n, f i := by
  rw [← Finset.sum_image (g := UInt64.toNat) (fun a _ b _ same => UInt64.toNat_inj.mp same)]
  refine Finset.sum_le_sum_of_subset fun i member => ?_
  obtain ⟨v, inS, rfl⟩ := Finset.mem_image.mp member
  exact Finset.mem_range.mpr (inside v inS)

/-- A subset of a core within the sizes has at most `CORE_SIZE` members. -/
theorem card_le_coreSize {t : BeaconState preset .pq} (sized : AttestingSetsSized config t)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet)
    {S : Finset ValidatorIndex} (sub : S ⊆ attestingSet.core.data.toList.toFinset) :
    S.card ≤ config.CORE_SIZE.toNat := by
  have size := (sized (by decide) _ attestingSet read).1
  have list := List.toFinset_card_le attestingSet.core.data.toList
  rw [Array.length_toList] at list
  exact (Finset.card_le_card sub).trans (list.trans size)

/-- From genesis, `MIN_SEED_LOOKAHEAD = 1` and `2 ≤ MAX_SEED_LOOKAHEAD` order the lookaheads. -/
theorem lookahead_order (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) :
    preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := by
  rw [lookahead]
  exact seedLookahead

/-- **The premise `subsetRises` of `quorum_of_genesis_top`, from the window sums.**

`R` is the credits `Cred`, the window term of `CORE_SIZE` members and `x`'s surplus.

The surplus counts only validators below their maximum (`belowCapSurplus`).

From PQ the maximum of a validator does not change, and at the maximum it cannot rise. -/
theorem subsetRises_of_sums (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    -- An exit takes effect at least two epochs later.
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The increment is at most the upward band.
    (bands : preset.IncrementWithinUpwardBand) {g : ForkedBeaconState preset}
    -- The run from genesis starts at `g`.
    (genesis : Genesis (config := config) (checks := checks) g) {x : BeaconState preset .pq}
    -- It reaches `x`.
    (history : Run config checks g ⟨.pq, x⟩) {honest : Finset ValidatorIndex} {Cred : Nat}
    -- A core's size of validators that exit in the last epoch or later gains at most `Cred`.
    (credits : CoreCreditsWithin config checks x honest config.CORE_SIZE.toNat Cred) :
    -- Then each part of the core rises by at most the sum of these terms.
    ∀ (s u : BeaconState preset .pq), Nonempty (Run config checks ⟨.pq, x⟩ ⟨.pq, s⟩) →
      Nonempty (Run config checks ⟨.pq, s⟩ ⟨.pq, u⟩) →
      (getCurrentEpoch u).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest u →
      ∀ attestingSet : AttestingSet preset,
        getAttestingSet u (by decide) (getCurrentEpoch u) = .ok attestingSet →
      ∀ S ⊆ attestingSet.core.data.toList.toFinset,
        stake (fun v => balanceAt u v.toNat) S ≤ stake (fun v => balanceAt s v.toNat) S +
          (Cred + config.CORE_SIZE.toNat * StakeFall.windowTerm preset +
            belowCapSurplus (⟨.pq, x⟩ : ForkedBeaconState preset)) := by
  intro s u ⟨pre⟩ ⟨rest⟩ within clean attestingSet read S sub
  have order := lookahead_order lookahead seedLookahead
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  have reach := history.append (pre.append rest)
  have sets : AttestingSetsWellFormed u := reach.attestingSetsWellFormed order (.of_lt early _)
  have sized : AttestingSetsSized config u := reach.attestingSetsSized_of_lt early
  have card := card_le_coreSize sized read sub
  have epochXS : (getCurrentEpoch x).toNat ≤ (getCurrentEpoch s).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  obtain ⟨events, replayed, -⟩ :=
    history.balanceEvents_bounded (pre.append rest) genesis ((getCurrentEpoch x).toNat + 1)
  have rise := subsetRise_le_charges genesis history pre rest bands seedLookahead sets
    (by omega) (by omega) replayed read sub
  -- Each member of the core of `u` is a position of `x`'s registry.
  have inside : ∀ v ∈ S, v.toNat < x.validators.data.size := fun v member =>
    (pre.append rest).core_lt_size seedLookahead sets within read (by simpa using sub member)
  have creditSum := credits (pre.append rest) replayed within clean S card fun v member =>
    core_exit_late sets read (by simpa using sub member)
  have surplus : ∑ v ∈ S, belowCapSurplusAt (⟨.pq, x⟩ : ForkedBeaconState preset) v.toNat ≤
      belowCapSurplus (⟨.pq, x⟩ : ForkedBeaconState preset) :=
    sum_toNat_le_range _ inside
  have mulW := Nat.mul_le_mul_right (StakeFall.windowTerm preset) card
  unfold subsetRiseCharges at rise
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at rise
  omega

/-- **The premise `falls` of `quorum_of_genesis_top`, from the window sums.**

`F` is the penalties `Pen`, the partials `Par`, and the deficits of `x`.

It adds the window term of each of `CORE_SIZE` members.

The honest members are unslashed at the later state, and `x` has the registry room. -/
theorem falls_of_sums (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    -- An exit takes effect at least two epochs later.
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The increment is at most the upward band.
    (bands : preset.IncrementWithinUpwardBand) {g : ForkedBeaconState preset}
    -- The run from genesis starts at `g`.
    (genesis : Genesis (config := config) (checks := checks) g) {x : BeaconState preset .pq}
    -- It reaches `x`.
    (history : Run config checks g ⟨.pq, x⟩) (honest : Finset ValidatorIndex)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The registry of `x` has room for the deposits of the next two epochs.
    (room : AnchorRegistryRoom preset x (getCurrentEpoch x + 2))
    -- A core's size of unslashed validators pays at most `Pen` in penalties.
    {Pen Par : Nat} (penalties : PenaltiesWithin config checks x config.CORE_SIZE.toNat Pen)
    -- A core's size of validators withdraws at most `Par` in part.
    (partials : PartialsWithin config checks x config.CORE_SIZE.toNat Par) :
    -- Then the honest members of the core fall by at most the sum of these terms.
    ∀ (s u : BeaconState preset .pq), Nonempty (Run config checks ⟨.pq, x⟩ ⟨.pq, s⟩) →
      Nonempty (Run config checks ⟨.pq, s⟩ ⟨.pq, u⟩) →
      (getCurrentEpoch u).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest u →
      ∀ attestingSet : AttestingSet preset,
        getAttestingSet u (by decide) (getCurrentEpoch u) = .ok attestingSet →
        stake (fun v => balanceAt s v.toNat) (honest.filter (· ∈ attestingSet.core.data)) ≤
          stake (fun v => balanceAt u v.toNat) (honest.filter (· ∈ attestingSet.core.data)) +
            (Pen + Par + config.CORE_SIZE.toNat * StakeFall.windowTerm preset +
              positionsDeficit (⟨.pq, x⟩ : ForkedBeaconState preset)) := by
  intro s u ⟨pre⟩ ⟨rest⟩ within clean attestingSet read
  set S := honest.filter (· ∈ attestingSet.core.data) with hS
  have order := lookahead_order lookahead seedLookahead
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  have reach := history.append (pre.append rest)
  have sets : AttestingSetsWellFormed u := reach.attestingSetsWellFormed order (.of_lt early _)
  have sized : AttestingSetsSized config u := reach.attestingSetsSized_of_lt early
  have inCore : ∀ v ∈ S, v ∈ attestingSet.core.data := fun v member =>
    (Finset.mem_filter.mp member).2
  have card := card_le_coreSize sized read (S := S) fun v member => by
    simpa using inCore v member
  have epochXS : (getCurrentEpoch x).toNat ≤ (getCurrentEpoch s).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
  have horizon : (getCurrentEpoch u).toNat ≤ (getCurrentEpoch x + 2).toNat := by
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by
        have succ := getCurrentEpoch_succ_lt_farFuture twoSlots x
        have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
        omega)]
    exact within
  obtain ⟨events, replayed, -⟩ :=
    history.balanceEvents_bounded (pre.append rest) genesis ((getCurrentEpoch x).toNat + 1)
  have fall := subsetFall_le_charges genesis history pre rest caps bands seedLookahead sets
    within room horizon (by omega) replayed read inCore
  have inside : ∀ v ∈ S, v.toNat < x.validators.data.size := fun v member =>
    (pre.append rest).core_lt_size seedLookahead sets within read (inCore v member)
  have penaltySum := penalties (pre.append rest) replayed within S card inside fun v member =>
    clean v (Finset.mem_filter.mp member).1
  have partialSum := partials (pre.append rest) replayed within S card
  have deficit : ∑ v ∈ S, openingDeficitAt (⟨.pq, x⟩ : ForkedBeaconState preset) v.toNat ≤
      positionsDeficit (⟨.pq, x⟩ : ForkedBeaconState preset) :=
    sum_toNat_le_range _ inside
  have mulW := Nat.mul_le_mul_right (StakeFall.windowTerm preset) card
  unfold subsetFallCharges at fall
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul] at fall
  omega

/-- **The honest core quorum for light cores, from the credits of its core members only.**

This is `quorum_of_genesis_sums` with `CoreCreditsWithin` in place of `CreditsWithin`.

`coreCreditsWithin_card` and `coreCreditsWithin_of_reserves` give it on a run from genesis.

The deposit churn does not limit deposits to a validator that can withdraw.

`CreditsWithin` must cover those deposits, and `CoreCreditsWithin` need not.

The other terms and premises are those of `quorum_of_genesis_sums`. -/
theorem quorum_of_genesis_sums_of_coreCredits (caps : CapOrder preset)
    -- Balances at `x` are within Izar's maximum only if that is at least Electra's.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- Seeds are fixed one epoch ahead, and the ring of attesting sets holds three epochs.
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    -- An exit takes effect at least two epochs later.
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The increment is at most the upward band, and an epoch has at least two slots.
    (bands : preset.IncrementWithinUpwardBand) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config .bls g)
    {x : BeaconState preset .pq} (shared : Run config .bls g ⟨.pq, x⟩)
    -- These are the honest validators.
    (honest : Finset ValidatorIndex)
    -- The registry of `x` has room for the deposits of the next two epochs.
    (room : AnchorRegistryRoom preset x (getCurrentEpoch x + 2))
    {Cred Pen Par R F : Nat}
    -- A core's size of validators that exit in the last epoch or later gains at most `Cred`.
    (credits : CoreCreditsWithin config .bls x honest config.CORE_SIZE.toNat Cred)
    -- A core's size of unslashed validators pays at most `Pen` in penalties.
    (penalties : PenaltiesWithin config .bls x config.CORE_SIZE.toNat Pen)
    -- A core's size of validators withdraws at most `Par` in part.
    (partials : PartialsWithin config .bls x config.CORE_SIZE.toNat Par)
    -- `R` covers the credits, the window term and the surplus below the maximum.
    (riseBound : Cred + config.CORE_SIZE.toNat * StakeFall.windowTerm preset +
      belowCapSurplus (⟨.pq, x⟩ : ForkedBeaconState preset) ≤ R)
    -- `F` covers the penalties, the partial withdrawals and what is ready to fall at `x`.
    (fallBound : Pen + Par + config.CORE_SIZE.toNat * StakeFall.windowTerm preset +
      positionsDeficit (⟨.pq, x⟩ : ForkedBeaconState preset) ≤ F)
    -- By the exits booked at `x`, the honest core members are active two epochs later.
    (active : ∀ v ∈ honest.filter
      (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)),
      isActiveAt x (getCurrentEpoch x + 2) v.toNat = true)
    -- At `x` they hold two thirds of the core and a margin for what changes in the two epochs.
    (margin : 2 * stake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) +
        2 * ((x.coreEntryBalance (by decide)).toNat +
          Models.Network.coreEntryChurnCap config preset) + (2 * R + 3 * F) +
        (2 * R + 3 * F + 3 * (topStake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))
          ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
            (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat) + 2 * R +
          (x.coreEntryBalance (by decide)).toNat +
          Models.Network.coreEntryChurnCap config preset)) ≤
      3 * stake (fun v => balanceAt x v.toNat)
        (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)))) :
    -- Then take a run from `x` to one of the two next epochs that slashes none of them.
    --
    -- The honest members outside the last committees hold two thirds of the core there.
    ∀ (t : BeaconState preset .pq) (_ : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      (getCurrentEpoch x).toNat < (getCurrentEpoch t).toNat →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest t →
      ∀ (attestingSet : AttestingSet preset),
        getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet →
      ∀ committees : List (Array ValidatorIndex), (List.range
          (getCommitteeCountPerSlot t (getCurrentEpoch t)).toNat).mapM
        (fun position => getBeaconCommittee t t.slot position.toUInt64) = .ok committees →
      2 * stake (fun index => balanceAt t index.toNat) attestingSet.core.data.toList.toFinset ≤
        3 * stake (fun index => balanceAt t index.toNat)
          (honest.filter (· ∈ attestingSet.core.data) \
            (committees.flatMap Array.toList).toFinset) :=
  quorum_of_genesis_top caps raised lookahead three seedLookahead genesis shared honest
    (fun s u first second within clean set read S sub =>
      (subsetRises_of_sums lookahead seedLookahead bands genesis shared credits
        s u first second within clean set read S sub).trans (Nat.add_le_add_left riseBound _))
    (fun s u first second within clean set read =>
      (falls_of_sums lookahead seedLookahead caps bands genesis shared honest twoSlots room
        penalties partials s u first second within clean set read).trans
        (Nat.add_le_add_left fallBound _))
    active margin

/-- **The honest core quorum for light cores, with its rise and fall premises discharged.**

This is `quorum_of_genesis_top`, with `subsetRises` and `falls` proved from window sums.

They are task 459's sums (`CreditsWithin`, `PenaltiesWithin` and `PartialsWithin`).

`R` bounds the credits, the window term of `CORE_SIZE` members and `x`'s surplus below the maximum.

`F` bounds the penalties, the partials and the window term of `CORE_SIZE` members.

It also bounds the deficits of `x`.

The honest members are unslashed at the state that reads the core.

`x` has the registry room to `e + 2`. -/
theorem quorum_of_genesis_sums (caps : CapOrder preset)
    -- Balances at `x` are within Izar's maximum only if that is at least Electra's.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (bands : preset.IncrementWithinUpwardBand) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config .bls g)
    {x : BeaconState preset .pq} (shared : Run config .bls g ⟨.pq, x⟩)
    (honest : Finset ValidatorIndex)
    (room : AnchorRegistryRoom preset x (getCurrentEpoch x + 2))
    {Cred Pen Par R F : Nat}
    (credits : CreditsWithin config .bls x honest config.CORE_SIZE.toNat Cred)
    (penalties : PenaltiesWithin config .bls x config.CORE_SIZE.toNat Pen)
    (partials : PartialsWithin config .bls x config.CORE_SIZE.toNat Par)
    (riseBound : Cred + config.CORE_SIZE.toNat * StakeFall.windowTerm preset +
      belowCapSurplus (⟨.pq, x⟩ : ForkedBeaconState preset) ≤ R)
    (fallBound : Pen + Par + config.CORE_SIZE.toNat * StakeFall.windowTerm preset +
      positionsDeficit (⟨.pq, x⟩ : ForkedBeaconState preset) ≤ F)
    (active : ∀ v ∈ honest.filter
      (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)),
      isActiveAt x (getCurrentEpoch x + 2) v.toNat = true)
    (margin : 2 * stake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) +
        2 * ((x.coreEntryBalance (by decide)).toNat +
          Models.Network.coreEntryChurnCap config preset) + (2 * R + 3 * F) +
        (2 * R + 3 * F + 3 * (topStake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))
          ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
            (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat) + 2 * R +
          (x.coreEntryBalance (by decide)).toNat +
          Models.Network.coreEntryChurnCap config preset)) ≤
      3 * stake (fun v => balanceAt x v.toNat)
        (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)))) :
    ∀ (t : BeaconState preset .pq) (_ : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      (getCurrentEpoch x).toNat < (getCurrentEpoch t).toNat →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest t →
      ∀ (attestingSet : AttestingSet preset),
        getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet →
      ∀ committees : List (Array ValidatorIndex), (List.range
          (getCommitteeCountPerSlot t (getCurrentEpoch t)).toNat).mapM
        (fun position => getBeaconCommittee t t.slot position.toUInt64) = .ok committees →
      2 * stake (fun index => balanceAt t index.toNat) attestingSet.core.data.toList.toFinset ≤
        3 * stake (fun index => balanceAt t index.toNat)
          (honest.filter (· ∈ attestingSet.core.data) \
            (committees.flatMap Array.toList).toFinset) :=
  quorum_of_genesis_sums_of_coreCredits caps raised lookahead three seedLookahead bands twoSlots
    genesis shared honest room credits.core penalties partials riseBound fallBound active margin

end EthLib.Consensus
