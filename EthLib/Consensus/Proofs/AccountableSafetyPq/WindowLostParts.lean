module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.WindowLost
public import EthLib.Consensus.Proofs.AccountableSafetyPq.WindowSlashings

/-!
# `WindowLost` from the parts of the ring ceiling

`windowLost_of_parts` proves `WindowLost` from the rewards bound `WindowPaid` and `SeatsUplifted`.

It also uses the funding parts K1 (`NewKeysCredited`), K2 (`CreditsFunded`) and K3 (`OrbitKeys`).

`steady_le_losses` bounds the steady stake by the total at `y` and the window's losses.

The flag price fits `paidWithin` (`flagPrice_mul_le`, `le_paidWithin_of_penalties`).

Each slashed steady key pays at most its stake at the slashing over the quotient.

That stake is its reserve at `x` and its credits, so the slashings fit `slashingWithin`.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A positive share of a base and of a share of the rewards fits the whistleblower bound.

`S` whistleblower rewards satisfy `S * (q - 2) ≤ B + R`, so `B + R + S` over `q - 1` fits. -/
theorem div_le_slashingShare {B R S P q m : Nat} (three : 3 ≤ q) (quotients : q - 1 ≤ m)
    (rewards : R ≤ P) (slashings : S * (q - 2) ≤ B + R) :
    (B + R + S) / m ≤ (B + P) / (q - 2) := by
  have smaller : (B + R + S) / m ≤ (B + R + S) / (q - 1) := Nat.div_le_div_left quotients (by omega)
  refine smaller.trans ?_
  -- `(B + R + S) * (q - 2) ≤ (B + P) * (q - 1)`, as `B + R ≤ B + P`.
  have scaled : (B + R + S) * (q - 2) ≤ (B + P) * (q - 1) := by
    have one : (B + R + S) * (q - 2) = (B + R) * (q - 2) + S * (q - 2) := by ring
    have two : (B + P) * (q - 1) = (B + P) * (q - 2) + (B + P) := by
      rw [show q - 1 = q - 2 + 1 by omega, Nat.mul_add, Nat.mul_one]
    have more := Nat.mul_le_mul_right (q - 2) (show B + R ≤ B + P by omega)
    omega
  rw [Nat.le_div_iff_mul_le (by omega)]
  have whole := Nat.div_mul_le_self (B + R + S) (q - 1)
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < q - 1 by omega)
  calc (B + R + S) / (q - 1) * (q - 2) * (q - 1)
      = (B + R + S) / (q - 1) * (q - 1) * (q - 2) := by ring
    _ ≤ (B + R + S) * (q - 2) := Nat.mul_le_mul_right _ whole
    _ ≤ (B + P) * (q - 1) := scaled

/-- A prefix of a tail inherits the ceiling on the strict prefixes of the tail. -/
theorem boundedBefore_append {x m y : ForkedBeaconState preset} {A : Gwei}
    (pre : Run config checks x m) (rest : Run config checks m y)
    (bounded : BoundedBefore (pre.append rest) A) : BoundedBefore pre A := by
  intro c d pre' step' rest' same
  exact bounded pre' step' (rest'.append rest) (by rw [Run.append_assoc, same])

/-- The previous epoch of a state, as a number: the current one less one, or zero. -/
theorem previousEpoch_toNat (s : ForkedBeaconState preset) :
    (getPreviousEpoch s.state).toNat = (getCurrentEpoch s.state).toNat - 1 := by
  unfold getPreviousEpoch
  rw [Uint64.toNat_saturatingSub]
  rfl

/-- **The orbit read in the first two passes from `x` is one that `x` holds.**

Its price is the reserve at `x` of an orbit of the previous or the current epoch of `x`. -/
theorem heldPrice_le {x m : ForkedBeaconState preset} (px : .pq ≤ x.fork) {W A : Nat}
    (after : (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch m.state).toNat)
    (early : (getCurrentEpoch m.state).toNat ≤ (getCurrentEpoch x.state).toNat + 1) :
    orbitSeatPrice config preset x px W A (getPreviousEpoch m.state) ≤
      (stakeSeen config x px).heldOrbits := by
  have prevM := previousEpoch_toNat m
  have prevX := previousEpoch_toNat x
  have held : (getPreviousEpoch m.state).toNat ≤ (getCurrentEpoch x.state).toNat := by omega
  unfold orbitSeatPrice
  simp only [held, ↓reduceIte, stakeSeen]
  rcases Nat.lt_or_ge (getCurrentEpoch m.state).toNat ((getCurrentEpoch x.state).toNat + 1)
    with same | next
  · -- The same epoch as `x`: the orbit of the previous epoch of `x`.
    have equal : getPreviousEpoch m.state = getPreviousEpoch x.state :=
      UInt64.toNat_inj.mp (by omega)
    rw [equal]
    exact Nat.le_add_right _ _
  · -- The next epoch: the orbit of the current epoch of `x`.
    have equal : getPreviousEpoch m.state = getCurrentEpoch x.state :=
      UInt64.toNat_inj.mp (by omega)
    rw [equal]
    exact Nat.le_add_left _ _

/-- The orbit read from the third pass on is drawn after `x`, at the later seat price. -/
theorem latePrice_eq {x m : ForkedBeaconState preset} (px : .pq ≤ x.fork) {W A : Nat}
    (late : (getCurrentEpoch x.state).toNat + 1 < (getCurrentEpoch m.state).toNat) :
    orbitSeatPrice config preset x px W A (getPreviousEpoch m.state) =
      (stakeSeen config x px).seats + entriesWithin config preset (stakeSeen config x px) W A / 2 +
        config.ORBIT_SIZE.toNat * preset.upwardBand := by
  have prevM := previousEpoch_toNat m
  have drawn : ¬ (getPreviousEpoch m.state).toNat ≤ (getCurrentEpoch x.state).toNat := by omega
  unfold orbitSeatPrice
  simp only [drawn, ↓reduceIte]

/-- The orbit weight of a set at an epoch is at most the effective stake of that orbit. -/
theorem orbitWeight_le_positions {m : ForkedBeaconState preset} (pm : .pq ≤ m.fork)
    {epoch : Epoch} {set : AttestingSet preset}
    (read : getAttestingSet m.state pm epoch = .ok set) (S : Finset Nat) :
    orbitWeight m.state set S ≤ ∑ j ∈ orbitPositions m pm epoch, effectiveAt m j := by
  unfold orbitWeight
  rw [← Finset.sum_filter]
  refine le_trans (Finset.sum_le_sum fun j _ => eligibleWeight_le_effectiveAt m j) ?_
  refine Finset.sum_le_sum_of_subset fun j member => ?_
  have listed := (Finset.mem_filter.mp member).2
  unfold orbitPositions
  rw [read]
  exact List.mem_toFinset.mpr listed

/-- The window's slashings of steady keys read a short window: shorter than half the vector. -/
theorem short_of_window {x y : ForkedBeaconState preset} {high : Nat}
    (after : (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch y.state).toNat)
    (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    (short : high + 1 - (getCurrentEpoch x.state).toNat <
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2) :
    (getCurrentEpoch y.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat := by
  have half : (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat =
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 := by
    rw [UInt64.toNat_div]
    rfl
  omega

/-- **The steady keys' slashings fit `slashingWithin`.**

Each slashed steady key pays at most its stake at the slashing over the penalty quotient, once.

That stake is its reserve at `x` and its credits, and the key cannot withdraw at `y`.

So the slashings are at most a sum over the quotient less one.

That sum is the registry, the funded credits, the rewards and the whistleblower rewards.

The whistleblower recurrence gives `slashingWithin`. -/
theorem slashings_le_window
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
    -- The whistleblower quotient less one is at most the minimum slashing penalty quotient.
    (quotients : preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1 ≤
      preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat)
    -- The whistleblower quotient is at least 3.
    (three : 3 ≤ preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)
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
    -- The window is shorter than half the slashings vector.
    (short : high + 1 - (getCurrentEpoch x.state).toNat <
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2)
    {root : Nat}
    -- The rewards fit `paidWithin` at that root.
    (rewards : creditsOf .rewards events ≤ paidWithin config preset (stakeSeen config x px)
      (high + 1 - (getCurrentEpoch x.state).toNat) A root) :
    -- The slashing penalties of the steady keys fit `slashingWithin` at that root.
    ∑ j ∈ steady x, slashingFalls j events ≤ slashingWithin config preset (stakeSeen config x px)
      (high + 1 - (getCurrentEpoch x.state).toNat) A root := by
  have after := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  have shorter : high + 1 - (getCurrentEpoch x.state).toNat <
      preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat := by omega
  have credited := funded caps raised window bands delays delay twoSlots genesis shared tail px py
    high A events fits cover replayed bounded
  have recurrence := slashings_recurrence newKeys caps (by omega) three genesis shared tail px fits
    cover replayed bounded shorter credited
  have indexable := (shared.invariant genesis.invariant).registryIndexable
  set q := preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat
  -- Each steady key pays its stake at the slashing over the quotient, or nothing.
  have each : ∀ j ∈ steady x, slashingFalls j events ≤
      if j ∈ unwithdrawn y then (reserveAt x j + credits j events) / q else 0 := by
    intro j member
    obtain ⟨inside, v, atX, -, unslashed, -⟩ := mem_steady member
    rcases Run.slashingFalls_le_flip genesis shared tail px caps (fun _ => raised) (by omega)
        (short_of_window after cover short) replayed atX unslashed
        (Nat.lt_of_lt_of_le inside indexable) with zero | ⟨a, b, step, contained, flip, le⟩
    · rw [zero]
      exact Nat.zero_le _
    · have slashed := newlySlashed_mem_unwithdrawn tail px caps (by omega) cover shorter step
        contained (i := j) (by simpa [slashFlip] using flip)
      have stake := newlySlashed_effective_le newKeys genesis shared tail px fits cover replayed
        bounded step contained j
      simp only [slashed, ↓reduceIte]
      exact le.trans (Nat.div_le_div_right stake)
  have summed := Finset.sum_le_sum each
  rw [← Finset.sum_filter] at summed
  have divided := Apriori.Internal.sum_div_le ((steady x).filter (· ∈ unwithdrawn y))
    (fun j => reserveAt x j + credits j events) q
  have reserves := reserve_sum_le_registry (config := config) px
    (shared.invariant genesis.invariant).balancesMatch ((steady x).filter (· ∈ unwithdrawn y))
  have creditsLe : ∑ j ∈ (steady x).filter (· ∈ unwithdrawn y), credits j events ≤
      ∑ j ∈ unwithdrawn y, credits j events :=
    Finset.sum_le_sum_of_subset fun j member => (Finset.mem_filter.mp member).2
  rw [Finset.sum_add_distrib] at divided
  have total := Nat.div_le_div_right (c := q) (show
    ∑ j ∈ (steady x).filter (· ∈ unwithdrawn y), reserveAt x j +
        ∑ j ∈ (steady x).filter (· ∈ unwithdrawn y), credits j events ≤
      (stakeSeen config x px).registry + fundedWithin config preset (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) A +
        creditsOf .rewards events + creditsOf .slashings events by omega)
  have share := div_le_slashingShare (m := q) three quotients rewards recurrence
  unfold slashingWithin
  omega

/-- **`WindowLost` from the parts.**

The steady stake at `x`, net of the leak, is the total at `y` and the window's losses.

`steady_le_losses` gives this.

The exits and partial withdrawals fit what the kept stake takes off (`exits_le_window`).

The flag price fits `paidWithin` and the slashings fit `slashingWithin`. -/
theorem windowLost_of_parts
    -- S5 and S6: the floor on the total bounds the rewards and whistleblower payments.
    (paid : WindowPaid config checks preset)
    -- K1: a key created after the window starts counts at most its credits since.
    (newKeys : NewKeysCredited config checks preset)
    -- K2: keys that cannot withdraw yet are credited at most what the window funds and pays.
    (funded : CreditsFunded config checks preset)
    -- K3: an orbit member counts at most the price of its seat and its credits.
    (orbitKeys : OrbitKeys config checks preset)
    -- S4: each later orbit has a bounded number of candidates per seat.
    (seats : SeatsUplifted config checks preset)
    -- The Electra cap is at most the Izar cap.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The preset has the seed lookaheads and the set window that the PQ rules need.
    (window : RingWindow preset)
    -- The withdrawability delays of the configuration fit the upgrade to PQ.
    (delays : config.UpgradeDelayFits)
    -- The withdrawability delay is at least one epoch.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The whistleblower quotient is at least 3.
    (three : 3 ≤ preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)
    -- The inactivity score bias and the inactivity penalty quotient are positive.
    (positive : 0 < config.INACTIVITY_SCORE_BIAS.toNat *
      preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat) :
    -- `WindowLost` holds for the preset and the configuration.
    WindowLost config checks preset := by
  intro quotients caps bands order windowBands g x y genesis shared tail px py high A events fits
    cover replayed bounded
  dsimp only
  intro within T enough floor total totalOk
  set W := high + 1 - (getCurrentEpoch x.state).toNat with hW
  set o := stakeSeen config x px with ho
  have after := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps tail.chainSteps)
  by_cases late : preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 ≤ W
  · rw [keptBeforeFlags_late late]
    exact Nat.zero_le _
  have short : W < preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat / 2 := by omega
  -- The floor on the total is positive, since its root passes what the payments use up.
  have rootPos : 0 < Nat.sqrt T := by
    have : 0 < rootSpend config preset o W := by
      unfold rootSpend
      exact Nat.succ_pos _
    omega
  have positiveT : 0 < T := by
    rcases Nat.eq_zero_or_pos T with zero | pos
    · rw [zero, Nat.sqrt_zero] at rootPos
      omega
    · exact pos
  -- The window's payments.
  obtain ⟨rewardsLe, -⟩ := paid genesis shared tail px py high A events fits cover replayed
    bounded (by omega) T enough floor
  have credited := funded caps raised window bands delays delay twoSlots genesis shared tail px py
    high A events fits cover replayed bounded
  have recurrence := slashings_recurrence newKeys caps (by omega) three genesis shared tail px fits
    cover replayed bounded (by omega) credited
  -- The total at `y` is the active stake there.
  have totalStake : getTotalActiveStake y.state = .ok total := by
    obtain ⟨yf, ys⟩ := y
    have : yf = .pq := fork_eq_pq_of_le py
    subst this
    simpa [getBaseRewardTotal] using totalOk
  -- The weights the flag penalties read at each step, from the parts.
  have prefixEvents : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∃ before, pre.balanceEvents high = .ok before := fun pre rest same =>
    let ⟨before, ok, _⟩ := Run.balanceEvents_prefix pre rest high events (same ▸ replayed)
    ⟨before, ok⟩
  have weight : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∑ j ∈ steady x, Apriori.Internal.eligibleWeight m.state j ≤
        o.registry + fundedWithin config preset o W A + creditsOf .rewards events +
          creditsOf .slashings events := by
    intro m pre rest same
    obtain ⟨before, beforeOk⟩ := prefixEvents pre rest same
    refine le_trans (Finset.sum_le_sum_of_subset fun j member => ?_)
      (eligibleWeight_le_funded newKeys funded caps raised window bands delays delay twoSlots
        genesis shared tail px fits cover replayed bounded pre rest same.symm beforeOk)
    exact Finset.mem_range.mpr (Nat.lt_of_lt_of_le (mem_steady member).1
      (registryGrows_of_chainSteps pre.chainSteps))
  have orbitAt : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        orbitWeight m.state set (steady x) ≤
          orbitSeatPrice config preset x px W A (getPreviousEpoch m.state) +
            fundedWithin config preset o W A + creditsOf .rewards events +
              creditsOf .slashings events := by
    intro m pre rest same late set read
    obtain ⟨before, beforeOk⟩ := prefixEvents pre rest same
    exact (orbitWeight_le_positions late read (steady x)).trans
      (orbitEffective_le_price funded orbitKeys caps raised window bands delays delay twoSlots
        window.seedRoom genesis shared tail px py fits cover replayed bounded pre rest same.symm
        late beforeOk _ (.inl rfl))
  have orbitHeld : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → epochAt m ≤ epochAt x + 1 →
      ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        orbitWeight m.state set (steady x) ≤
          o.heldOrbits + fundedWithin config preset o W A + creditsOf .rewards events +
            creditsOf .slashings events := by
    intro m pre rest same early late set read
    have price : orbitSeatPrice config preset x px W A (getPreviousEpoch m.state) ≤
        o.heldOrbits := heldPrice_le px
      (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)) early
    have := orbitAt pre rest same late set read
    omega
  have orbitLate : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → epochAt x + 1 < epochAt m →
      ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        orbitWeight m.state set (steady x) ≤
          o.seats + entriesWithin config preset o W A / 2 +
            config.ORBIT_SIZE.toNat * preset.upwardBand + fundedWithin config preset o W A +
              creditsOf .rewards events + creditsOf .slashings events := by
    intro m pre rest same drawn late set read
    have price : orbitSeatPrice config preset x px W A (getPreviousEpoch m.state) =
        o.seats + entriesWithin config preset o W A / 2 +
          config.ORBIT_SIZE.toNat * preset.upwardBand := latePrice_eq px drawn
    have := orbitAt pre rest same late set read
    omega
  have uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ upliftWithin config preset o W * set.orbit.data.size := by
    intro m pre rest same late set read
    obtain ⟨before, beforeOk⟩ := prefixEvents pre rest same
    have coverM : (getCurrentEpoch m.state).toNat ≤ high + 1 := Nat.le_trans
      (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)) cover
    exact seats genesis shared pre px late high A before fits coverM beforeOk
      (boundedBefore_append pre rest (same ▸ bounded)) _ set read
  -- The churns of each step are those at `A`.
  obtain ⟨exitRates, consolidationRates⟩ := BoundedBefore.rates order bounded
  have scored := scoresAtMost_maxScore (config := config) px
  -- The flag price fits the rewards bound.
  --
  -- The payments, read through the abbreviations of the window.
  have rewardsAt : creditsOf .rewards events ≤ paidWithin config preset o W A (Nat.sqrt T) :=
    rewardsLe
  have recurrenceAt : creditsOf .slashings events *
      (preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 2) ≤
      o.registry + fundedWithin config preset o W A + creditsOf .rewards events := recurrence
  have flagsLe := le_paidWithin_of_penalties (by omega) enough
    (flagPrice_mul_le (T := T) (R := creditsOf .rewards events) (S := creditsOf .slashings events)
      (k := epochAt y - epochAt x) (by simp only [epochAt]; omega)
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
    rewardsLe (by omega)
  have slashingsLe := slashings_le_window newKeys funded caps raised window bands delays delay
    twoSlots quotients three genesis shared tail px py fits cover replayed bounded short rewardsLe
  have steadyLe : o.steady ≤ o.steadyEffective := by
    simp only [ho, stakeSeen]
    exact Finset.sum_le_sum fun j _ => Nat.min_le_left _ _
  have bandsLe : (steady x).card * preset.upwardBand ≤
      2 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat * o.steadyCount := by
    have band : preset.upwardBand ≤ 2 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
      unfold StakeFall.windowTerm at windowBands
      omega
    show (steady x).card * preset.upwardBand ≤
      2 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat * (steady x).card
    calc (steady x).card * preset.upwardBand
        ≤ (steady x).card * (2 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat) :=
          Nat.mul_le_mul_left _ band
      _ = 2 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat * (steady x).card := Nat.mul_comm _ _
  -- The steady stake from the losses, at the leak term below the quotient.
  have mainLe := fun (small : leakSum config o.maxScore W <
      config.INACTIVITY_SCORE_BIAS.toNat * preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat) =>
    steady_le_losses window twoSlots genesis caps raised bands shared tail px within cover
      replayed _ _ exitRates consolidationRates (b := o.maxScore)
      (L := leakSum config o.maxScore W) scored
      (leakSum_mono (by simp only [epochAt]; omega)) (le_of_lt small) positiveT weight orbitHeld
      orbitLate floor uplift totalStake
  -- The kept stake from the losses.
  exact kept_le_of_losses (count := (steady x).card) positive short steadyLe mainLe
    (by omega) bandsLe (exits_le_window window px cover A) flagsLe slashingsLe

end EthLib.Consensus.DirectSafety
