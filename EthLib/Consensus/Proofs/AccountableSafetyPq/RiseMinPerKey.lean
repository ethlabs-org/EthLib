module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.CapRise
public import EthLib.Consensus.Proofs.AccountableSafetyPq.InactivityPerKey
public import EthLib.Consensus.Proofs.AccountableSafetyPq.TailQueuesPricing

/-!
# Proofs: the rise side priced per key

This is pq-orbit-swarm task 505.

Each key pays the smaller of its credit form and its headroom form.

The credit form charges the conversion excess in place of the rise of the cap.
-/

@[expose] public section

namespace EthLib.Consensus

open Base DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The credit form without a cap allowance -/

/-- **`window_rise_of_surplus` with the conversion excess in place of the rise of the cap.**

Below its cap the rise is at most its credits, the window term and `d`, as there.

At a cap that stays the rise is 0 (`StakeFall.window_rise_at_cap`).

At a cap that changes, the cap at `R` is the activation balance (`capAt_eq_min_of_rise`).

The balance at `y` is then within it, the conversion excess and the credits.

That is task 457's `actualBalanceAt_le_of_converted`. -/
theorem window_rise_of_excess {g R y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g R) (seg : Run config checks R y) (pq : .pq ≤ R.fork)
    (caps : CapOrder preset) {i d : Nat} (insideR : i < R.state.validators.data.size)
    (atR : effectiveAt R i < StakeFall.capAt R i →
      actualBalanceAt R i ≤ effectiveAt R i + preset.upwardBand + d)
    (atY : Hysteresis y.state) {high : Nat} (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : seg.balanceEvents high = .ok events) :
    effectiveAt y i ≤ effectiveAt R i + StakeFall.credits i events + StakeFall.windowTerm preset +
      d + conversionExcess i seg := by
  by_cases below : effectiveAt R i < StakeFall.capAt R i
  · have rise := window_rise_of_surplus genesis history seg pq caps atR atY cover replayed
    have capped := StakeFall.effectiveAt_le_capAt genesis (history.append seg) caps i
    have up := atR below
    have ledger := StakeFall.run_level seg pq cover replayed i
    have matchedY := ((history.append seg).invariant genesis.invariant).balancesMatch
    have down := StakeFall.effectiveAt_le_of_hysteresis atY matchedY i
    unfold StakeFall.windowTerm
    omega
  by_cases same : StakeFall.capAt y i = StakeFall.capAt R i
  · have capped := StakeFall.window_rise_at_cap genesis history seg caps (Nat.le_of_not_lt below)
    omega
  have atMin := capAt_eq_min_of_rise seg caps (Nat.le_trans (by decide) pq) insideR same
  have converted := actualBalanceAt_le_of_converted genesis history pq i seg cover replayed same
  have matchedY := ((history.append seg).invariant genesis.invariant).balancesMatch
  have down := StakeFall.effectiveAt_le_of_hysteresis atY matchedY i
  unfold StakeFall.windowTerm
  omega

/-- **`position_rise` with the conversion excess in place of the rise of the cap since `x`.**

A position rises from a state `m` of the tail to its end `u` by at most these charges.

They are its credits in the tail's replay, the window term, its opening surplus at `x`.

They add its conversion excess over the tail. -/
theorem position_rise_excess {g x m u : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (pre : Run config checks x m) (rest : Run config checks m u)
    (pq : .pq ≤ x.fork) (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    {i : Nat} (insideM : i < m.state.validators.data.size)
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    (replayed : (pre.append rest).balanceEvents high = .ok events) :
    effectiveAt u i ≤ effectiveAt m i + StakeFall.credits i events + StakeFall.windowTerm preset +
      openingSurplusAt x i + conversionExcess i (pre.append rest) := by
  have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
  by_cases laterU : getCurrentEpoch m.state < getCurrentEpoch u.state
  swap
  · -- In one epoch the effective balance stays.
    have same : getCurrentEpoch u.state = getCurrentEpoch m.state :=
      UInt64.le_antisymm (UInt64.not_lt.mp laterU) (currentEpoch_le_of_chainSteps rest.chainSteps)
    have kept : effectiveAt u i = effectiveAt m i := rest.effectiveKept_of_same_epoch same i insideM
    omega
  -- The tail enters the epoch of `u` at `Ru`, where the bands hold.
  obtain ⟨u', Ru, r1, okU, r2, splitR, enteredU, epochRu⟩ := rest.lastEpochEntry laterU
  have pqU' : .pq ≤ u'.fork := Nat.le_trans pqM (fork_le_of_chainSteps r1.chainSteps)
  have atY := StakeFall.hysteresis_of_pq_boundary okU pqU' bands enteredU
  have insideRu : i < Ru.state.validators.data.size :=
    Nat.lt_of_lt_of_le insideM (registryGrows_of_chainSteps (r1.snoc (.slot okU)).chainSteps)
  have keptU : effectiveAt u i = effectiveAt Ru i :=
    r2.effectiveKept_of_same_epoch epochRu.symm i insideRu
  have coverRu : (getCurrentEpoch Ru.state).toNat ≤ high + 1 := by rw [epochRu]; exact cover
  by_cases laterM : getCurrentEpoch x.state < getCurrentEpoch m.state
  · -- The epoch of `m` starts at `Rm` inside the tail, where the bands hold.
    obtain ⟨m', Rm, p1, okM, p2, splitP, enteredM, epochRm⟩ := pre.lastEpochEntry laterM
    have pqM' : .pq ≤ m'.fork := Nat.le_trans pq (fork_le_of_chainSteps p1.chainSteps)
    have pqRm : .pq ≤ Rm.fork :=
      Nat.le_trans pq (fork_le_of_chainSteps (p1.snoc (.slot okM)).chainSteps)
    have atR := StakeFall.hysteresis_of_pq_boundary okM pqM' bands enteredM
    have reachRm := history.append (p1.snoc (.slot okM))
    have matchedRm := (reachRm.invariant genesis.invariant).balancesMatch
    have insideRm : i < Rm.state.validators.data.size :=
      Nat.lt_of_lt_of_le insideM (size_le_of_same_epoch p2 pqRm epochRm.symm)
    have keptM : effectiveAt m i = effectiveAt Rm i :=
      p2.effectiveKept_of_same_epoch epochRm.symm i insideRm
    let seg := p2.append (r1.snoc (.slot okU))
    obtain ⟨inner, innerOk, -⟩ := reachRm.balanceEvents_bounded seg genesis high
    have rise := window_rise_of_excess genesis reachRm seg pqRm caps (d := 0) insideRm
      (fun below => by
        have := StakeFall.actualBalanceAt_le_of_hysteresis atR matchedRm below
        omega) atY coverRu innerOk
    have whole : (p1.snoc (.slot okM)).append (seg.append r2) = pre.append rest := by
      simp only [seg, ← Run.append_assoc]
      rw [Run.append_assoc (p1.snoc (.slot okM)) p2, splitP, splitR]
    have credits := credits_middle_le genesis history (p1.snoc (.slot okM)) seg r2
      (by rw [whole]; exact replayed) innerOk i
    have excess := conversionExcess_append i (p1.snoc (.slot okM)) (seg.append r2)
    have excessSeg := conversionExcess_append i seg r2
    rw [whole] at excess
    omega
  · -- `m` is in the epoch of `x`, so the rise starts at `x` with its surplus.
    have sameM : getCurrentEpoch m.state = getCurrentEpoch x.state :=
      UInt64.le_antisymm (UInt64.not_lt.mp laterM) (currentEpoch_le_of_chainSteps pre.chainSteps)
    have inside : i < x.state.validators.data.size :=
      Nat.lt_of_lt_of_le insideM (size_le_of_same_epoch pre pq sameM)
    have keptM : effectiveAt m i = effectiveAt x i := pre.effectiveKept_of_same_epoch sameM i inside
    let seg := pre.append (r1.snoc (.slot okU))
    obtain ⟨inner, innerOk, -⟩ := history.balanceEvents_bounded seg genesis high
    have rise := window_rise_of_excess genesis history seg pq caps
      (d := openingSurplusAt x i) inside (fun below => by
        unfold openingSurplusAt
        split
        · omega
        · contradiction) atY coverRu innerOk
    have whole : (Run.nil : Run config checks x x).append (seg.append r2) = pre.append rest := by
      rw [Run.nil_append]
      simp only [seg, ← Run.append_assoc]
      rw [splitR]
    have credits := credits_middle_le genesis history .nil seg r2
      (by rw [whole]; exact replayed) innerOk i
    have excessSeg := conversionExcess_append i seg r2
    have wholeEq : seg.append r2 = pre.append rest := by rw [← whole, Run.nil_append]
    rw [wholeEq] at excessSeg
    omega

/-- The credit form of position `i` with no cap allowance, for a tail from `x` to `u`.

It is its credits, the window term, its opening surplus at `x` and its conversion excess. -/
noncomputable def creditRiseAt {x u : ForkedBeaconState preset} (tail : Run config checks x u)
    (i : Nat) (events : List (BalanceEvent preset)) : Nat :=
  StakeFall.credits i events + StakeFall.windowTerm preset + openingSurplusAt x i +
    conversionExcess i tail

/-- **From PQ, a key held at `u` rises from its least held price by at most `creditRiseAt`.**

It holds for keys absent at `x` too: it starts at the least-price state, as `key_rise` does.

It charges the conversion excess where `key_rise` charges the rise of the cap since `x`. -/
theorem key_rise_credit {g x u : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (tail : Run config checks x u) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    (unique : PubkeysDistinct x.state) {k : Cryptography.Bls.BLSPubkey}
    (held : k ∈ heldRefKeys u.state)
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    effectiveWeight u.state k - (minWeight tail k).getD 0 ≤
      creditRiseAt tail (keyPosition u.state k) events := by
  obtain ⟨w, least⟩ := minWeight_isSome_of_held_end tail held
  obtain ⟨m, pre, rest, split, heldM, price⟩ := minWeight_attained tail least
  obtain ⟨j, v, foundM, key⟩ := present_of_held heldM
  subst key
  have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
  have uniqueM :=
    (validatorKeys_prefix_and_distinct_of_chainSteps pre.chainSteps (.of_izar_le (Nat.le_trans (by
      decide) pq))).2 unique
  obtain ⟨keptU, distinctU⟩ :=
    validatorKeys_prefix_and_distinct_of_chainSteps rest.chainSteps (.of_izar_le (Nat.le_trans (by
      decide) pqM))
  obtain ⟨vu, foundU, keyU⟩ := validators_getElem?_of_validatorKeys_prefix keptU foundM
  have position : keyPosition u.state v.pubkey = j := by
    rw [← keyU]; exact keyPosition_eq (distinctU uniqueM) foundU
  rw [position, least, Option.getD_some]
  have atU := effectiveWeight_eq_effectiveAt_of_run pqM rest uniqueM foundM
  have atM :=
    effectiveWeight_eq_effectiveAt_of_run pqM (Run.nil : Run config checks m m) uniqueM foundM
  have insideM : j < m.state.validators.data.size := (Array.getElem?_eq_some_iff.mp foundM).1
  have rise := position_rise_excess genesis history pre rest pq caps bands insideM cover
    (by rw [split]; exact replayed)
  rw [split] at rise
  unfold creditRiseAt
  rw [atU, ← price, atM]
  omega

/-! ## The rise charge per key: the smaller form -/

section RiseMin

open Cryptography.Bls

/-- The rise charge of position `i` per key: the smaller of `riseCapRiseAt` and `creditRiseAt`. -/
noncomputable def riseMinAt {x u : ForkedBeaconState preset} (tail : Run config checks x u)
    (i : Nat) (events : List (BalanceEvent preset)) : Nat :=
  min (riseCapRiseAt tail i events) (creditRiseAt tail i events)

/-- The rise charge per key is at most task 500's `riseCapRiseAt`. -/
theorem riseMinAt_le_capRise {x u : ForkedBeaconState preset} (tail : Run config checks x u)
    (i : Nat) (events : List (BalanceEvent preset)) :
    riseMinAt tail i events ≤ riseCapRiseAt tail i events :=
  Nat.min_le_left _ _

/-- The rise charge per key is at most task 494's `riseCapAt`. -/
theorem riseMinAt_le_cap {x u : ForkedBeaconState preset} (tail : Run config checks x u)
    (i : Nat) (events : List (BalanceEvent preset)) :
    riseMinAt tail i events ≤ riseCapAt x u i events :=
  (riseMinAt_le_capRise tail i events).trans (riseCapRiseAt_le tail i events)

/-- **From PQ, a key held at `u` rises from its least held price by at most `riseMinAt`.**

It is `key_rise_capRise` and `key_rise_credit` together. -/
theorem key_rise_min {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g)
    (history : Run config checks g x) (tail : Run config checks x u) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    (fits : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (unique : PubkeysDistinct x.state) {horizon : Epoch}
    (room : AnchorRegistryRoom preset x.state horizon)
    (inHorizon : getCurrentEpoch u.state ≤ horizon) {k : BLSPubkey} (held : k ∈ heldRefKeys u.state)
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    effectiveWeight u.state k - (minWeight tail k).getD 0 ≤
      riseMinAt tail (keyPosition u.state k) events :=
  le_min
    (key_rise_capRise genesis history tail pq caps bands fits withdrawDelay twoSlots lookahead
      unique room inHorizon held cover replayed)
    (key_rise_credit genesis history tail pq caps bands unique held cover replayed)

/-- **From PQ, keys held at `u` rise from their least held prices by their charges per key.** -/
theorem heldKeys_rise_le_min {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g)
    (history : Run config checks g x) (tail : Run config checks x u) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    (fits : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (unique : PubkeysDistinct x.state) {horizon : Epoch}
    (room : AnchorRegistryRoom preset x.state horizon)
    (inHorizon : getCurrentEpoch u.state ≤ horizon)
    (S : Finset BLSPubkey) (sub : S ⊆ heldRefKeys u.state)
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    ∑ k ∈ S, (effectiveWeight u.state k - (minWeight tail k).getD 0) ≤
      ∑ k ∈ S, riseMinAt tail (keyPosition u.state k) events :=
  Finset.sum_le_sum fun _ member =>
    key_rise_min genesis history tail pq caps bands fits withdrawDelay twoSlots lookahead unique
      room inHorizon (sub member) cover replayed

/-- The rise charges per key of the keys `S` held at `u`. -/
noncomputable def riseChargesMin {x u : ForkedBeaconState preset} (tail : Run config checks x u)
    (S : Finset BLSPubkey) (events : List (BalanceEvent preset)) : Nat :=
  ∑ k ∈ S, riseMinAt tail (keyPosition u.state k) events

/-- The balance charges a tail observes, per key.

It is `balanceChargesCapRise` with `riseChargesMin` for the rises. -/
noncomputable def balanceChargesMin {x u : ForkedBeaconState preset}
    (tail : Run config checks x u) (high : Nat) : Nat :=
  2 * fallChargesAt x (tailEvents tail high) +
    riseChargesMin tail (recentRefKeys u.state) (tailEvents tail high) +
    2 * riseChargesMin tail (recentRefKeys u.state \ refKeys u.state) (tailEvents tail high)

/-- The balance charges per key are at most task 500's `balanceChargesCapRise`. -/
theorem balanceChargesMin_le {x u : ForkedBeaconState preset} (tail : Run config checks x u)
    (high : Nat) : balanceChargesMin tail high ≤ balanceChargesCapRise tail high := by
  unfold balanceChargesMin balanceChargesCapRise riseChargesMin riseChargesCapRise
  have one := Finset.sum_le_sum fun k (_ : k ∈ recentRefKeys u.state) =>
    riseMinAt_le_capRise tail (keyPosition u.state k) (tailEvents tail high)
  have two := Finset.sum_le_sum fun k (_ : k ∈ recentRefKeys u.state \ refKeys u.state) =>
    riseMinAt_le_capRise tail (keyPosition u.state k) (tailEvents tail high)
  omega

end RiseMin

/-! ## The headline per key -/

section PerKey

open Cryptography.Bls

open DirectSafety.Apriori.Internal in
/-- **Task 499's headline with each recent key at its smaller form: the keys `C` by credits.**

It is `Run.balanceChargesCap_le_perKey` with the recent keys at `u` split in two.

Those outside `C` pay the headroom form there, with their own penalties and the flag price.

Those in `C` pay `creditRiseAt`: their credits, a window term, opening surplus, conversion excess.

With `C` empty it is task 499's bound.

The recent keys at `u` count once for the boundary keys too, which are among them.

That is the rise weight 3 of task 499. -/
theorem Run.balanceChargesMin_le_perKey {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x u) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (short : (getCurrentEpoch u.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events)
    {T U : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    (C : Finset BLSPubkey) (sub : C ⊆ recentRefKeys u.state) :
    balanceChargesMin tail high ≤
      2 * (tail.flagsPrice (refKeys x.state).card T U +
          tail.inactivityPenalties ((refKeys x.state).image (keyPosition x.state)) +
          (newlySlashed x u).card * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) +
          partialsOf x (refKeys x.state) events) +
        3 * (tail.flagsPrice (recentRefKeys u.state \ C).card T U +
          tail.inactivityPenalties (((recentRefKeys u.state \ C).filter
            (fun k => keyPosition u.state k < x.state.validators.data.size)).image
              (keyPosition u.state)) +
          (newlySlashed x u).card * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) +
          partialsOf u (recentRefKeys u.state \ C) events +
          (recentRefKeys u.state \ C).card * StakeFall.windowTerm preset +
          headroomOf x u (recentRefKeys u.state \ C) + deficitOf x u (recentRefKeys u.state \ C) +
          ∑ k ∈ C, creditRiseAt tail (keyPosition u.state k) events) := by
  classical
  have tailEv : tailEvents tail high = events := by
    simp [tailEvents, replayed, Except.toOption]
  -- The falls: the penalties of `refKeys x` at their positions there, and their partials.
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
  have fallEq : fallChargesAt x events =
      ∑ k ∈ refKeys x.state, StakeFall.penalties (keyPosition x.state k) events +
        partialsOf x (refKeys x.state) events := by
    simp only [fallChargesAt, partialsOf, Finset.sum_add_distrib]
  -- The rises: the boundary keys are among the recent keys, which split at `C`.
  have boundary : riseChargesMin tail ((recentRefKeys u.state) \ refKeys u.state) events ≤
      riseChargesMin tail (recentRefKeys u.state) events :=
    Finset.sum_le_sum_of_subset Finset.sdiff_subset
  have split := Finset.sum_sdiff sub (f := fun k => riseMinAt tail (keyPosition u.state k) events)
  have credited : ∑ k ∈ C, riseMinAt tail (keyPosition u.state k) events ≤
      ∑ k ∈ C, creditRiseAt tail (keyPosition u.state k) events :=
    Finset.sum_le_sum fun _ _ => Nat.min_le_right _ _
  -- Each other recent key pays at most its headroom form.
  have each : ∀ k ∈ (recentRefKeys u.state \ C), riseMinAt tail (keyPosition u.state k) events ≤
      (if keyPosition u.state k < x.state.validators.data.size then
          StakeFall.penalties (keyPosition u.state k) events else 0) +
        StakeFall.partials (keyPosition u.state k) events + StakeFall.windowTerm preset +
        (if keyPosition u.state k < x.state.validators.data.size then
            StakeFall.capAt u (keyPosition u.state k) - effectiveAt x (keyPosition u.state k)
          else StakeFall.capAt u (keyPosition u.state k)) +
        openingDeficitAt x (keyPosition u.state k) := by
    intro k _
    refine (riseMinAt_le_cap tail _ events).trans ((Nat.min_le_right _ _).trans ?_)
    by_cases here : keyPosition u.state k < x.state.validators.data.size
    · simp only [here, ↓reduceIte]
      omega
    · simp only [here, ↓reduceIte]
      omega
  have riseSum := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib] at riseSum
  rw [← Finset.sum_filter] at riseSum
  have presentU : ∀ k ∈ (recentRefKeys u.state \ C),
      ∃ v ∈ u.state.validators.data.toList, v.pubkey = k :=
    fun k member => present_of_recentRefKeys (Finset.mem_sdiff.mp member).1
  have risePen := Run.penalties_keys_le_inactivity genesis history tail pq caps raised lookahead
    delay
    short replayed ((recentRefKeys u.state \ C).filter
      (fun k => keyPosition u.state k < x.state.validators.data.size))
    ((Finset.card_filter_le _ _).trans (Nat.le_refl (recentRefKeys u.state \ C).card))
    (fun k member => presentU k (Finset.mem_filter.mp member).1)
    (fun k member => (Finset.mem_filter.mp member).2)
    (fun k member flagged => by
      obtain ⟨inR, -⟩ := Finset.mem_filter.mp member
      obtain ⟨v, read, key⟩ := keyPosition_spec (presentU k inR)
      cases readX : x.state.validators.data[keyPosition u.state k]? with
      | none => simp [slashedFlagAt, readX] at flagged
      | some w =>
        simp only [slashedFlagAt, readX, Option.map_some, Option.some.injEq] at flagged
        obtain ⟨w', readU, marked⟩ := tail.slashedPersistence _ w readX flagged
        rw [read, Option.some.injEq] at readU
        subst readU
        have inRecent := (Finset.mem_sdiff.mp inR).1
        simp only [recentRefKeys, Finset.mem_filter] at inRecent
        exact inRecent.2 ⟨v, Array.mem_toList_iff.mpr (Array.mem_of_getElem? read), key, marked⟩)
    positive floor uplift
  have windowSum : ∑ k ∈ (recentRefKeys u.state \ C), StakeFall.windowTerm preset =
      (recentRefKeys u.state \ C).card * StakeFall.windowTerm preset := by
    rw [Finset.sum_const, smul_eq_mul]
  unfold balanceChargesMin
  rw [tailEv]
  unfold riseChargesMin at boundary ⊢
  simp only [partialsOf, headroomOf, deficitOf] at fallEq riseSum ⊢
  omega

open DirectSafety.Apriori.Internal in
/-- **From PQ, the keys `C` by credits: their rewards and deposits, and the two pools.**

Their credits split by source (`credits_sum_le_sources`), at their positions at `u`.

The deposits are priced only as one pool (`Run.depositCredits_le`): there is no bound per key.

The slashing and consolidation credits are their whole pools. -/
theorem Run.creditRises_le_sources {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x u) (pq : .pq ≤ x.fork) {high : Nat}
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (C : Finset BLSPubkey) (sub : C ⊆ recentRefKeys u.state) :
    ∑ k ∈ C, creditRiseAt tail (keyPosition u.state k) events ≤
      ∑ j ∈ C.image (keyPosition u.state), (events.map (rewardCredit j)).sum +
        ∑ j ∈ C.image (keyPosition u.state), depositCredits j events +
        sourceCredits .slashings events + sourceCredits .consolidations events +
        C.card * StakeFall.windowTerm preset +
        ∑ k ∈ C, openingSurplusAt x (keyPosition u.state k) +
        ∑ k ∈ C, conversionExcess (keyPosition u.state k) tail := by
  classical
  -- The keys of `C` sit at distinct positions at `u`.
  have injective : Set.InjOn (keyPosition u.state) C := by
    intro k member k' member' same
    obtain ⟨v, read, key⟩ := keyPosition_spec (present_of_recentRefKeys (sub member))
    obtain ⟨v', read', key'⟩ := keyPosition_spec (present_of_recentRefKeys (sub member'))
    rw [same, read'] at read
    rw [← key, ← key', Option.some.inj read]
  have image : ∑ k ∈ C, StakeFall.credits (keyPosition u.state k) events =
      ∑ j ∈ C.image (keyPosition u.state), StakeFall.credits j events :=
    (Finset.sum_image (f := fun j => StakeFall.credits j events) injective).symm
  obtain ⟨found, foundOk, bounded⟩ := history.balanceEvents_bounded tail genesis high
  rw [replayed, Except.ok.injEq] at foundOk
  subst foundOk
  have split := credits_sum_le_sources (C.image (keyPosition u.state)) events
    (fun e member => (bounded e member).1)
    (Run.creditSources_pq genesis history tail pq replayed)
  have windows : ∑ k ∈ C, StakeFall.windowTerm preset = C.card * StakeFall.windowTerm preset := by
    rw [Finset.sum_const, smul_eq_mul]
  unfold creditRiseAt
  simp only [Finset.sum_add_distrib]
  omega

/-- **From Electra, a position at the compounding cap at `x` has no conversion excess.**

Its cap stays along the run (`capAt_eq_of_max`), so no step converts it. -/
theorem conversionExcess_eq_zero_of_max {x : ForkedBeaconState preset} (caps : CapOrder preset)
    (electra : .pectra ≤ x.fork) {i : Nat} (inside : i < x.state.validators.data.size)
    (atMax : StakeFall.capAt x i = preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) :
    ∀ {y : ForkedBeaconState preset} (tail : Run config checks x y), conversionExcess i tail = 0
  | _, .nil => rfl
  | _, .snoc pre step => by
    have earlier := conversionExcess_eq_zero_of_max caps electra inside atMax pre
    have before := capAt_eq_of_max pre caps electra inside atMax
    have after := capAt_eq_of_max (pre.snoc step) caps electra inside atMax
    simp only [conversionExcess, earlier, after, before, ↓reduceIte, Nat.max_self]

end PerKey

/-! ## The mainnet rows per key

They price the capped ring of task 499's rows at W = 860, with `c` missing recent keys by credits.

Each row is conditional on `floor` and `uplift` at each split state, and on no newly slashed key.

They keep task 499's reference state and its leak schedule, and its rise weight 3.

The keys by credits pay one epoch's reward price per epoch (`Run.rewardCredits_le`).

They pay `D` for the rest of their credits: block rewards, the deposit pool and the two pools.

At the capped ring their conversion excess is 0 (`conversionExcess_eq_zero_of_max`).

Their opening surplus is 0 at the reference state. -/

section Rows

/-- One epoch's reward price on mainnet for `c` capped keys, the orbit at the cap. -/
def rewardRowMainnet (U c : Nat) : Nat :=
  epochRewardPrice Preset.mainnet (c * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
    (Config.mainnet.ORBIT_SIZE.toNat * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
    (34000000 * 10 ^ 9) U

/-- **The per-key headline's price on mainnet over `n` epochs, `c` missing recent keys by credits.**

It is `perKeyRowMainnet` with `c` of the `rise` missing recent keys moved to the credit form.

They leave the flag price and their inactivity, and pay the reward price per epoch and `D`. -/
def perKeyMinRowMainnet (U n L fall rise c D : Nat) : Nat :=
  2 * (n * flagRowMainnet U 7168 + fall * leakKeyMainnet n L) +
    3 * (n * flagRowMainnet U (14336 - c) + (rise - c) * leakKeyMainnet n L +
      14336 * StakeFall.windowTerm Preset.mainnet +
      (if c = 0 then 0 else n * rewardRowMainnet U c + D))

/-- With no key by credits the per-key row is task 499's row, so its decided rows stand. -/
theorem perKeyMinRow_zero (U n L fall rise D : Nat) :
    perKeyMinRowMainnet U n L fall rise 0 D = perKeyRowMainnet U n L fall rise := by
  simp [perKeyMinRowMainnet, perKeyRowMainnet]

theorem depositChurnCap_pq_mainnet : depositChurnCap Config.mainnet .pq = 256 * 10 ^ 9 := by
  decide

/-- **No key by credits gains any tolerance at W = 860: the deposit pool alone fills the room.**

A key by credits pays the deposit credits, priced only as one pool (`Run.depositCredits_le`).

That is 256 ETH an epoch, 220,160 ETH over 860 epochs, at the rise weight 3.

Twice that is 1,320,960 ETH, above the room of 809,778 ETH, at any leak and any `c ≥ 1`.

It prices `D` with the full deposit pool; it bounds no key's deposits.

So the per-key rows are task 499's (`perKeyRow_mainnet`, `perKeyCrossover_mainnet`). -/
theorem perKeyMinRow_noGain_mainnet (U L fall rise c D : Nat) (some : 0 < c)
    (pool : 860 * depositChurnCap Config.mainnet .pq ≤ D) :
    809778 * 10 ^ 9 < 2 * perKeyMinRowMainnet U 860 L fall rise c D := by
  rw [depositChurnCap_pq_mainnet] at pool
  have nonzero : c ≠ 0 := Nat.pos_iff_ne_zero.mp some
  simp only [perKeyMinRowMainnet, nonzero, ↓reduceIte]
  omega

theorem rewardRowMainnet_values :
    rewardRowMainnet 10 14336 = 14648943828 ∧ rewardRowMainnet 10 7168 = 10190569618 ∧
      rewardRowMainnet 10 3584 = 7961382513 ∧ rewardRowMainnet 10 1434 = 6624119044 ∧
      rewardRowMainnet 10 6248 = 9618345250 ∧ rewardRowMainnet 10 6250 = 9619589216 := by
  have root : Nat.sqrt (34000000 * 10 ^ 9) = 184390889 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [rewardRowMainnet, epochRewardPrice, flagRewardPrice, root]
  decide

/-- The flag rows of the recent keys left in the headroom form, at 10 candidates a seat. -/
theorem flagRowMainnet_rest_values :
    flagRowMainnet 10 0 = 4196785923 ∧ flagRowMainnet 10 10752 = 9093036171 ∧
      flagRowMainnet 10 12902 = 10072104068 ∧ flagRowMainnet 10 8088 = 7879902739 ∧
      flagRowMainnet 10 8086 = 7878991978 := by
  have root : Nat.sqrt (34000000 * 10 ^ 9) = 184390889 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [flagRowMainnet, flagPenaltyPrice, root]
  decide

/-- **Sensitivity, not a bound: the per-key rows with the pools priced per key at 0.**

There is no per-key deposit bound: deposit churn is one global counter.

So `D` here is 0 by assumption: the deposit, consolidation and slashing pools and block rewards.

Every missing recent key is by credits.

With every key, a half, a quarter or a tenth missing, it fits up to 488, 705, 860 and 860 epochs.

One more epoch exceeds it at every key and at a half. -/
theorem perKeyMinRowSensitivity_mainnet :
    2 * perKeyMinRowMainnet 10 860 488 7168 14336 14336 0 ≤ 809778 * 10 ^ 9 ∧
      809778 * 10 ^ 9 < 2 * perKeyMinRowMainnet 10 860 489 7168 14336 14336 0 ∧
      2 * perKeyMinRowMainnet 10 860 705 3584 7168 7168 0 ≤ 809778 * 10 ^ 9 ∧
      809778 * 10 ^ 9 < 2 * perKeyMinRowMainnet 10 860 706 3584 7168 7168 0 ∧
      2 * perKeyMinRowMainnet 10 860 860 1792 3584 3584 0 ≤ 809778 * 10 ^ 9 ∧
      2 * perKeyMinRowMainnet 10 860 860 717 1434 1434 0 ≤ 809778 * 10 ^ 9 := by
  obtain ⟨one, -, -, -⟩ := flagRowMainnet_values
  obtain ⟨f0, f1, f2, -, -⟩ := flagRowMainnet_rest_values
  obtain ⟨r1, r2, r3, r4, -, -⟩ := rewardRowMainnet_values
  simp only [perKeyMinRowMainnet, one, f0, f1, f2, r1, r2, r3, r4, leakKeyMainnet,
    show 14336 - 14336 = 0 from rfl, show 14336 - 7168 = 7168 from rfl,
    show 14336 - 3584 = 10752 from rfl, show 14336 - 1434 = 12902 from rfl]
  decide +kernel

/-- **Sensitivity, not a bound: with the pools at 0, a window-long leak tolerates about 43.6%.**

Let 3,124 of the 7,168 reference keys and 6,248 of the 14,336 recent keys miss.

Then twice the price fits the room through 860 leak epochs.

With 3,125 and 6,250 it does not. -/
theorem perKeyMinCrossoverSensitivity_mainnet :
    2 * perKeyMinRowMainnet 10 860 860 3124 6248 6248 0 ≤ 809778 * 10 ^ 9 ∧
      809778 * 10 ^ 9 < 2 * perKeyMinRowMainnet 10 860 860 3125 6250 6250 0 := by
  obtain ⟨one, -, -, -⟩ := flagRowMainnet_values
  obtain ⟨-, -, -, f3, f4⟩ := flagRowMainnet_rest_values
  obtain ⟨-, -, -, -, r5, r6⟩ := rewardRowMainnet_values
  simp only [perKeyMinRowMainnet, one, f3, f4, r5, r6, leakKeyMainnet,
    show 14336 - 6248 = 8088 from rfl, show 14336 - 6250 = 8086 from rfl]
  decide +kernel

end Rows

/-! ## The consolidation revisit: the partials stay on the rises

Task 495's joint and credit rows take the partial price off the rises, assuming this task.

The per-key minimum does not do that. A key's headroom form pays its own partials.

The credit form pays no partials but pays the deposit pool and the consolidation pool.

So with `C` empty the row is task 495's proved row, `tailQueuesRowMainnet`, which fits up to 594.

With every recent key by credits the rows below are lower bounds on its price.

Their failures transfer to the price; their fits do not.

They keep the rises' flag price where the credit form pays the higher reward price.

A mixed `C` pays both pools. -/

section Revisit

open DirectSafety

/-- Task 495's credit row with consolidations at booked churn, plus the deposit pool at weight 3.

It prices every recent key by credits, with factor 1 as task 495's what-if. -/
def perKeyCreditsRowBookedMainnet (W : Nat) : Nat :=
  tailCreditsRowBookedMainnet W + 3 * (W * depositChurnCap Config.mainnet .pq)

/-- Task 495's credit row with consolidations by the entries' cap, plus the deposit pool. -/
def perKeyCreditsRowMainnet (W : Nat) : Nat :=
  tailCreditsRowMainnet W + 3 * (W * depositChurnCap Config.mainnet .pq)

/-- **Every key by credits, consolidations at booked churn: no share from 552 epochs.**

This lower bound on the price exceeds the room at W = 552 and at W = 860, so the price does too.

It fits at 551, which does not show that the price fits there. -/
theorem perKeyCreditsRowBooked_mainnet :
    10 * (2 * perKeyCreditsRowBookedMainnet 551) ≤
        3 * capCoreMainnet - 10 * directChargesPq Config.mainnet Preset.mainnet 551 ∧
      3 * capCoreMainnet - 10 * directChargesPq Config.mainnet Preset.mainnet 552 <
        10 * (2 * perKeyCreditsRowBookedMainnet 552) ∧
      3 * capCoreMainnet - 10 * directChargesPq Config.mainnet Preset.mainnet 860 <
        10 * (2 * perKeyCreditsRowBookedMainnet 860) := by
  obtain ⟨one, two, -, -⟩ := flagRowMainnet_values
  simp only [perKeyCreditsRowBookedMainnet, tailCreditsRowBookedMainnet, tailQueuesJointRowMainnet,
    tailChargesRowMainnet, one, two, leakPenaltySum_eq_rec, Models.Network.pinExitChurn_mainnet,
    Models.Network.pinConsolidationChurn_mainnet, depositChurnCap_pq_mainnet]
  decide +kernel

/-- **Every key by credits, consolidations by the entries' cap: no share from 273 epochs.**

This lower bound on the price exceeds the room at W = 273 and at W = 860, so the price does too.

It fits at 272, which does not show that the price fits there. -/
theorem perKeyCreditsRow_mainnet :
    10 * (2 * perKeyCreditsRowMainnet 272) ≤
        3 * capCoreMainnet - 10 * directChargesPq Config.mainnet Preset.mainnet 272 ∧
      3 * capCoreMainnet - 10 * directChargesPq Config.mainnet Preset.mainnet 273 <
        10 * (2 * perKeyCreditsRowMainnet 273) ∧
      3 * capCoreMainnet - 10 * directChargesPq Config.mainnet Preset.mainnet 860 <
        10 * (2 * perKeyCreditsRowMainnet 860) := by
  obtain ⟨one, two, -, -⟩ := flagRowMainnet_values
  simp only [perKeyCreditsRowMainnet, tailCreditsRowMainnet, consolidationCreditsPriceMainnet,
    tailQueuesJointRowMainnet, tailChargesRowMainnet, one, two, leakPenaltySum_eq_rec,
    Models.Network.pinExitChurn_mainnet, Models.Network.pinConsolidationChurn_mainnet,
    depositChurnCap_pq_mainnet]
  decide +kernel

end Revisit

end EthLib.Consensus
