module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.QuorumCredit
public import EthLib.Consensus.Proofs.AccountableSafetyPq.TailChargesPricing
import EthLib.Consensus.Proofs.Transition.FinalizedEpoch

/-!
# Form B: the quorum credit with the falls priced a priori (pq-orbit-swarm task 479, step 3b)

`accountableDriftBoundPq_credited_observed` credits each quorum's voters, with falls observed.

Here the falls are priced by pq-orbit-swarm task 494's leak price, as a rate `a / d` per Gwei.

The quorum step `Models.three_mul_nonvoters_le` then bounds the non-voters by `N·(3 − 2ℓ)`.

The headline `AccountableDriftBoundPqCreditedWith` states `(3 + 2ℓ)·acc` without division.
-/

@[expose] public section

namespace EthLib.Consensus.Models

/-- **Form B's arithmetic step, without division.**

`bound` is accountable safety with one tail's credited drift `D`.

`drift` prices `D`: twice the non-voters `N` and once the accountable stake, at the rate `a / d`.

`quorum` is the quorum step: three times `N` is at most `C`, their priced falls and an allowance.

`Ra`, `Rd`, `Ga` and `Gd` are what the two steps leave, at the rate and at weight 1.

With `ℓ = a / d`, `d > 0` and `2a < 3d` it reads `C·(1 − 4ℓ/(3 − 2ℓ)) ≤ (3 + 2ℓ)·acc + …`.

The statement itself is the polynomial one, under the weaker guard `2a ≤ 3d`. -/
theorem formB_step {C acc D N Ra Rd Ga Gd a d : ℕ} (rate : 2 * a ≤ 3 * d)
    (bound : C ≤ 3 * acc + 2 * D)
    (drift : d * D ≤ 2 * a * N + a * acc + a * Ra + d * Rd)
    (quorum : 3 * d * N ≤ d * C + 2 * a * N + a * Ga + d * Gd) :
    3 * d * d * C + 4 * a * a * acc + 4 * a * a * Ra + 4 * a * d * Rd ≤
      9 * d * d * acc + 6 * a * d * C + 4 * a * a * Ga + 4 * a * d * Gd +
        6 * a * d * Ra + 6 * d * d * Rd := by
  -- Let `q = 3d − 2a`; the quorum step gives `q·N ≤ d·C + a·Ga + d·Gd`.
  obtain ⟨q, hq⟩ : ∃ q, 3 * d = q + 2 * a := ⟨3 * d - 2 * a, by omega⟩
  have split (X : ℕ) : 3 * d * X = q * X + 2 * a * X := by rw [hq]; ring
  have qN : q * N ≤ d * C + a * Ga + d * Gd := by
    have := split N
    omega
  -- Scale accountable safety by `q·d`, the drift by `2q`, and the quorum step by `4a`.
  have one := Nat.mul_le_mul_left (q * d) bound
  have two := Nat.mul_le_mul_left (2 * q) drift
  have three := Nat.mul_le_mul_left (4 * a) qN
  -- Write each `3d` of the conclusion as `q + 2a`.
  have e1 := split (d * C)
  have e2 := split (3 * d * acc)
  have e3 := split (2 * a * acc)
  have e4 := split (2 * a * Ra)
  have e5 := split (2 * d * Rd)
  nlinarith

end EthLib.Consensus.Models

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Models.Network Apriori.Internal

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The rate of the leak price -/

/-- The flag weights of the source and target penalties, times the base reward factor. -/
def flagCoefficient (preset : Preset) : Nat :=
  ((participationFlagWeight .pq ⟨0, by decide⟩).toNat +
      (participationFlagWeight .pq ⟨1, by decide⟩).toNat) * preset.BASE_REWARD_FACTOR.toNat

/-- The leak steps of `W` epochs with the first `L` of them leak epochs: `∑ e < W, min (e + 1) L`.

It recurses on the epochs, which the kernel evaluates. -/
def leakSteps : Nat → Nat → Nat
  | 0, _ => 0
  | W + 1, L => leakSteps W L + min (W + 1) L

/-- The denominator `d` of the rate: the flag price's and the inactivity price's divisors. -/
def penaltyRateDen (preset : Preset) (config : Config) (T : Nat) : Nat :=
  WEIGHT_DENOMINATOR.toNat * T.sqrt * inactivityQuotient preset config

/-- **The numerator `a` of the rate: the price of one Gwei over `W` epochs, times `d`.**

Each epoch pays the flag price at the floor `T`.

Epoch `e` pays the inactivity price at `bound` plus the bias for `min (e + 1) L` leak epochs. -/
def penaltyRateNum (preset : Preset) (config : Config) (W L T bound : Nat) : Nat :=
  W * (inactivityQuotient preset config * flagCoefficient preset) +
    WEIGHT_DENOMINATOR.toNat * T.sqrt *
      (W * bound + config.INACTIVITY_SCORE_BIAS.toNat * leakSteps W L)

/-- The orbit term of the flag price for one epoch: the scaling of an orbit at its caps. -/
def orbitPenaltyPrice (preset : Preset) (config : Config) (T U : Nat) : Nat :=
  (U - 1) * flagPenaltyPrice preset
    (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T

/-- The leak steps are the sum they name. -/
theorem leakSteps_eq (W L : Nat) : leakSteps W L = ∑ e ∈ Finset.range W, min (e + 1) L := by
  induction W with
  | zero => rfl
  | succ W ih => rw [leakSteps, ih, Finset.sum_range_succ]

/-- **The leak price is at most the rate times the weight, plus the orbit term per epoch.**

The flag price and each epoch's inactivity price are floors, and a floor is at most its quotient.
-/
theorem leakPenaltySum_le_rate {W L T U bound n E : Nat} (within : n ≤ W) :
    penaltyRateDen preset config T *
        leakPenaltySum preset config
          (flagPenaltyPrice preset E T + orbitPenaltyPrice preset config T U) E bound n L ≤
      penaltyRateNum preset config W L T bound * E +
        penaltyRateDen preset config T * (n * orbitPenaltyPrice preset config T U) := by
  set P := WEIGHT_DENOMINATOR.toNat * T.sqrt
  set Q := inactivityQuotient preset config
  set c := flagCoefficient preset
  set b := config.INACTIVITY_SCORE_BIAS.toNat
  set o := orbitPenaltyPrice preset config T U
  -- The flag price and each epoch's inactivity price are floors of their quotients.
  have flag : P * Q * flagPenaltyPrice preset E T ≤ Q * (c * E) := by
    have floor := Nat.div_mul_le_self (c * E) P
    have same : flagPenaltyPrice preset E T = c * E / P := rfl
    rw [same]
    calc P * Q * (c * E / P) = Q * (c * E / P * P) := by ring
      _ ≤ Q * (c * E) := Nat.mul_le_mul_left Q floor
  have epoch (s : Nat) : P * Q * (E * s / Q) ≤ P * (E * s) := by
    calc P * Q * (E * s / Q) = P * (E * s / Q * Q) := by ring
      _ ≤ P * (E * s) := Nat.mul_le_mul_left P (Nat.div_mul_le_self (E * s) Q)
  -- Over `m` epochs the price is at most `m` flag prices, the leak steps and `m` orbit terms.
  have grow : ∀ m, P * Q * leakPenaltySum preset config (flagPenaltyPrice preset E T + o) E bound m
      L ≤
      (m * (Q * c) + P * (m * bound + b * leakSteps m L)) * E + P * Q * (m * o) := by
    intro m
    induction m with
    | zero => simp [leakPenaltySum]
    | succ m ih =>
      unfold leakPenaltySum at ih ⊢
      rw [Finset.sum_range_succ]
      have step := epoch (bound + b * min (m + 1) L)
      have steps : leakSteps (m + 1) L = leakSteps m L + min (m + 1) L := rfl
      rw [steps]
      nlinarith [ih, flag, step]
  -- The leak steps grow with the epochs.
  have stepsLe : leakSteps n L ≤ leakSteps W L := by
    rw [leakSteps_eq, leakSteps_eq]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono within)
  have more := grow n
  have rate : (n * (Q * c) + P * (n * bound + b * leakSteps n L)) * E ≤
      penaltyRateNum preset config W L T bound * E := by
    apply Nat.mul_le_mul_right
    show n * (Q * c) + P * (n * bound + b * leakSteps n L) ≤
      W * (Q * c) + P * (W * bound + b * leakSteps W L)
    exact Nat.add_le_add (Nat.mul_le_mul_right _ within) (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_right _ within) (Nat.mul_le_mul_left _ stepsLe)))
  have dEq : penaltyRateDen preset config T = P * Q := rfl
  rw [dEq]
  exact more.trans (Nat.add_le_add_right rate _)

/-! ## The largest eligible weight of a key over a tail -/

/-- The largest eligible weight of position `j` at the states of a run, up to epoch `high + 1`. -/
noncomputable def Run.peakEligible {x : ForkedBeaconState preset} (high j : Nat) :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => eligibleWeight x.state j
  | y, .snoc pre _ =>
    if (getCurrentEpoch y.state).toNat ≤ high + 1 then
      max (Run.peakEligible high j pre) (eligibleWeight y.state j)
    else Run.peakEligible high j pre

/-- The peak over a run is at most the peak over a run that extends it. -/
theorem Run.peakEligible_le_append {x m y : ForkedBeaconState preset} (high j : Nat)
    (pre : Run config checks x m) (rest : Run config checks m y) :
    Run.peakEligible high j pre ≤ Run.peakEligible high j (pre.append rest) := by
  induction rest with
  | nil => exact Nat.le_refl _
  | snoc rest step ih =>
    change _ ≤ Run.peakEligible high j ((pre.append rest).snoc step)
    simp only [Run.peakEligible]
    split
    · exact ih.trans (le_max_left _ _)
    · exact ih

/-- **Each state of a run that ends by `high + 1` weighs at most the peak at a position.** -/
theorem Run.eligible_le_peakEligible {x m y : ForkedBeaconState preset} (high j : Nat)
    (tail : Run config checks x y) (pre : Run config checks x m) (rest : Run config checks m y)
    (same : tail = pre.append rest) (within : (getCurrentEpoch y.state).toNat ≤ high + 1) :
    eligibleWeight m.state j ≤ Run.peakEligible high j tail := by
  have early := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
  have atEnd : eligibleWeight m.state j ≤ Run.peakEligible high j pre := by
    cases pre with
    | nil => exact Nat.le_refl _
    | snoc pre step =>
      simp only [Run.peakEligible]
      split
      · exact le_max_right _ _
      · omega
  rw [same]
  exact atEnd.trans (Run.peakEligible_le_append high j pre rest)

/-- **The eligible rise of the keys `S` of `x`: how far each key's eligible weight rises above
    `x`.**

Each key is read at its first position at `x`.

It is an observed term of a tail.

It is 0 when every key is at `MAX_EFFECTIVE_BALANCE_IZAR` at `x`, the largest maximum. -/
noncomputable def eligibleRise {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high : Nat) (S : Finset BLSPubkey) : Nat :=
  ∑ k ∈ S, (Run.peakEligible high (keyPosition x.state k) tail - effectiveWeight x.state k)

/-! ## The quorum step's allowance from the membership drift -/

open Classical in
/-- **The keys that the quorum step leaves to the membership drift fit its definition.**

Take a tail from `x` to `y` and a set `Q` of recent keys at `y`.

`coreMembershipDrift` counts each of three kinds of key at its least price:

- an entrant of `Q`, in the current core at `y` and not a key of `x`: once;
- a boundary key of `Q`, outside the current core at `y`: twice;
- an unslashed key of `x` outside `Q` that left the core: in one of two leaving sums, twice.

So the entrants twice, the boundary keys and departed keys three times fit three drifts.

No premise is added. -/
theorem quorumAllowance_le_membershipDrift {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (Q : Finset BLSPubkey) (recentQ : Q ⊆ recentRefKeys y.state) :
    2 * ((∑ k ∈ (Q ∩ refKeys y.state).filter (· ∉ refKeys x.state), (minWeight tail k).getD 0) +
        3 * (∑ k ∈ Q \ refKeys y.state, (minWeight tail k).getD 0) +
        3 * (∑ k ∈ ((refKeys x.state \ refKeys y.state) \ Q).filter (¬ SlashedAt y.state ·),
          (minWeight tail k).getD 0)) ≤
      3 * coreMembershipDrift tail := by
  classical
  unfold coreMembershipDrift
  set A := ((refKeys x.state).filter (¬ SlashedAt y.state ·)).filter (· ∉ recentRefKeys y.state)
  set E := (recentRefKeys y.state).filter (· ∉ refKeys x.state)
  set B := recentRefKeys y.state \ refKeys y.state
  set Dep := ((refKeys x.state \ refKeys y.state) \ Q).filter (¬ SlashedAt y.state ·)
  -- The entrants of `Q` are entrants at `y`.
  have entrants : ∑ k ∈ (Q ∩ refKeys y.state).filter (· ∉ refKeys x.state), (minWeight tail k).getD
      0 ≤ ∑ k ∈ E, (minWeight tail k).getD 0 := by
    refine Finset.sum_le_sum_of_subset fun k member => ?_
    simp only [Finset.mem_filter, Finset.mem_inter] at member
    exact Finset.mem_filter.mpr ⟨recentQ member.1.1, member.2⟩
  -- The departed keys split into those still recent, boundary keys, and the others, in `A`.
  have split := Finset.sum_filter_add_sum_filter_not Dep (· ∈ recentRefKeys y.state)
    (fun k => (minWeight tail k).getD 0)
  have others : ∑ k ∈ Dep.filter (· ∉ recentRefKeys y.state), (minWeight tail k).getD 0 ≤ ∑ k ∈ A,
      (minWeight tail k).getD 0 := by
    refine Finset.sum_le_sum_of_subset fun k member => ?_
    simp only [Dep, A, Finset.mem_filter, Finset.mem_sdiff] at member ⊢
    exact ⟨⟨member.1.1.1.1, member.1.2⟩, member.2⟩
  -- The boundary voters of `Q` and the recent departed keys are disjoint parts of `B`.
  have apart : Disjoint (Q \ refKeys y.state) (Dep.filter (· ∈ recentRefKeys y.state)) := by
    refine Finset.disjoint_left.mpr fun k inQ inDep => ?_
    simp only [Dep, Finset.mem_filter, Finset.mem_sdiff] at inQ inDep
    exact inDep.1.1.2 inQ.1
  have boundary : ∑ k ∈ Q \ refKeys y.state, (minWeight tail k).getD 0 +
      ∑ k ∈ Dep.filter (· ∈ recentRefKeys y.state), (minWeight tail k).getD 0 ≤ ∑ k ∈ B, (minWeight
          tail k).getD 0 := by
    rw [← Finset.sum_union apart]
    refine Finset.sum_le_sum_of_subset fun k member => ?_
    rcases Finset.mem_union.mp member with inQ | inDep
    · simp only [B, Finset.mem_sdiff] at inQ ⊢
      exact ⟨recentQ inQ.1, inQ.2⟩
    · simp only [Dep, B, Finset.mem_filter, Finset.mem_sdiff] at inDep ⊢
      exact ⟨inDep.2, inDep.1.1.1.2⟩
  omega

/-! ## The per-prefix charges of form B -/

/-- The fall charges of the keys `S` of `x` other than their penalties.

Each key pays its partials in the tail's replay and the window term.

It also pays its opening deficit and sweep excess at `x`. -/
noncomputable def fixedFallChargesOn (x : ForkedBeaconState preset) (S : Finset BLSPubkey)
    (events : List (BalanceEvent preset)) : Nat :=
  ∑ k ∈ S, (StakeFall.partials (keyPosition x.state k) events + StakeFall.windowTerm preset +
    openingDeficitAt x (keyPosition x.state k) +
      StakeFall.openingSweepExcessAt x (keyPosition x.state k))

/-- **From PQ, the fall charges of `x`'s keys `S` at the rate `a / d`.**

Their penalties are priced by `Run.penalties_sum_le_slashed_leak` and `leakPenaltySum_le_rate`.

The weight is that of `S` at `x` and its eligible rise. The orbit term is charged once per epoch.

The tail ends by `high + 1`, short of half a slashings vector after `x`.

It has at most `L` leak epochs and `W` epochs; the floor and uplift hold where it splits. -/
theorem fallChargesOn_le_priced {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x u) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (short : (getCurrentEpoch u.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} (within : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {W L : Nat} (epochs : epochAt u - epochAt x ≤ W) (few : tail.leakEpochs ≤ L)
    {bound : Nat} (scored : ScoresAtMost bound x) {T U : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    (S : Finset BLSPubkey) (sub : S ⊆ refKeys x.state) :
    penaltyRateDen preset config T * fallChargesOn x S (tailEvents tail high) ≤
      penaltyRateNum preset config W L T bound *
          (Models.stake (effectiveWeight x.state) S + eligibleRise tail high S) +
        penaltyRateDen preset config T *
          (W * orbitPenaltyPrice preset config T U +
            (newlySlashed x u).card * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
              preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) +
            fixedFallChargesOn x S (tailEvents tail high)) := by
  classical
  obtain ⟨events, replayed, -⟩ := history.balanceEvents_bounded tail genesis high
  have tailEv : tailEvents tail high = events := by
    simp [tailEvents, replayed, Except.toOption]
  rw [tailEv]
  have indexX : x.state.RegistryIndexable :=
    (history.invariant genesis.invariant).registryIndexable
  have presentX : ∀ k ∈ S, ∃ v ∈ x.state.validators.data.toList, v.pubkey = k :=
    fun k member => present_of_recentRefKeys (refKeys_subset_recentRefKeys _ (sub member))
  -- The fall charges are the penalties and the fixed charges.
  have parts : fallChargesOn x S events =
      ∑ k ∈ S, StakeFall.penalties (keyPosition x.state k) events +
        fixedFallChargesOn x S events := by
    simp only [fallChargesOn, fixedFallChargesOn, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by omega
  -- The penalties are those of the positions of `S`, as validator indices.
  set P := S.image (keyPosition x.state)
  set V := P.image Nat.toUInt64
  have back : V.image UInt64.toNat = P := by
    ext j
    simp only [V, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨i, member, rfl⟩, rfl⟩
      obtain ⟨k, inS, rfl⟩ := Finset.mem_image.mp member
      rw [toNat_toUInt64_of_indexable indexX (keyPosition_lt (presentX k inS))]
      exact member
    · intro member
      obtain ⟨k, inS, rfl⟩ := Finset.mem_image.mp member
      exact ⟨_, ⟨_, member, rfl⟩,
        toNat_toUInt64_of_indexable indexX (keyPosition_lt (presentX k inS))⟩
  have inP : ∀ v ∈ V, ∃ k ∈ S, v.toNat = keyPosition x.state k := by
    intro v member
    have := back ▸ Finset.mem_image_of_mem UInt64.toNat member
    obtain ⟨k, inS, same⟩ := Finset.mem_image.mp this
    exact ⟨k, inS, same.symm⟩
  set E := Models.stake (effectiveWeight x.state) S + eligibleRise tail high S
  have main := Run.penalties_sum_le_slashed_leak genesis history tail pq caps raised lookahead delay
    recovers short replayed V
    (fun v member => by
      obtain ⟨k, inS, same⟩ := inP v member
      rw [same]
      exact keyPosition_lt (presentX k inS))
    (fun v member flagged => by
      obtain ⟨k, inS, same⟩ := inP v member
      rw [same] at flagged
      obtain ⟨w, read, key⟩ := keyPosition_spec (presentX k inS)
      simp only [slashedFlagAt, read, Option.map_some, Option.some.injEq] at flagged
      have inRef := sub inS
      simp only [refKeys, Finset.mem_filter] at inRef
      exact inRef.2 ⟨w, Array.mem_toList_iff.mpr (Array.mem_of_getElem? read), key, flagged⟩)
    scored (E := E)
    (O := config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) positive
    (fun pre rest same => by
      rw [sum_toNat_image V (eligibleWeight _), back,
        ← sum_keyPosition_eq S presentX (eligibleWeight _)]
      unfold E eligibleRise Models.stake
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have := Run.eligible_le_peakEligible high (keyPosition x.state k) tail pre rest same within
      omega)
    (fun pre _ _ late _ read => orbitWeight_le_orbitSize genesis (history.append pre) caps
      (fun _ => raised (Nat.le_trans (by decide) pq)) late
      read _) floor uplift
  rw [sum_toNat_image V (fun j => StakeFall.penalties j events), back,
    ← sum_keyPosition_eq S presentX (fun j => StakeFall.penalties j events)] at main
  -- The leak price at the tail's epochs, then at the rate.
  have leak := tail.leakPenaltyPrice_le
    (flagPenaltyPrice preset E T + orbitPenaltyPrice preset config T U) E bound few
  have rated := leakPenaltySum_le_rate (preset := preset) (config := config) (U := U)
    (bound := bound) (E := E) (L := L) (T := T) epochs
  have orbitLe := Nat.mul_le_mul_right (orbitPenaltyPrice preset config T U) epochs
  have fewer : (P ∩ newlySlashed x u).card ≤ (newlySlashed x u).card :=
    Finset.card_le_card Finset.inter_subset_right
  have slashLe := Nat.mul_le_mul_right (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
    preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) fewer
  have scaledLeak := Nat.mul_le_mul_left (penaltyRateDen preset config T) leak
  have scaledMain := Nat.mul_le_mul_left (penaltyRateDen preset config T) main
  have scaledOrbit := Nat.mul_le_mul_left (penaltyRateDen preset config T) orbitLe
  have scaledSlash := Nat.mul_le_mul_left (penaltyRateDen preset config T) slashLe
  unfold orbitPenaltyPrice at *
  rw [parts]
  nlinarith

open Classical in
/-- The credited charges of `creditedChargesAt`, with the rises charged by headroom. -/
noncomputable def creditedChargesCapAt (excluded Q : Finset BLSPubkey)
    {x u : ForkedBeaconState preset} (tail : Run config checks x u) (high : Nat) : Nat :=
  2 * fallChargesOn x (refKeys x.state \ Q) (tailEvents tail high) +
    fallChargesOn x ((refKeys x.state ∩ Q).filter (· ∈ excluded)) (tailEvents tail high) +
    riseChargesCap x u (recentRefKeys u.state) (tailEvents tail high) +
    2 * riseChargesCap x u (recentRefKeys u.state \ refKeys u.state) (tailEvents tail high) +
    2 * riseChargesCap x u (refKeys x.state ∩ Q) (tailEvents tail high)

/-- **`coreBalance_credited` with the rises charged by headroom** (`key_rise_cap`). -/
theorem coreBalance_creditedCap {g x u : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x u) (high : Nat)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (ring : RingWindow preset) (bands : preset.IncrementWithinUpwardBand)
    (delays : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {horizon : Epoch}
    (room : AnchorRegistryRoom preset x.state horizon) (inHorizon : high + 1 ≤ horizon.toNat)
    (possessed : shared.RegistrationsPossessed)
    (keys : ¬ LegacyKeyCollision shared.legacyKeys) (upgraded : PqInSharedPrefix x)
    (within : (getCurrentEpoch u.state).toNat ≤ high + 1)
    (excluded Q : Finset BLSPubkey) (recentQ : Q ⊆ recentRefKeys u.state) :
    coreBalanceDrift tail ≤
      voterCredit excluded Q x u + creditedChargesCapAt excluded Q tail high := by
  classical
  have pq : .pq ≤ x.fork := upgraded
  have unique := shared.keysDistinct_of_noLegacyKeyCollision genesis possessed.applied keys pq
  obtain ⟨events, replayed, -⟩ := shared.balanceEvents_bounded tail genesis high
  have tailEv : tailEvents tail high = events := by
    simp [tailEvents, replayed, Except.toOption]
  have inH : getCurrentEpoch u.state ≤ horizon := UInt64.le_iff_toNat_le.mpr (by omega)
  -- The voters of `Q` among `x`'s keys, outside and inside `excluded`.
  let V := refKeys x.state ∩ Q
  let Vn := V.filter (· ∉ excluded)
  let Ve := V.filter (· ∈ excluded)
  have heldV : V ⊆ heldRefKeys u.state :=
    Finset.inter_subset_right.trans (recentQ.trans (recentRefKeys_subset_heldRefKeys _))
  -- Each voter's least price lies below its weight at `x` and at the end.
  have voterKey : ∀ k ∈ V,
      2 * (effectiveWeight x.state k - (minWeight tail k).getD 0) ≤
        3 * (effectiveWeight x.state k - effectiveWeight u.state k) +
          2 * (effectiveWeight u.state k - (minWeight tail k).getD 0) ∧
      2 * (effectiveWeight x.state k - (minWeight tail k).getD 0) ≤
        (effectiveWeight x.state k - effectiveWeight u.state k) +
          (effectiveWeight x.state k - (minWeight tail k).getD 0) +
          2 * (effectiveWeight u.state k - (minWeight tail k).getD 0) := by
    intro k member
    obtain ⟨w, least, le⟩ :=
      minWeight_le_start tail (refKeys_subset_heldRefKeys _ (Finset.inter_subset_left member))
    have endLe := minWeight_le_end tail (heldV member)
    rw [least, Option.getD_some] at endLe ⊢
    omega
  have nonExcluded : 2 * (∑ k ∈ Vn, (effectiveWeight x.state k - (minWeight tail k).getD 0)) ≤
      3 * (∑ k ∈ Vn, (effectiveWeight x.state k - effectiveWeight u.state k)) +
        2 * ∑ k ∈ Vn, (effectiveWeight u.state k - (minWeight tail k).getD 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k member => (voterKey k (Finset.mem_filter.mp member).1).1
  have inExcluded : 2 * (∑ k ∈ Ve, (effectiveWeight x.state k - (minWeight tail k).getD 0)) ≤
      (∑ k ∈ Ve, (effectiveWeight x.state k - effectiveWeight u.state k)) +
        (∑ k ∈ Ve, (effectiveWeight x.state k - (minWeight tail k).getD 0)) +
        2 * ∑ k ∈ Ve, (effectiveWeight u.state k - (minWeight tail k).getD 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k member => (voterKey k (Finset.mem_filter.mp member).1).2
  -- The reference keys split into the non-voters and the two kinds of voters.
  have splitV (h : BLSPubkey → Nat) : ∑ k ∈ V, h k = (∑ k ∈ Ve, h k) + ∑ k ∈ Vn, h k :=
    (Finset.sum_filter_add_sum_filter_not V (· ∈ excluded) h).symm
  have splitRef (h : BLSPubkey → Nat) :
      ∑ k ∈ refKeys x.state, h k = (∑ k ∈ refKeys x.state \ Q, h k) + ∑ k ∈ V, h k := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := refKeys x.state) (s₂ := Q)),
      Finset.sdiff_inter_self_left]
  have unslashed : ∑ k ∈ (refKeys x.state).filter (¬ SlashedAt u.state ·),
      (effectiveWeight x.state k - (minWeight tail k).getD 0) ≤
      ∑ k ∈ refKeys x.state, (effectiveWeight x.state k - (minWeight tail k).getD 0) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  -- Each fall is at most its charges.
  have fallOn (S : Finset BLSPubkey) (sub : S ⊆ refKeys x.state) :
      ∑ k ∈ S, (effectiveWeight x.state k - (minWeight tail k).getD 0) ≤
        fallChargesOn x S events :=
    Finset.sum_le_sum fun k member => refKey_fall_le genesis shared tail pq caps bands delays
      withdrawDelay twoSlots ring.seedRoom unique possessed room inH within replayed (sub
      member)
  have outside := fallOn (refKeys x.state \ Q) Finset.sdiff_subset
  have excludedFalls := fallOn Ve
    ((Finset.filter_subset _ _).trans Finset.inter_subset_left)
  -- Each rise is at most its charges.
  have recent := heldKeys_rise_le_cap genesis shared tail pq caps bands delays withdrawDelay
      twoSlots
    lookahead unique possessed room inH (recentRefKeys u.state)
    (recentRefKeys_subset_heldRefKeys _) within replayed
  have boundary := heldKeys_rise_le_cap genesis shared tail pq caps bands delays withdrawDelay
    twoSlots lookahead unique possessed room inH (recentRefKeys u.state \ refKeys u.state)
    (Finset.sdiff_subset.trans (recentRefKeys_subset_heldRefKeys _)) within replayed
  have voters := heldKeys_rise_le_cap genesis shared tail pq caps bands delays withdrawDelay
      twoSlots
    lookahead unique possessed room inH V heldV within replayed
  have fallSplit := splitRef fun k => effectiveWeight x.state k - (minWeight tail k).getD 0
  have voterFalls := splitV fun k => effectiveWeight x.state k - (minWeight tail k).getD 0
  have voterRises := splitV fun k => effectiveWeight u.state k - (minWeight tail k).getD 0
  unfold coreBalanceDrift voterCredit creditedChargesCapAt
  rw [tailEv]
  dsimp only [V, Vn, Ve] at *
  omega

open Classical in
/-- **What form B's drift step leaves at weight 1, on a tail to `u`.**

- each newly slashed position's slashing charge, three times, for the three priced fall sets;
- twice the partials, the window terms, the opening deficits and sweep excesses of `x`'s keys;
- the rise charges by headroom: the recent keys once, the boundary keys twice more;
- the rises of `x`'s recent keys twice more. -/
noncomputable def formBDriftChargesAt {x u : ForkedBeaconState preset}
    (tail : Run config checks x u) (high : Nat) : Nat :=
  3 * ((newlySlashed x u).card * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
      preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat)) +
    2 * fixedFallChargesOn x (refKeys x.state) (tailEvents tail high) +
    riseChargesCap x u (recentRefKeys u.state) (tailEvents tail high) +
    2 * riseChargesCap x u (recentRefKeys u.state \ refKeys u.state) (tailEvents tail high) +
    2 * riseChargesCap x u (refKeys x.state ∩ recentRefKeys u.state) (tailEvents tail high)

/-- **What form B's drift step leaves at the rate `a / d`, on a tail to `u`.**

Twice the eligible rise of `x`'s keys: the two priced fall sets are disjoint.

Twice the stake at `x` of `x`'s keys slashed by `u`, an observed term.

The quorum step does not bound them. They are newly slashed positions, each at most a cap.

This entry owns that term as observed; no task prices it. -/
noncomputable def formBDriftRateAt {x u : ForkedBeaconState preset}
    (tail : Run config checks x u) (high : Nat) : Nat := by
  classical
  exact 2 * eligibleRise tail high (refKeys x.state) +
    2 * Models.stake (effectiveWeight x.state) ((refKeys x.state).filter (SlashedAt u.state ·))

open Classical in
/-- **What the quorum step leaves at weight 1, on a tail to `u`.**

- twice the non-voters' slashing charges, partials, window terms and deficits;
- the rises of `Q`'s current voters and three times those of its boundary voters;
- twice the balance drift's budget and charges, which bound three times the departed keys' falls.
-/
noncomputable def formBQuorumChargesAt {x u : ForkedBeaconState preset}
    (tail : Run config checks x u) (high : Nat) : Nat :=
  2 * ((newlySlashed x u).card * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
      preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat)) +
    2 * fixedFallChargesOn x (refKeys x.state) (tailEvents tail high) +
    riseChargesCap x u (recentRefKeys u.state) (tailEvents tail high) +
    3 * riseChargesCap x u (recentRefKeys u.state \ refKeys u.state) (tailEvents tail high) +
    2 * (coreBalanceBudget x high + balanceChargesCap tail high)

/-- The largest value of a per-prefix charge over a tail's prefixes, up to epoch `high + 1`. -/
noncomputable def Run.derivedOver {x : ForkedBeaconState preset} (high : Nat)
    (f : {u : ForkedBeaconState preset} → Run config checks x u → Nat) :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => f (Run.nil : Run config checks x x)
  | y, .snoc pre step =>
    if (getCurrentEpoch y.state).toNat ≤ high + 1 then
      max (Run.derivedOver high f pre) (f (pre.snoc step))
    else Run.derivedOver high f pre

/-! ## Form B -/

/-- **Task 494's run premises on each prefix of a tail that ends by `high + 1`.**

- `few`: the prefix has at most `L` leak epochs;
- `floor`: at each state that splits it, the base-reward total is at least `T`;
- `uplift`: there a seat of the previous attesting set has at most `U` candidates. -/
def PricedWindow {x y : ForkedBeaconState preset} (tail : Run config checks x y) (high L T U : Nat)
    :
    Prop :=
  ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u) (rest : Run config checks u y),
    tail = pre.append rest → (getCurrentEpoch u.state).toNat ≤ high + 1 →
    pre.leakEpochs ≤ L ∧
    (∀ total, getBaseRewardTotal config u.state = .ok total → T ≤ total.toNat) ∧
    (∀ (late : .pq ≤ u.fork) set, getAttestingSet u.state late (getPreviousEpoch u.state) = .ok set
        →
      set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)


/-- **Form B: direct accountable safety from PQ, credited by each quorum, with priced falls.**

It is the shape of `AccountableDriftBoundPqWith`, for a membership budget `budget`.

The falls are priced by task 494 at the rate `a / d` of `penaltyRateNum` and `penaltyRateDen`.

The premises added are task 494's, by its names, on each prefix that ends by `fin(b) + 1`:

- `floor`: the base-reward total is at least `T`; `uplift`: a seat has at most `U` candidates;
- `scored`: the scores at `x` are at most `bound`;
- `few`: at most `L` leak epochs (`PricedWindow`); `L = W` discharges it (`Run.leakEpochs_le`);
- `short`: `fin(b) + 1` is short of half a slashings vector after `x`, and the window is `W`.

With `ℓ = a / d`, `d > 0` and `2a < 3d`, it reads `C·(1 − 4ℓ/(3 − 2ℓ)) ≤ (3 + 2ℓ)·acc + …`.

The statement is the polynomial form, under the weaker guard `2a ≤ 3d`. -/
def AccountableDriftBoundPqCreditedWith (budget : ForkedBeaconState preset → Nat → Nat)
    (W L T U bound : Nat) : Prop :=
  ∀ {g x a b : ForkedBeaconState preset}
  (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b),
  Parameters preset → Genesis (config := config) (checks := checks) g →
  shared.RegistrationsPossessed →
  CapOrder preset →
  (.izar ≤ x.fork →
    preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) →
  RingWindow preset →
  ExitChurnOrder config → RingStakeFits config preset →
  preset.IncrementWithinUpwardBand → config.UpgradeDelayFits →
  1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
  AnchorRegistryRoom preset x.state (b.state.finalizedCheckpoint.epoch + 1) →
  PqInSharedPrefix x →
  (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
  EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat →
  EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat →
  a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch →
  Conflict (shared.append left) (shared.append right)
    a.state.finalizedCheckpoint b.state.finalizedCheckpoint →
  -- Task 494's pricing premises, by its names: `lookahead`, `recovers`, the window, `short`.
  preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat →
  config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat →
  windowEpochs x b.state.finalizedCheckpoint.epoch.toNat ≤ W →
  (b.state.finalizedCheckpoint.epoch.toNat + 1) + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
    (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat →
  -- `scored` and `positive`.
  ScoresAtMost bound x → 0 < T →
  -- `few`, `floor` and `uplift`, on each prefix of either tail that ends by `fin(b) + 1`.
  PricedWindow left b.state.finalizedCheckpoint.epoch.toNat L T U →
  PricedWindow right b.state.finalizedCheckpoint.epoch.toNat L T U →
  let high := b.state.finalizedCheckpoint.epoch.toNat
  let C := Models.stake (effectiveWeight x.state) (refKeys x.state)
  let acc := Models.stake (effectiveWeight x.state) (accountableKeys shared left right)
  let ra := penaltyRateNum preset config W L T bound
  let rd := penaltyRateDen preset config T
  let membership := budget x high + openingRotation x + 2 * pinCarryExcess (config := config)
      x.state
  let orbit := W * orbitPenaltyPrice preset config T U
  let Ra := max (Run.derivedOver high (fun pre => formBDriftRateAt pre high) left)
    (Run.derivedOver high (fun pre => formBDriftRateAt pre high) right)
  let Rd := membership + 3 * orbit + max (Run.derivedOver high (fun pre => formBDriftChargesAt pre
      high) left)
    (Run.derivedOver high (fun pre => formBDriftChargesAt pre high) right)
  let Ga := max (Run.derivedOver high (fun pre => 2 * eligibleRise pre high (refKeys x.state)) left)
    (Run.derivedOver high (fun pre => 2 * eligibleRise pre high (refKeys x.state)) right)
  let Gd := 2 * membership + 2 * orbit + max (Run.derivedOver high (fun pre => formBQuorumChargesAt
      pre high) left)
    (Run.derivedOver high (fun pre => formBQuorumChargesAt pre high) right)
  (2 * ra ≤ 3 * rd →
      3 * rd * rd * C + 4 * ra * ra * acc + 4 * ra * ra * Ra + 4 * ra * rd * Rd ≤
        9 * rd * rd * acc + 6 * ra * rd * C + 4 * ra * ra * Ga + 4 * ra * rd * Gd +
          6 * ra * rd * Ra + 6 * rd * rd * Rd) ∨
    HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects) ∨
    LegacyKeyCollision shared.legacyKeys

/-- What form B needs of one tail's credited drift `t`: a non-voter stake `N` for both steps. -/
def FormBGood (a d C acc Ra Rd Ga Gd t : Nat) : Prop :=
  ∃ N, d * t ≤ 2 * a * N + a * acc + a * Ra + d * Rd ∧
    3 * d * N ≤ d * C + 2 * a * N + a * Ga + d * Gd

theorem FormBGood.zero (a d C acc Ra Rd Ga Gd : Nat) : FormBGood a d C acc Ra Rd Ga Gd 0 :=
  ⟨0, by simp, by simp⟩

theorem FormBGood.max {a d C acc Ra Rd Ga Gd s t : Nat} (one : FormBGood a d C acc Ra Rd Ga Gd s)
    (two : FormBGood a d C acc Ra Rd Ga Gd t) : FormBGood a d C acc Ra Rd Ga Gd (max s t) := by
  rcases le_total s t with le | le
  · rwa [max_eq_right le]
  · rwa [max_eq_left le]

theorem FormBGood.mono {a d C acc Ra Rd Ga Gd Ra' Rd' Ga' Gd' t : Nat}
    (good : FormBGood a d C acc Ra Rd Ga Gd t) (ra : Ra ≤ Ra') (rd : Rd ≤ Rd') (ga : Ga ≤ Ga')
    (gd : Gd ≤ Gd') : FormBGood a d C acc Ra' Rd' Ga' Gd' t := by
  obtain ⟨N, drift, quorum⟩ := good
  refine ⟨N, ?_, ?_⟩
  · have := Nat.mul_le_mul_left a ra
    have := Nat.mul_le_mul_left d rd
    omega
  · have := Nat.mul_le_mul_left a ga
    have := Nat.mul_le_mul_left d gd
    omega

/-- The largest value of a charge over a tail is at least its value at each in-horizon prefix. -/
theorem Run.le_derivedOver {x m y : ForkedBeaconState preset} (high : Nat)
    (f : {u : ForkedBeaconState preset} → Run config checks x u → Nat)
    (tail : Run config checks x y) (pre : Run config checks x m) (rest : Run config checks m y)
    (same : tail = pre.append rest) (within : (getCurrentEpoch m.state).toNat ≤ high + 1) :
    f pre ≤ Run.derivedOver high f tail := by
  have atEnd : f pre ≤ Run.derivedOver high f pre := by
    cases pre with
    | nil => exact Nat.le_refl _
    | snoc pre step =>
      simp only [Run.derivedOver]
      split
      · exact le_max_right _ _
      · omega
  have grows : ∀ {z : ForkedBeaconState preset} (more : Run config checks m z),
      Run.derivedOver high f pre ≤ Run.derivedOver high f (pre.append more) := by
    intro z more
    induction more with
    | nil => exact Nat.le_refl _
    | snoc more step ih =>
      change _ ≤ Run.derivedOver high f ((pre.append more).snoc step)
      simp only [Run.derivedOver]
      split
      · exact ih.trans (le_max_left _ _)
      · exact ih
  rw [same]
  exact atEnd.trans (grows rest)

/-- **A property closed under `max` at each in-horizon prefix holds of the credited drift.** -/
theorem derivedCreditedDrift_of_splits (excluded : Finset BLSPubkey) {x y : ForkedBeaconState
    preset}
    (high : Nat) (startEpoch : (getCurrentEpoch x.state).toNat ≤ high + 1)
    (tail : Run config checks x y) (P : Nat → Prop) (maxClosed : ∀ s t, P s → P t → P (max s t))
    (covers : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
      (post : Run config checks u y), tail = pre.append post →
        (getCurrentEpoch u.state).toNat ≤ high + 1 → P (creditedStateDrift excluded x u)) :
    P (derivedCreditedDrift excluded high tail) := by
  suffices general : ∀ {z : ForkedBeaconState preset} (run : Run config checks x z)
      (post : Run config checks z y), tail = run.append post →
        P (derivedCreditedDrift excluded high run) from general tail .nil rfl
  intro z run
  induction run with
  | nil => exact fun post same => covers .nil post same startEpoch
  | @snoc middle last pre step ih =>
    intro post same
    have past := ih ((Run.nil.snoc step).append post)
      (same.trans (Run.snoc_append_eq pre step post))
    simp only [derivedCreditedDrift]
    split
    · rename_i within
      exact maxClosed _ _ past (covers (pre.snoc step) post same within)
    · exact past

open Classical in
/-- **Form B's two steps at one state `u` of a tail and one quorum `Q` there.**

The drift step: the credited drift at `(u, Q)` is the membership drift and the credited charges.

They are charged by headroom (`coreBalance_creditedCap`) and priced (`fallChargesOn_le_priced`).

The quorum step is `Models.three_mul_nonvoters_le` at `u`'s current core, with the falls priced.

The voters' gains and boundary stake are their least prices and rises.

The departed keys' least prices fit `quorumAllowance_le_membershipDrift`.

Their falls fit `coreBalanceLawCap`.

`N` is the stake at `x` of `x`'s non-voters still in the core and of its departed keys. -/
theorem formBGood_at {budget : ForkedBeaconState preset → Nat → Nat}
    -- The core membership law holds for the membership budget `budget`.
    (law : CoreMembershipLawPqWith (preset := preset) (config := config) (checks := checks)
      budget)
    -- A shared run goes from `g` to `x`.
    {g x u : ForkedBeaconState preset} (shared : Run config checks g x)
    -- A tail goes from `x` to `u`, and the window ends at epoch `high + 1`.
    (pre : Run config checks x u) (high : Nat) (excluded : Finset BLSPubkey)
    -- The state `g` is a genesis state, and the preset orders its effective-balance caps.
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    -- From Izar, the largest effective balance of Electra is at most that of Izar.
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The ring window holds, and the configuration orders its churn constants.
    (ring : RingWindow preset) (order : ExitChurnOrder config)
    -- A full core and a full orbit at the Izar maximum fit `2 * 10^17` Gwei.
    (fits : RingStakeFits config preset)
    -- The increment is positive and within the upward band, and the delays fit the upgrade.
    (bands : preset.IncrementWithinUpwardBand) (delays : config.UpgradeDelayFits)
    -- The withdrawal delay is at least one epoch.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The longest seed lookahead exceeds the least one.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The inactivity score bias is at most the recovery rate.
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    -- The registry of `x` leaves room up to the horizon.
    {horizon : Epoch} (room : AnchorRegistryRoom preset x.state horizon)
    -- The window ends by the horizon.
    (inHorizon : high + 1 ≤ horizon.toNat)
    -- The registrations of the shared run are held by the owners of their keys.
    (possessed : shared.RegistrationsPossessed)
    -- No two keys of the shared run derive one legacy key at the upgrade to Izar.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- The state `x` is at Izar or later.
    (upgraded : PqInSharedPrefix x)
    -- The current epoch of `u` is at most `high + 1`.
    (within : (getCurrentEpoch u.state).toNat ≤ high + 1)
    -- The tail spans fewer epochs than half the slashings vector, rounded up.
    (short : (getCurrentEpoch u.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    -- The tail spans at most `W` epochs, and at most `L` of them leak.
    {W L : Nat} (epochs : epochAt u - epochAt x ≤ W) (few : pre.leakEpochs ≤ L)
    -- Each inactivity score of `x` is at most `bound`, and `T` is positive.
    {bound : Nat} (scored : ScoresAtMost bound x) {T U : Nat} (positive : 0 < T)
    -- Each state of the tail has a base reward total of at least `T`.
    (floor : ∀ {m : ForkedBeaconState preset} (pre' : Run config checks x m)
      (rest : Run config checks m u), pre = pre'.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    -- From Izar, each orbit of the tail was drawn from at most `U` candidates per member.
    (uplift : ∀ {m : ForkedBeaconState preset} (pre' : Run config checks x m)
      (rest : Run config checks m u), pre = pre'.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    -- The keys of `Q` are a quorum at `u`.
    (Q : Finset BLSPubkey) (quorum : Q ∈ quorumsAt u) :
    -- Form B's two steps hold at `u` and `Q`, at the penalty rate of the tail.
    FormBGood (penaltyRateNum preset config W L T bound) (penaltyRateDen preset config T)
      -- The stake at `x` of the reference keys of `x`.
      (Models.stake (effectiveWeight x.state) (refKeys x.state))
      -- The stake at `x` of the keys of `excluded`.
      (Models.stake (effectiveWeight x.state) excluded)
      -- The drift rate of form B on the tail.
      (formBDriftRateAt pre high)
      -- The budget, the opening, twice the carry, `3 W` orbit prices and the drift charges.
      (budget x high + openingRotation x + 2 * pinCarryExcess (config := config) x.state +
        3 * (W * orbitPenaltyPrice preset config T U) + formBDriftChargesAt pre high)
      -- Twice the eligible rise of the reference keys of `x`.
      (2 * eligibleRise pre high (refKeys x.state))
      -- Twice the budget, the opening and the carry, `2 W` orbit prices and the quorum charges.
      (2 * (budget x high + openingRotation x + 2 * pinCarryExcess (config := config) x.state) +
        2 * (W * orbitPenaltyPrice preset config T U) + formBQuorumChargesAt pre high)
      -- The drift from `x` to `u`, less what `Q` credits.
      (stateDrift x u - voterCredit excluded Q x u) := by
  have pq : .pq ≤ x.fork := upgraded
  have unique := shared.keysDistinct_of_noLegacyKeyCollision genesis possessed.applied keys pq
  obtain ⟨events, replayed, -⟩ := shared.balanceEvents_bounded pre genesis high
  have tailEv : tailEvents pre high = events := by
    simp [tailEvents, replayed, Except.toOption]
  have inH : getCurrentEpoch u.state ≤ horizon := UInt64.le_iff_toNat_le.mpr (by omega)
  have delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by omega
  have recentQ : Q ⊆ recentRefKeys u.state := Finset.mem_powerset.mp (Finset.mem_filter.mp quorum).1
  have quorumFact : 2 * Models.stake (effectiveWeight u.state) (refKeys u.state) ≤ 3 * Models.stake
      (effectiveWeight u.state) Q :=
    (Finset.mem_filter.mp quorum).2
  have heldQ : Q ⊆ heldRefKeys u.state := recentQ.trans (recentRefKeys_subset_heldRefKeys _)
  -- The priced falls of any set of `x`'s keys.
  have priced (S : Finset BLSPubkey) (sub : S ⊆ (refKeys x.state)) := fallChargesOn_le_priced
      genesis shared pre pq
    caps raised lookahead delay recovers short within epochs few scored positive floor uplift S sub
  rw [tailEv] at priced
  -- The sets of the two steps, and `N`.
  obtain ⟨N, hN⟩ : ∃ N, N = Models.stake (effectiveWeight x.state) ((refKeys x.state ∩ refKeys
      u.state) \ Q) +
      Models.stake (effectiveWeight x.state)
        (((refKeys x.state \ refKeys u.state) \ Q).filter (¬ SlashedAt u.state ·)) := ⟨_, rfl⟩
  have subQ : (refKeys x.state) \ Q ⊆ (refKeys x.state) := Finset.sdiff_subset
  have subV : ((refKeys x.state ∩ Q).filter (· ∈ excluded)) ⊆ (refKeys x.state) :=
      (Finset.filter_subset _ _).trans Finset.inter_subset_left
  have subN2 : ((refKeys x.state ∩ refKeys u.state) \ Q) ⊆ (refKeys x.state) :=
      Finset.sdiff_subset.trans Finset.inter_subset_left
  -- The stake at `x` of the non-voters is `N` and the slashed keys' stake.
  have outsideStake : Models.stake (effectiveWeight x.state) ((refKeys x.state) \ Q) ≤ N +
      Models.stake (effectiveWeight x.state) ((refKeys x.state).filter (SlashedAt u.state ·)) := by
    rw [hN]
    unfold Models.stake
    rw [← Finset.sum_filter_add_sum_filter_not ((refKeys x.state) \ Q) (SlashedAt u.state ·)]
    have slashed : ∑ k ∈ ((refKeys x.state) \ Q).filter (SlashedAt u.state ·), (effectiveWeight
        x.state) k ≤ ∑ k ∈ ((refKeys x.state).filter (SlashedAt u.state ·)), (effectiveWeight
        x.state) k :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ Finset.sdiff_subset)
    have apart : Disjoint ((refKeys x.state ∩ refKeys u.state) \ Q) (((refKeys x.state \ refKeys
        u.state) \ Q).filter (¬ SlashedAt u.state ·)) := by
      refine Finset.disjoint_left.mpr fun k one two => ?_
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter] at one two
      exact two.1.1.2 one.1.2
    have cover : ∑ k ∈ ((refKeys x.state) \ Q).filter (¬ SlashedAt u.state ·), (effectiveWeight
        x.state) k ≤ ∑ k ∈ ((refKeys x.state ∩ refKeys u.state) \ Q) ∪ (((refKeys x.state \ refKeys
        u.state) \ Q).filter (¬ SlashedAt u.state ·)), (effectiveWeight x.state) k := by
      refine Finset.sum_le_sum_of_subset fun k member => ?_
      simp only [Finset.mem_filter, Finset.mem_sdiff] at member
      by_cases inU : k ∈ refKeys u.state
      · exact Finset.mem_union_left _ (by
          simp only [Finset.mem_sdiff, Finset.mem_inter]; exact ⟨⟨member.1.1, inU⟩, member.1.2⟩)
      · exact Finset.mem_union_right _ (by
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨⟨⟨member.1.1, inU⟩, member.1.2⟩, member.2⟩)
    rw [Finset.sum_union apart] at cover
    omega
  have stakeV : Models.stake (effectiveWeight x.state) ((refKeys x.state ∩ Q).filter (· ∈
      excluded)) ≤ Models.stake (effectiveWeight x.state) excluded := by
    unfold Models.stake
    exact Finset.sum_le_sum_of_subset fun k member => (Finset.mem_filter.mp member).2
  have riseLe (S : Finset BLSPubkey) (sub : S ⊆ (refKeys x.state)) :
      eligibleRise pre high S ≤ eligibleRise pre high (refKeys x.state) :=
    Finset.sum_le_sum_of_subset sub
  have fixedLe (S : Finset BLSPubkey) (sub : S ⊆ (refKeys x.state)) :
      fixedFallChargesOn x S events ≤ fixedFallChargesOn x (refKeys x.state) events :=
    Finset.sum_le_sum_of_subset sub
  have fixedSplit : fixedFallChargesOn x ((refKeys x.state) \ Q) events + fixedFallChargesOn x
      ((refKeys x.state ∩ Q).filter (· ∈ excluded)) events ≤
      fixedFallChargesOn x (refKeys x.state) events := by
    unfold fixedFallChargesOn
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun k one two => by
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter] at one two
      exact one.2 two.1.2)]
    exact Finset.sum_le_sum_of_subset (Finset.union_subset subQ subV)
  -- The two priced fall sets are disjoint, so their eligible rises share one sum.
  have riseSplit : eligibleRise pre high ((refKeys x.state) \ Q) +
      eligibleRise pre high ((refKeys x.state ∩ Q).filter (· ∈ excluded)) ≤
      eligibleRise pre high (refKeys x.state) := by
    unfold eligibleRise
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun k one two => by
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter] at one two
      exact one.2 two.1.2)]
    exact Finset.sum_le_sum_of_subset (Finset.union_subset subQ subV)
  -- The drift step.
  have split := stateDrift_le_coreMembershipDrift_add pre
  have member := law shared pre high genesis caps raised ring order fits twoSlots
    possessed keys upgraded within
  have balanced := coreBalance_creditedCap shared pre high genesis caps ring bands delays
    withdrawDelay twoSlots lookahead room inHorizon
      possessed keys upgraded within excluded Q recentQ
  have pQ := priced ((refKeys x.state) \ Q) subQ
  have pV := priced ((refKeys x.state ∩ Q).filter (· ∈ excluded)) subV
  have riseQ := riseLe ((refKeys x.state) \ Q) subQ
  have riseV := riseLe ((refKeys x.state ∩ Q).filter (· ∈ excluded)) subV
  have votersRecent : riseChargesCap x u ((refKeys x.state) ∩ Q) events ≤
      riseChargesCap x u ((refKeys x.state) ∩ recentRefKeys u.state) events :=
    Finset.sum_le_sum_of_subset (Finset.inter_subset_inter_left recentQ)
  -- The quorum step.
  have nonvoters := Models.three_mul_nonvoters_le (refKeys x.state) (refKeys u.state) Q
      (effectiveWeight x.state) (effectiveWeight u.state) quorumFact
  -- Each non-voter still in the core falls to its weight at `u` by at most its fall to its least.
  have fallsN2 : ∑ k ∈ ((refKeys x.state ∩ refKeys u.state) \ Q), ((effectiveWeight x.state) k -
      (effectiveWeight u.state) k) ≤ fallChargesOn x ((refKeys x.state ∩ refKeys u.state) \ Q)
      events := by
    unfold fallChargesOn
    refine Finset.sum_le_sum fun k inN2 => ?_
    simp only [Finset.mem_sdiff, Finset.mem_inter] at inN2
    have endLe := minWeight_le_end pre (refKeys_subset_heldRefKeys _ inN2.1.2)
    have fall := refKey_fall_le genesis shared pre pq caps bands delays withdrawDelay twoSlots
      lookahead unique possessed room inH within replayed inN2.1.1
    omega
  have pN2 := priced ((refKeys x.state ∩ refKeys u.state) \ Q) subN2
  have riseN2 := riseLe ((refKeys x.state ∩ refKeys u.state) \ Q) subN2
  have stakeN2 : Models.stake (effectiveWeight x.state) ((refKeys x.state ∩ refKeys u.state) \ Q) ≤
      N := by rw [hN]; exact Nat.le_add_right _ _
  -- The gains of the quorum's current voters: least prices of its entrants, and rises.
  have gains : ∑ k ∈ Q ∩ refKeys u.state, ((effectiveWeight u.state) k - Models.supported (refKeys
      x.state) (effectiveWeight x.state) k) ≤
      ∑ k ∈ (Q ∩ refKeys u.state).filter (· ∉ (refKeys x.state)), (minWeight pre k).getD 0 +
        ∑ k ∈ recentRefKeys u.state, ((effectiveWeight u.state) k - (minWeight pre k).getD 0) := by
    have each : ∀ k ∈ Q ∩ refKeys u.state, (effectiveWeight u.state) k - Models.supported (refKeys
        x.state) (effectiveWeight x.state) k ≤
        (if k ∉ (refKeys x.state) then (minWeight pre k).getD 0 else 0) + ((effectiveWeight
            u.state) k - (minWeight pre k).getD 0) := by
      intro k inQ
      have endLe := minWeight_le_end pre (heldQ (Finset.mem_inter.mp inQ).1)
      unfold Models.supported
      by_cases inR : k ∈ (refKeys x.state)
      · obtain ⟨w, least, le⟩ := minWeight_le_start pre (refKeys_subset_heldRefKeys _ inR)
        simp only [inR, ↓reduceIte, least, Option.getD_some, not_true_eq_false] at endLe ⊢
        omega
      · simp only [inR, ↓reduceIte, not_false_eq_true]
        omega
    refine (Finset.sum_le_sum each).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter]
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset
      (Finset.inter_subset_left.trans recentQ)) _
  have risesRecent := heldKeys_rise_le_cap genesis shared pre pq caps bands delays withdrawDelay
    twoSlots lookahead unique possessed room inH (recentRefKeys u.state)
    (recentRefKeys_subset_heldRefKeys _) within replayed
  -- The quorum's boundary stake: least prices and rises.
  have boundaryStake : Models.stake (effectiveWeight u.state) (Q \ refKeys u.state) ≤
      ∑ k ∈ Q \ refKeys u.state, (minWeight pre k).getD 0 +
        ∑ k ∈ recentRefKeys u.state \ refKeys u.state, ((effectiveWeight u.state) k - (minWeight
            pre k).getD 0) := by
    unfold Models.stake
    have each : ∀ k ∈ Q \ refKeys u.state, (effectiveWeight u.state) k ≤ (minWeight pre k).getD 0 +
        ((effectiveWeight u.state) k - (minWeight pre k).getD 0) := fun k _ => by omega
    refine (Finset.sum_le_sum each).trans ?_
    rw [Finset.sum_add_distrib]
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.sdiff_subset_sdiff recentQ
      (Finset.Subset.refl _))) _
  have risesBoundary := heldKeys_rise_le_cap genesis shared pre pq caps bands delays withdrawDelay
    twoSlots lookahead unique possessed room inH (recentRefKeys u.state \ refKeys u.state)
    (Finset.sdiff_subset.trans (recentRefKeys_subset_heldRefKeys _)) within replayed
  -- The departed keys: least prices, and falls from the balance drift.
  have departedStake : Models.stake (effectiveWeight x.state) (((refKeys x.state \ refKeys u.state)
      \ Q).filter (¬ SlashedAt u.state ·)) ≤ ∑ k ∈ (((refKeys x.state \ refKeys u.state) \
      Q).filter (¬ SlashedAt u.state ·)), (minWeight pre k).getD 0 + ∑ k ∈ (((refKeys x.state \
      refKeys u.state) \ Q).filter (¬ SlashedAt u.state ·)), ((effectiveWeight x.state) k -
      (minWeight pre k).getD 0) := by
    unfold Models.stake
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k inDep => ?_
    simp only [Finset.mem_filter, Finset.mem_sdiff] at inDep
    obtain ⟨w, least, le⟩ := minWeight_le_start pre (refKeys_subset_heldRefKeys _ inDep.1.1.1)
    simp only [least, Option.getD_some]
    omega
  have departedFalls : 2 * ∑ k ∈ (((refKeys x.state \ refKeys u.state) \ Q).filter (¬ SlashedAt
      u.state ·)), ((effectiveWeight x.state) k - (minWeight pre k).getD 0) ≤ coreBalanceDrift pre
      := by
    unfold coreBalanceDrift
    have : ∑ k ∈ (((refKeys x.state \ refKeys u.state) \ Q).filter (¬ SlashedAt u.state ·)),
        ((effectiveWeight x.state) k - (minWeight pre k).getD 0) ≤
        ∑ k ∈ (refKeys x.state).filter (¬ SlashedAt u.state ·), ((effectiveWeight x.state) k -
            (minWeight pre k).getD 0) := by
      refine Finset.sum_le_sum_of_subset fun k inDep => ?_
      simp only [Finset.mem_filter, Finset.mem_sdiff] at inDep ⊢
      exact ⟨inDep.1.1.1, inDep.2⟩
    omega
  have balanceCap := coreBalanceLawCap shared pre high genesis caps ring bands delays withdrawDelay
    twoSlots horizon room inHorizon possessed keys upgraded within
  have allowance := quorumAllowance_le_membershipDrift pre Q recentQ
  -- Collect the two steps.
  refine ⟨N, ?_, ?_⟩
  · have tLe : stateDrift x u - voterCredit excluded Q x u ≤
        budget x high + openingRotation x + 2 * pinCarryExcess (config := config) x.state +
          creditedChargesCapAt excluded Q pre high := by omega
    have scaled := Nat.mul_le_mul_left (penaltyRateDen preset config T) tLe
    unfold creditedChargesCapAt at scaled
    rw [tailEv] at scaled
    unfold formBDriftRateAt formBDriftChargesAt
    rw [tailEv]
    have stakeQ := Nat.mul_le_mul_left (penaltyRateNum preset config W L T bound) outsideStake
    have stakeV' := Nat.mul_le_mul_left (penaltyRateNum preset config W L T bound) stakeV
    have riseQ' := Nat.mul_le_mul_left (penaltyRateNum preset config W L T bound) riseQ
    have riseV' := Nat.mul_le_mul_left (penaltyRateNum preset config W L T bound) riseV
    have riseSplit' := Nat.mul_le_mul_left (penaltyRateNum preset config W L T bound) riseSplit
    have fixed' := Nat.mul_le_mul_left (penaltyRateDen preset config T) fixedSplit
    have voters' := Nat.mul_le_mul_left (penaltyRateDen preset config T) votersRecent
    have fixedQ' := Nat.mul_le_mul_left (penaltyRateDen preset config T)
      (fixedLe ((refKeys x.state) \ Q) subQ)
    ring_nf at scaled pQ pV stakeQ stakeV' riseQ' riseV' riseSplit' fixed' fixedQ' voters' ⊢
    linarith only [scaled, pQ, pV, stakeQ, stakeV', riseQ', riseV', riseSplit', fixed', fixedQ',
      voters']
  · have scaled := Nat.mul_le_mul_left (penaltyRateDen preset config T) nonvoters
    unfold formBQuorumChargesAt
    rw [tailEv]
    have falls' := Nat.mul_le_mul_left (2 * (penaltyRateDen preset config T)) fallsN2
    have stakeN2' := Nat.mul_le_mul_left (penaltyRateNum preset config W L T bound) stakeN2
    have riseN2' := Nat.mul_le_mul_left (penaltyRateNum preset config W L T bound) riseN2
    have fixedN2' := Nat.mul_le_mul_left (penaltyRateDen preset config T) (fixedLe ((refKeys
        x.state ∩ refKeys u.state) \ Q) subN2)
    have gains' := Nat.mul_le_mul_left (penaltyRateDen preset config T) gains
    have rises' := Nat.mul_le_mul_left (penaltyRateDen preset config T) risesRecent
    have boundary' := Nat.mul_le_mul_left (penaltyRateDen preset config T) boundaryStake
    have boundaryRises' := Nat.mul_le_mul_left (penaltyRateDen preset config T) risesBoundary
    have departed' := Nat.mul_le_mul_left (penaltyRateDen preset config T) departedStake
    have departedFalls3 : 3 * ∑ k ∈ (((refKeys x.state \ refKeys u.state) \ Q).filter
        (¬ SlashedAt u.state ·)), (effectiveWeight x.state k - (minWeight pre k).getD 0) ≤
        2 * (coreBalanceBudget x high + balanceChargesCap pre high) := by omega
    have mins : ∑ k ∈ (Q ∩ refKeys u.state).filter (· ∉ refKeys x.state), (minWeight pre k).getD 0 +
        3 * ∑ k ∈ Q \ refKeys u.state, (minWeight pre k).getD 0 +
        3 * ∑ k ∈ (((refKeys x.state \ refKeys u.state) \ Q).filter (¬ SlashedAt u.state ·)),
          (minWeight pre k).getD 0 ≤
        2 * (budget x high + openingRotation x + 2 * pinCarryExcess (config := config) x.state) :=
            by
      omega
    have departedFalls' := Nat.mul_le_mul_left (penaltyRateDen preset config T) departedFalls3
    have mins' := Nat.mul_le_mul_left (penaltyRateDen preset config T) mins
    have nonneg := Nat.zero_le (penaltyRateNum preset config W L T bound *
      Models.stake (effectiveWeight x.state)
        (((refKeys x.state \ refKeys u.state) \ Q).filter (¬ SlashedAt u.state ·)))
    rw [hN] at stakeN2' ⊢
    ring_nf at scaled falls' pN2 stakeN2' riseN2' fixedN2' gains' rises' boundary' ⊢
    ring_nf at boundaryRises' departed' departedFalls' mins'
    linarith only [scaled, falls', pN2, riseN2', fixedN2', gains', rises', boundary',
      boundaryRises', departed', departedFalls', mins', nonneg]

/-- **Form B holds for any membership budget whose law holds** (pq-orbit-swarm task 479, step 3b).

The credited bound is `accountable_safety_credited`. Each tail's credited drift is a maximum.

At its largest quorum, the drift is the membership drift and `coreBalance_credited`'s charges.

The falls are priced at the rate by `leakPenaltySum_le_rate`, the rest of the charges as named.

The quorum step and `quorumAllowance_le_membershipDrift` bound the non-voters.

`Models.formB_step` combines the three. -/
theorem accountableDriftBoundPqCredited_of_law {budget : ForkedBeaconState preset → Nat → Nat}
    (law : CoreMembershipLawPqWith (preset := preset) (config := config) (checks := checks)
      budget) (W L T U bound : Nat) :
    AccountableDriftBoundPqCreditedWith (preset := preset) (config := config) (checks := checks)
      budget W L T U bound := by
  intro g x a b shared left right parameters genesis possessed caps raised window order fits bands
    delays withdrawDelay twoSlots room upgraded start enoughA enoughB ordered conflict
    lookahead recovers windowW short scored positive pricedLeft pricedRight high C acc ra rd
    membership orbit Ra Rd Ga Gd
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr (.inr keys)
  rcases accountable_safety_credited shared left right parameters genesis (fun _ => upgraded)
    possessed enoughA enoughB ordered conflict with evidence | collision
  · rcases evidence with bound | hashes
    · refine .inl fun rate => ?_
      -- The horizon `fin(b) + 1` does not overflow: `fin(b)` is at most `b`'s current epoch.
      have finLe := UInt64.le_iff_toNat_le.mp
        ((shared.append right).finalized_le_currentEpoch genesis.invariant)
      have notFar := getCurrentEpoch_succ_lt_farFuture twoSlots b.state
      have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      have inHorizon : b.state.finalizedCheckpoint.epoch.toNat + 1 ≤
          (b.state.finalizedCheckpoint.epoch + 1).toNat := by
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      -- Each tail's credited drift meets both steps, at its own largest charges.
      have side : ∀ {y : ForkedBeaconState preset} (tail : Run config checks x y),
          PricedWindow tail high L T U →
          FormBGood ra rd C acc
            (Run.derivedOver high (fun pre => formBDriftRateAt pre high) tail)
            (membership + 3 * orbit +
              Run.derivedOver high (fun pre => formBDriftChargesAt pre high) tail)
            (Run.derivedOver high (fun pre => 2 * eligibleRise pre high (refKeys x.state)) tail)
            (2 * membership + 2 * orbit +
              Run.derivedOver high (fun pre => formBQuorumChargesAt pre high) tail)
            (derivedCreditedDrift (accountableKeys shared left right) high tail) := by
        intro y tail priced
        refine derivedCreditedDrift_of_splits _ high start tail _
          (fun s t one two => one.max two) ?_
        intro u pre post same within
        unfold creditedStateDrift
        refine Finset.sup_induction (FormBGood.zero _ _ _ _ _ _ _ _)
          (fun s one t two => one.max two) ?_
        intro Q quorum
        obtain ⟨fewHere, -, -⟩ := priced pre post same within
        -- The premises at each state that splits the prefix are those of the tail there.
        have along : ∀ {m : ForkedBeaconState preset} (pre' : Run config checks x m)
            (rest : Run config checks m u), pre = pre'.append rest →
            tail = pre'.append (rest.append post) ∧
              (getCurrentEpoch m.state).toNat ≤ high + 1 := by
          intro m pre' rest split
          refine ⟨by rw [same, split, Run.append_assoc], ?_⟩
          have := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
          omega
        have good := formBGood_at law shared pre high (accountableKeys shared left right) genesis
          caps raised window order fits bands delays withdrawDelay twoSlots lookahead recovers room
          inHorizon possessed keys upgraded within (by omega) (W := W)
          (by unfold windowEpochs at windowW; simp only [epochAt]; omega) fewHere scored positive
          (fun pre' rest split => by
            obtain ⟨whole, early⟩ := along pre' rest split
            exact (priced pre' (rest.append post) whole early).2.1)
          (fun pre' rest split => by
            obtain ⟨whole, early⟩ := along pre' rest split
            exact (priced pre' (rest.append post) whole early).2.2) Q quorum
        refine good.mono ?_ ?_ ?_ ?_
        · exact Run.le_derivedOver high (fun pre => formBDriftRateAt pre high) tail pre post same
            within
        · exact Nat.add_le_add_left (Run.le_derivedOver high
            (fun pre => formBDriftChargesAt pre high) tail pre post same within) _
        · exact Run.le_derivedOver high (fun pre => 2 * eligibleRise pre high (refKeys x.state))
            tail pre post same within
        · exact Nat.add_le_add_left (Run.le_derivedOver high
            (fun pre => formBQuorumChargesAt pre high) tail pre post same within) _
      have onLeft := side left pricedLeft
      have onRight := side right pricedRight
      have both := (onLeft.mono (le_max_left _ _) (Nat.add_le_add_left (le_max_left _ _) _)
          (le_max_left _ _) (Nat.add_le_add_left (le_max_left _ _) _)).max
        (onRight.mono (le_max_right _ _) (Nat.add_le_add_left (le_max_right _ _) _)
          (le_max_right _ _) (Nat.add_le_add_left (le_max_right _ _) _))
      obtain ⟨N, drift, quorum⟩ := both
      exact Models.formB_step rate bound drift quorum
    · exact .inr (.inl hashes)
  · exact .inr (.inr collision)

/-- **Form B at the membership budget at the pin churns.** -/
theorem accountableDriftBoundPqCredited (W L T U bound : Nat) :
    AccountableDriftBoundPqCreditedWith (preset := preset) (config := config) (checks := checks)
      (coreMembershipBudgetPq (config := config)) W L T U bound :=
  accountableDriftBoundPqCredited_of_law coreMembershipLawPq W L T U bound

/-- **Form B at the net membership budget** (pq-orbit-swarm task 483). -/
theorem accountableDriftBoundPqCreditedNet (W L T U bound : Nat) :
    AccountableDriftBoundPqCreditedWith (preset := preset) (config := config) (checks := checks)
      (coreMembershipBudgetPqNet (config := config)) W L T U bound :=
  accountableDriftBoundPqCredited_of_law coreMembershipLawPqNet W L T U bound

/-! ## Mainnet rows

The rows read task 494's reference state, with scores 0 at `x`.

`formBRows_mainnet` reads W = 860 epochs, and `formBWindowRows_mainnet` reads W = 256 and 1,575.

Every row is conditional on `floor` (T = 34,000,000 ETH) on each prefix of either tail.

Each such prefix ends by `fin(b) + 1`.

The first two rows are also conditional on `few` at L = 0 and 51.

Every row is also conditional on no key newly slashed on either tail.

The rows measure the leak coefficient only.

Terms priced elsewhere, not shown to be 0 here:

- the membership terms, by task 415 and task 483;
- the orbit term, which does not scale with stake, by task 494's rows.

Terms set to 0, each for a stated reason:

- the eligible rise: every key is at `MAX_EFFECTIVE_BALANCE_IZAR` at `x`;
- the slashed opening stake: no key is newly slashed on either tail;
- the partials, the deficits and the rises, as in task 494. -/

/-- The floor of the reference state, 34,000,000 ETH. -/
def referenceFloorMainnet : Nat := 34000000 * 10 ^ 9

/-- Form B's leak points at the rate `a / d`, in millionths of the core: at least `p`, below `p +
    1`.

They are `1/3 − (1 − 4ℓ/(3 − 2ℓ))/(3 + 2ℓ) = (18ad − 4a²) / (3·(9d² − 4a²))` for `ℓ = a / d`. -/
def formBPointsWithin (a d p : Nat) : Prop :=
  3 * (9 * d * d - 4 * a * a) * p ≤ 10 ^ 6 * (18 * a * d - 4 * a * a) ∧
    10 ^ 6 * (18 * a * d - 4 * a * a) < 3 * (9 * d * d - 4 * a * a) * (p + 1)

/-- The leak points as charged without the credit, `(4/3)·ℓ`, in millionths of the core. -/
def creditlessPointsWithin (a d p : Nat) : Prop :=
  3 * d * p ≤ 10 ^ 6 * (4 * a) ∧ 10 ^ 6 * (4 * a) < 3 * d * (p + 1)

instance (a d p : Nat) : Decidable (formBPointsWithin a d p) := by
  unfold formBPointsWithin; infer_instance

instance (a d p : Nat) : Decidable (creditlessPointsWithin a d p) := by
  unfold creditlessPointsWithin; infer_instance

/-- **The leak points of the capped ring at W = 860 epochs, decided from `Config.mainnet`.**

With no leak epoch: 0.0254 points without the credit, 0.0127 with form B.

With 51 leak epochs first, task 494's tolerance: 0.3639 and 0.1818.

With every epoch a leak epoch, the bound at `L = W`: 2.9678 and 1.4768.

In each row `2ℓ ≤ 3`, so form B's conclusion applies. -/
theorem formBRows_mainnet :
    let rate := fun W L => penaltyRateNum Preset.mainnet Config.mainnet W L referenceFloorMainnet 0
    let d := penaltyRateDen Preset.mainnet Config.mainnet referenceFloorMainnet
    (2 * rate 860 860 ≤ 3 * d) ∧
    (creditlessPointsWithin (rate 860 0) d 254 ∧ formBPointsWithin (rate 860 0) d 127) ∧
    (creditlessPointsWithin (rate 860 51) d 3639 ∧ formBPointsWithin (rate 860 51) d 1818) ∧
    (creditlessPointsWithin (rate 860 860) d 29678 ∧
      formBPointsWithin (rate 860 860) d 14768) := by
  have root : Nat.sqrt (34000000 * 10 ^ 9) = 184390889 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [penaltyRateNum, penaltyRateDen, referenceFloorMainnet, root]
  decide +kernel

/-- **The leak points at W = 256 and 1,575 epochs with `L = W`, decided from `Config.mainnet`.**

ℓ is at least 0.20176% and 7.43255%, below the next ten-millionth, and `2ℓ ≤ 3` in both.

Without the credit 0.2690 and 9.9100 points, with form B 0.1344 and 4.8851. -/
theorem formBWindowRows_mainnet :
    let rate := fun W => penaltyRateNum Preset.mainnet Config.mainnet W W referenceFloorMainnet 0
    let d := penaltyRateDen Preset.mainnet Config.mainnet referenceFloorMainnet
    (2 * rate 1575 ≤ 3 * d) ∧
    (d * 20176 ≤ 10 ^ 7 * rate 256 ∧ 10 ^ 7 * rate 256 < d * 20177) ∧
    (creditlessPointsWithin (rate 256) d 2690 ∧ formBPointsWithin (rate 256) d 1344) ∧
    (d * 743255 ≤ 10 ^ 7 * rate 1575 ∧ 10 ^ 7 * rate 1575 < d * 743256) ∧
    (creditlessPointsWithin (rate 1575) d 99100 ∧ formBPointsWithin (rate 1575) d 48851) := by
  have root : Nat.sqrt (34000000 * 10 ^ 9) = 184390889 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [penaltyRateNum, penaltyRateDen, referenceFloorMainnet, root]
  decide +kernel

end EthLib.Consensus.DirectSafety
