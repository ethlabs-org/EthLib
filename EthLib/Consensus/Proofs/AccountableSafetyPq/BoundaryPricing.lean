module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.RiseMinPerKey
public import EthLib.Consensus.Proofs.AccountableSafetyPq.WsPeriod

/-! # Proofs: price recent rises once and retain the boundary's extra charge -/

@[expose] public section

namespace EthLib.Consensus

open Base DirectSafety Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Only boundary keys pay three copies of their per-key minimum. -/
theorem balanceChargesMin_eq_boundary {x u : ForkedBeaconState preset}
    (tail : Run config checks x u) (high : Nat) :
    balanceChargesMin tail high =
      2 * fallChargesAt x (tailEvents tail high) +
        riseChargesMin x u (refKeys u.state) (tailEvents tail high) +
        3 * riseChargesMin x u (recentRefKeys u.state \ refKeys u.state)
          (tailEvents tail high) := by
  classical
  have split := Finset.sum_sdiff (refKeys_subset_recentRefKeys u.state)
    (f := fun k => riseMinAt x u (keyPosition u.state k) (tailEvents tail high))
  unfold balanceChargesMin riseChargesMin
  omega

/-- Price falls and recent rises, retaining the boundary's two extra copies without relaxation.

Keys in `C` use credits; the others use headroom.

The boundary charge retains each key's minimum, including keys absent at the start. -/
theorem Run.balanceChargesMin_le_boundary {g x u : ForkedBeaconState preset}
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
        (tail.flagsPrice (recentRefKeys u.state \ C).card T U +
          tail.inactivityPenalties (((recentRefKeys u.state \ C).filter
            (fun k => keyPosition u.state k < x.state.validators.data.size)).image
              (keyPosition u.state)) +
          (newlySlashed x u).card * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) +
          partialsOf u (recentRefKeys u.state \ C) events +
          (recentRefKeys u.state \ C).card * StakeFall.windowTerm preset +
          headroomOf x u (recentRefKeys u.state \ C) + deficitOf x u (recentRefKeys u.state \ C) +
          ∑ k ∈ C, creditRiseAt x (keyPosition u.state k) events) +
        2 * riseChargesMin x u (recentRefKeys u.state \ refKeys u.state) events := by
  classical
  have tailEv : tailEvents tail high = events := by
    simp [tailEvents, replayed, Except.toOption]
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
  have split := Finset.sum_sdiff sub (f := fun k => riseMinAt x u (keyPosition u.state k) events)
  have credited : ∑ k ∈ C, riseMinAt x u (keyPosition u.state k) events ≤
      ∑ k ∈ C, creditRiseAt x (keyPosition u.state k) events :=
    Finset.sum_le_sum fun _ _ => Nat.min_le_right _ _
  have each : ∀ k ∈ (recentRefKeys u.state \ C), riseMinAt x u (keyPosition u.state k) events ≤
      (if keyPosition u.state k < x.state.validators.data.size then
          StakeFall.penalties (keyPosition u.state k) events else 0) +
        StakeFall.partials (keyPosition u.state k) events + StakeFall.windowTerm preset +
        (if keyPosition u.state k < x.state.validators.data.size then
            StakeFall.capAt u (keyPosition u.state k) - effectiveAt x (keyPosition u.state k)
          else effectiveAt u (keyPosition u.state k)) +
        (openingDeficitAt x (keyPosition u.state k) +
          StakeFall.openingSweepExcessAt x (keyPosition u.state k)) := by
    intro k _
    refine (riseMinAt_le_cap x u _ events).trans ((Nat.min_le_right _ _).trans ?_)
    by_cases here : keyPosition u.state k < x.state.validators.data.size
    · simp only [here, ↓reduceIte]; omega
    · simp only [here, ↓reduceIte]; omega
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
  unfold riseChargesMin
  simp only [partialsOf, headroomOf, deficitOf, Finset.sum_add_distrib] at fallEq riseSum ⊢
  omega

open DirectSafety.Apriori.Internal in
/-- Recent keys, including new keys, share one activation-churn charge for their credits.

Rewards, consolidations and slashing credits remain separate sources. -/
theorem Run.recentCreditRises_le_depositChurn {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x u) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (unique : PubkeysDistinct x.state)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {high : Nat} (within : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (C : Finset BLSPubkey) (sub : C ⊆ recentRefKeys u.state) :
    ∑ k ∈ C, creditRiseAt x (keyPosition u.state k) events ≤
      ∑ j ∈ C.image (keyPosition u.state), (events.map (rewardCredit j)).sum +
        (x.state.depositBalanceToConsume (Nat.le_trans (by decide) pq)).toNat +
        (epochAt u - epochAt x) * depositChurnCap config .pq +
        sourceCredits .slashings events + sourceCredits .consolidations events +
        C.card * StakeFall.windowTerm preset +
        ∑ k ∈ C, openingSurplusAt x (keyPosition u.state k) := by
  classical
  have sources := Run.creditRises_le_sources genesis history tail pq replayed C sub
  have uniqueU :=
    (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps (.of_izar_le (Nat.le_trans
      (by decide) pq))).2 unique
  have pqU : .pq ≤ u.fork := Nat.le_trans pq (fork_le_of_chainSteps tail.chainSteps)
  have deposits := Run.depositCredits_le genesis history tail Run.nil pq caps within replayed
    delay (C.image (keyPosition u.state)) (by
      intro j member
      obtain ⟨k, inC, rfl⟩ := Finset.mem_image.mp member
      exact live_of_recentRefKeys genesis (history.append tail) pqU lookahead uniqueU (sub inC))
  omega

/-! ## Conditional capped-mainnet rows

The floor is 34,000,000 ETH and the uplift is 10 at every split state.

The starting scores and newly slashed count are zero.

The reference and recent counts are bounded by 7,168 and 14,336.

Present keys have zero initial headroom; absent keys use the credit form.

All recent keys are allowed both the penalty price and the reward price, conservatively.

Deposits pay the activation churn once; `D` retains the other observed charges.

Those include deposit carry, block rewards, and consolidation and slashing credits.

Partials, opening deficits and surpluses, and any nonzero present headroom also remain in `D`.

The parameter `B` is the observed boundary minimum sum, not an assumed churn bound. -/

/-- The capped row, with one recent-rise price and two extra observed boundary copies. -/
def boundaryRowMainnet (n L B D : Nat) : Nat :=
  2 * leakPenaltySum Preset.mainnet Config.mainnet (flagRowMainnet 10 7168)
      (7168 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat) 0 n L +
    leakPenaltySum Preset.mainnet Config.mainnet (flagRowMainnet 10 14336)
      (14336 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat) 0 n L +
    14336 * StakeFall.windowTerm Preset.mainnet + n * rewardRowMainnet 10 14336 +
    n * depositChurnCap Config.mainnet .pq + 2 * B + D

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

At W = 860 without leaks, the unlabelled remainder is exactly `4 * B + 2 * D`. -/
theorem boundaryRowMainnet_noLeak (B D : Nat) :
    2 * boundaryRowMainnet 860 0 B D = 760564266265920 + 4 * B + 2 * D := by
  obtain ⟨one, two, -, -⟩ := flagRowMainnet_values
  have reward := rewardRowMainnet_values.1
  have fixed : 2 * boundaryRowMainnet 860 0 0 0 = 760564266265920 := by
    simp only [boundaryRowMainnet, one, two, reward, depositChurnCap_pq_mainnet,
      leakPenaltySum_eq_rec]
    decide +kernel
  simp only [boundaryRowMainnet] at fixed ⊢
  omega

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

The W = 860 row fits exactly when its two observed remainders fit this allowance. -/
theorem boundaryRowMainnet_fits_iff (B D : Nat) :
    2 * boundaryRowMainnet 860 0 B D ≤ 3368139 * 10 ^ 9 ↔
      4 * B + 2 * D ≤ 2607574733734080 := by
  rw [boundaryRowMainnet_noLeak]
  omega

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

With the other observed terms zero, the boundary allowance is sharp to one Gwei.

This is a sensitivity row, not a protocol bound on the boundary. -/
theorem boundaryRowMainnet_boundary_limit :
    2 * boundaryRowMainnet 860 0 651893683433520 0 ≤ 3368139 * 10 ^ 9 ∧
      3368139 * 10 ^ 9 < 2 * boundaryRowMainnet 860 0 651893683433521 0 ∧
      ∀ B, 2 * boundaryRowMainnet 860 0 B 0 ≤ 3368139 * 10 ^ 9 ↔
        B ≤ 651893683433520 := by
  simp only [boundaryRowMainnet_noLeak]
  refine ⟨by omega, by omega, ?_⟩
  intro B
  omega

/-! ## The partial-withdrawal sensitivity

The falls pay two partial prices and the recent rises pay one.

The boundary minimum remains an observed term; it is not replaced by a third global rise price.

This comparison retains the zero absent-headroom label of the earlier queue rows.

It does not also price the absent keys' deposits, as the preceding row does. -/

/-- The partials row at rise weight one, plus the boundary's observed minimum. -/
def boundaryPartialsRowMainnet (W B : Nat) : Nat :=
  2 * (W * flagRowMainnet 10 7168) + W * flagRowMainnet 10 14336 +
    14336 * StakeFall.windowTerm Preset.mainnet +
    3 * ((W - Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat -
      Preset.mainnet.MAX_SEED_LOOKAHEAD.toNat) *
        Models.Network.pinExitChurn Config.mainnet Preset.mainnet) + 2 * B

private theorem boundaryPartialsRowMainnet_eq (W B : Nat) :
    boundaryPartialsRowMainnet W B =
      W * 102588100415 + 21504000000000 + (W - 260) * 6144000000000 + 2 * B := by
  obtain ⟨one, two, -, -⟩ := flagRowMainnet_values
  simp only [boundaryPartialsRowMainnet, one, two, Models.Network.pinExitChurn_mainnet]
  change 2 * (W * 29843811029) + W * 42900478357 + 14336 * 1500000000 +
    3 * ((W - 256 - 4) * (2048 * 10 ^ 9)) + 2 * B = _
  omega

/-- The partials price increases with the window and the observed boundary charge. -/
theorem boundaryPartialsRowMainnet_mono {W V B C : Nat} (epochs : W ≤ V) (boundary : B ≤ C) :
    boundaryPartialsRowMainnet W B ≤ boundaryPartialsRowMainnet V C := by
  rw [boundaryPartialsRowMainnet_eq, boundaryPartialsRowMainnet_eq]
  omega

private theorem directChargesPq_mainnet_eq (W : Nat) :
    directChargesPq Config.mainnet Preset.mainnet W =
      W * 16384000000000 + 157697000000000 := by
  simp only [directChargesPq, Models.Network.pinExitChurn_mainnet,
    Models.Network.pinConsolidationChurn_mainnet]
  change W * (6 * (2048 * 10 ^ 9) + 4 * (1024 * 10 ^ 9)) +
    14 * (8192 * 10 ^ 9) + 4 * (1500000000 * 7168) + 10 ^ 9 = _
  omega

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

The zero-boundary partials sensitivity fits exactly up to W = 713.

The quantified equivalence proves that no larger window fits this row. -/
theorem boundaryPartialsRowMainnet_window :
    10 * (2 * boundaryPartialsRowMainnet 713 0) ≤
        3 * maxRingCore - 10 * directChargesPq Config.mainnet Preset.mainnet 713 ∧
      3 * maxRingCore - 10 * directChargesPq Config.mainnet Preset.mainnet 714 <
        10 * (2 * boundaryPartialsRowMainnet 714 0) ∧
      ∀ W, (10 * (2 * boundaryPartialsRowMainnet W 0) ≤
        3 * maxRingCore - 10 * directChargesPq Config.mainnet Preset.mainnet W) ↔ W ≤ 713 := by
  simp only [boundaryPartialsRowMainnet_eq, directChargesPq_mainnet_eq]
  have core : maxRingCore = 58720256 * 10 ^ 9 := by decide
  rw [core]
  refine ⟨by omega, by omega, ?_⟩
  intro W
  omega

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

Even at zero boundary charge, the partials row fails at W = 860. -/
theorem boundaryPartialsRowMainnet_no_share :
    2 * boundaryPartialsRowMainnet 860 0 = 7592259532713800 ∧
      3 * maxRingCore - 10 * directChargesPq Config.mainnet Preset.mainnet 860 <
        10 * (2 * boundaryPartialsRowMainnet 860 0) := by
  simp only [boundaryPartialsRowMainnet_eq, directChargesPq_mainnet_eq]
  decide +kernel

/-! ## The price of the core of 14,680,064 ETH against its own room

The state is the one of `realCoreObserved` with 1,048,576 orbit candidates.

The rows take `floor` (T = 34,000,000 ETH) and an orbit at 32 ETH, with 1,036 candidates a seat.

The room is 30% of the core less the direct charges at the example's own ceiling.

That ceiling allows an orbit at 8,192 ETH a member, so only the price assumes 32 ETH. -/

/-- The flag price of `K` keys at 2,048 ETH each and an orbit at 32 ETH, 1,036 candidates a seat. -/
def realCoreFlagRow (K : Nat) : Nat :=
  flagPenaltyPrice Preset.mainnet (K * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)
      (34000000 * 10 ^ 9) +
    (1036 - 1) * flagPenaltyPrice Preset.mainnet
      (Config.mainnet.ORBIT_SIZE.toNat * (32 * 10 ^ 9)) (34000000 * 10 ^ 9)

/-- **The tail price over `n` epochs, `L` of them in a leak, with every key at 2,048 ETH.**

It has the shape of `tailChargesRowMainnetAt`, which prices each key at 8,192 ETH.

No theorem bounds a run's charges by this row: a key that joins the core can hold more. -/
def realCorePriceRow (n L : Nat) : Nat :=
  2 * leakPenaltySum Preset.mainnet Config.mainnet (realCoreFlagRow 7168)
      (7168 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) 0 n L +
    3 * (leakPenaltySum Preset.mainnet Config.mainnet (realCoreFlagRow 14336)
      (14336 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) 0 n L +
      14336 * StakeFall.windowTerm Preset.mainnet)

/-- Whether twice the price `B` fits the room of the core of 14,680,064 ETH over `W` epochs. -/
def fitsRealCoreRoom (W B : Nat) : Prop :=
  10 * (directChargesPqAt Config.mainnet Preset.mainnet W (realCoreCeiling (2 ^ 20) W) + 2 * B) ≤
    3 * capCoreMainnet

private theorem realCoreFlagRow_values :
    realCoreFlagRow 7168 = 10805265842 ∧ realCoreFlagRow 14336 = 14069432674 := by
  have root : Nat.sqrt (34000000 * 10 ^ 9) = 184390889 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [realCoreFlagRow, flagPenaltyPrice, root]
  decide

/-- **Arithmetic: with every key at 2,048 ETH and no leak, the price fits up to 613 epochs.**

At 600 epochs it also fits 12 leak epochs, and at 500 epochs it fits 142.

One more epoch, of either kind, does not fit.

The price is not a proved bound on a run's charges (`realCorePriceRow`). -/
theorem realCorePrice_mainnet :
    (fitsRealCoreRoom 613 (realCorePriceRow 613 0) ∧
        ¬ fitsRealCoreRoom 614 (realCorePriceRow 614 0)) ∧
      (fitsRealCoreRoom 600 (realCorePriceRow 600 12) ∧
        ¬ fitsRealCoreRoom 600 (realCorePriceRow 600 13)) ∧
      fitsRealCoreRoom 500 (realCorePriceRow 500 142) ∧
        ¬ fitsRealCoreRoom 500 (realCorePriceRow 500 143) := by
  obtain ⟨one, two⟩ := realCoreFlagRow_values
  simp only [fitsRealCoreRoom, realCorePriceRow, one, two, leakPenaltySum_eq_rec]
  rw [realCoreCeiling_eq (A := 26961655369328136) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 26968894266446851) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 26874694035156575) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 26209997960735215) 8 (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- **With the conditional price of `tailChargesRowMainnetAt`, the same room fits 601 epochs.**

That price takes each key at 8,192 ETH, with the orbit at 32 ETH.

At 500 epochs it fits 28 leak epochs, and at 600 epochs it fits none.

The price has the premises of the rows above it: the floor, the uplift and zero observed terms.

The room has one more, since no theorem shows that a run stays below the ceiling. -/
theorem realCoreTailPrice_mainnet :
    (fitsRealCoreRoom 601 (tailChargesRowMainnetAt 1036 601 0 (32 * 10 ^ 9)) ∧
        ¬ fitsRealCoreRoom 602 (tailChargesRowMainnetAt 1036 602 0 (32 * 10 ^ 9))) ∧
      (fitsRealCoreRoom 600 (tailChargesRowMainnetAt 1036 600 0 (32 * 10 ^ 9)) ∧
        ¬ fitsRealCoreRoom 600 (tailChargesRowMainnetAt 1036 600 1 (32 * 10 ^ 9))) ∧
      fitsRealCoreRoom 500 (tailChargesRowMainnetAt 1036 500 28 (32 * 10 ^ 9)) ∧
        ¬ fitsRealCoreRoom 500 (tailChargesRowMainnetAt 1036 500 29 (32 * 10 ^ 9)) := by
  obtain ⟨one, two, -⟩ := flagRowMainnetAt_values
  simp only [fitsRealCoreRoom, tailChargesRowMainnetAt, one, two, leakPenaltySum_eq_rec]
  rw [realCoreCeiling_eq (A := 26881217472668028) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 26887741995305783) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 26874694035156575) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 26209997960735215) 8 (by decide +kernel) (by decide +kernel)]
  decide +kernel

end EthLib.Consensus
