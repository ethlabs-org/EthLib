module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.BoundaryPricing
public import EthLib.Consensus.Proofs.AccountableSafetyPq.DirectShareJoint

/-!
# Proofs: refill rises once, on task 512's exact split

A recent key's partial is real stake only when a later credit refills it.

So each recent key that is not on the boundary takes its credit form, at weight 1.

That discharges two labels of the capped W = 860 row and leaves two observed run terms: task 515.
-/

@[expose] public section

namespace EthLib.Consensus

open Base DirectSafety Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The slashing credits -/

/-- **From PQ, a tail that newly slashes no position credits nothing from slashings.**

A slashing event credits at most one whistleblower share per position it newly slashes. -/
theorem Run.slashingCredits_eq_zero {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset) {high : Nat}
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (noSlashing : (newlySlashed x y).card = 0) :
    sourceCredits .slashings events = 0 := by
  obtain ⟨support, once⟩ := history.whistleblower_sites genesis tail pq caps replayed
  obtain ⟨found, foundOk, bounded⟩ := history.balanceEvents_bounded tail genesis high
  rw [replayed, Except.ok.injEq] at foundOk
  subst foundOk
  have empty : newlySlashed x y = ∅ := Finset.card_eq_zero.mp noSlashing
  -- No event newly slashes a position, since none is newly slashed from `x` to `y`.
  have none : ∀ e ∈ events, ∀ i : Nat, (!(e.before.state.validators.data[i]?.map (·.slashed)).getD true &&
      (e.after.state.validators.data[i]?.map (·.slashed)).getD false) = false := by
    intro e member i
    by_contra fresh
    simp only [Bool.not_eq_false] at fresh
    have one := once i
    have positive : 0 < events.countP fun e =>
        !(e.before.state.validators.data[i]?.map (·.slashed)).getD true &&
          (e.after.state.validators.data[i]?.map (·.slashed)).getD false :=
      List.countP_pos_iff.mpr ⟨e, member, fresh⟩
    split at one
    · rename_i marked
      have inside : i ∈ newlySlashed x y := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, marked⟩
        by_contra outside
        have absent : y.state.validators.data[i]? = none :=
          Array.getElem?_eq_none (Nat.le_of_not_lt outside)
        simp [absent] at marked
      rw [empty] at inside
      exact absurd inside (Finset.notMem_empty i)
    · omega
  unfold sourceCredits
  refine List.sum_eq_zero fun c member => ?_
  obtain ⟨e, inEvents, rfl⟩ := List.mem_map.mp member
  split
  · rename_i slash
    have limit := support e inEvents slash
    have zero : e.creditLimit = 0 := by
      refine Nat.eq_zero_of_le_zero (limit.trans (Nat.le_of_eq ?_))
      exact Finset.sum_eq_zero fun i _ => by simp [none e inEvents i]
    have funded := (bounded e inEvents).1
    omega
  · rfl

/-! ## The charges per key without the fall partials, with each recent key by credits -/

/-- The balance charges per key, without the partials of the falls. -/
noncomputable def balanceChargesMinNoPartials {x u : ForkedBeaconState preset}
    (tail : Run config checks x u) (high : Nat) : Nat :=
  2 * fallPenaltiesAt x (tailEvents tail high) +
    riseChargesMin tail (recentRefKeys u.state) (tailEvents tail high) +
    2 * riseChargesMin tail (recentRefKeys u.state \ refKeys u.state) (tailEvents tail high)

/-- **The charges per key weigh each partial of a reference key of `x` twice.** -/
theorem balanceChargesMin_eq_noPartials {x u : ForkedBeaconState preset}
    (tail : Run config checks x u) (high : Nat) :
    balanceChargesMin tail high =
      balanceChargesMinNoPartials tail high +
        2 * partialsOf x (refKeys x.state) (tailEvents tail high) := by
  unfold balanceChargesMin balanceChargesMinNoPartials fallChargesAt fallPenaltiesAt partialsOf
  rw [Finset.sum_add_distrib]
  ring

open DirectSafety.Apriori.Internal in
/-- **Each recent key by credits, the boundary's two extra copies observed, the fall partials out.**

The rises' partials and the headroom of keys absent at `x` take no term: the credit form has none.

The consolidation credits, the conversion excess and the block rewards stay as observed terms. -/
theorem Run.balanceChargesMinNoPartials_le_refill {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x u) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (unique : PubkeysDistinct x.state)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (short : (getCurrentEpoch u.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} (within : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    {T U : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    (noSlashing : (newlySlashed x u).card = 0) :
    balanceChargesMinNoPartials tail high ≤
      2 * (tail.flagsPrice (refKeys x.state).card T U +
          tail.inactivityPenalties ((refKeys x.state).image (keyPosition x.state))) +
        ∑ j ∈ (recentRefKeys u.state).image (keyPosition u.state),
          (events.map (rewardCredit j)).sum +
        (x.state.depositBalanceToConsume (Nat.le_trans (by decide) pq)).toNat +
        (epochAt u - epochAt x) * depositChurnCap config .pq +
        sourceCredits .consolidations events +
        (recentRefKeys u.state).card * StakeFall.windowTerm preset +
        ∑ k ∈ recentRefKeys u.state, openingSurplusAt x (keyPosition u.state k) +
        ∑ k ∈ recentRefKeys u.state, conversionExcess (keyPosition u.state k) tail +
        2 * riseChargesMin tail (recentRefKeys u.state \ refKeys u.state) events := by
  classical
  have tailEv : tailEvents tail high = events := by
    simp [tailEvents, replayed, Except.toOption]
  have presentX : ∀ k ∈ refKeys x.state, ∃ v ∈ x.state.validators.data.toList, v.pubkey = k :=
    fun k member => present_of_recentRefKeys (refKeys_subset_recentRefKeys _ member)
  have fallPen := Run.penalties_keys_le_inactivity genesis history tail pq caps lookahead delay
    short replayed (refKeys x.state) (Nat.le_refl _) presentX
    (fun k member => keyPosition_lt (presentX k member))
    (fun k member flagged => by
      obtain ⟨v, read, key⟩ := keyPosition_spec (presentX k member)
      simp only [slashedFlagAt, read, Option.map_some, Option.some.injEq] at flagged
      simp only [refKeys, Finset.mem_filter] at member
      exact member.2 ⟨v, Array.mem_toList_iff.mpr (Array.mem_of_getElem? read), key, flagged⟩)
    positive floor uplift
  rw [noSlashing, Nat.zero_mul, Nat.add_zero] at fallPen
  -- Every recent key takes its credit form, which bounds its per-key minimum.
  have credited : riseChargesMin tail (recentRefKeys u.state) events ≤
      ∑ k ∈ recentRefKeys u.state, creditRiseAt tail (keyPosition u.state k) events :=
    Finset.sum_le_sum fun _ _ => Nat.min_le_right _ _
  have credits := Run.recentCreditRises_le_depositChurn genesis history tail pq caps lookahead
    unique delay within replayed (recentRefKeys u.state) (Finset.Subset.refl _)
  have slashings := Run.slashingCredits_eq_zero genesis history tail pq caps replayed noSlashing
  unfold balanceChargesMinNoPartials fallPenaltiesAt
  rw [tailEv]
  omega

/-! ## The capped mainnet row with each recent key by credits

The floor is 34,000,000 ETH and the uplift is 10 at every split state.

The starting scores and newly slashed count are zero, with at most 7,168 / 14,336 keys.

`B` is the observed boundary minimum before its two extra copies, as in task 512.

`D` is the remaining observed price at its headline weights, listed in PQ-FORK. -/

/-- The capped row: the falls' penalties, one reward and deposit price for the recent keys. -/
def refillRowMainnet (n L B D : Nat) : Nat :=
  2 * leakPenaltySum Preset.mainnet Config.mainnet (flagRowMainnet 10 7168)
      (7168 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) 0 n L +
    14336 * StakeFall.windowTerm Preset.mainnet + n * rewardRowMainnet 10 14336 +
    n * depositChurnCap Config.mainnet .pq + 2 * B + D

/-- At W = 860 without leaks, twice the row is 534,189.860861360 ETH plus `4 · B + 2 · D`. -/
theorem refillRowMainnet_noLeak (B D : Nat) :
    2 * refillRowMainnet 860 0 B D = 534189860861360 + 4 * B + 2 * D := by
  obtain ⟨one, -, -, -⟩ := flagRowMainnet_values
  have reward := rewardRowMainnet_values.1
  have fixed : 2 * refillRowMainnet 860 0 0 0 = 534189860861360 := by
    simp only [refillRowMainnet, one, reward, depositChurnCap_pq_mainnet, leakPenaltySum_eq_rec]
    decide +kernel
  simp only [refillRowMainnet] at fixed ⊢
  omega

/-- **The W = 860 row fits the room exactly when `4 · B + 2 · D` fits 275,588.139138640 ETH.** -/
theorem refillRowMainnet_fits_iff (B D : Nat) :
    2 * refillRowMainnet 860 0 B D ≤ 809778 * 10 ^ 9 ↔ 4 * B + 2 * D ≤ 275588139138640 := by
  rw [refillRowMainnet_noLeak]
  omega

/-- **With `D = 0`, the boundary allowance is 68,897.034784660 ETH, sharp to one Gwei.**

This is a sensitivity in observed charges, not a protocol bound on the boundary. -/
theorem refillRowMainnet_boundary_limit :
    2 * refillRowMainnet 860 0 68897034784660 0 ≤ 809778 * 10 ^ 9 ∧
      809778 * 10 ^ 9 < 2 * refillRowMainnet 860 0 68897034784661 0 ∧
      ∀ B, 2 * refillRowMainnet 860 0 B 0 ≤ 809778 * 10 ^ 9 ↔ B ≤ 68897034784660 := by
  simp only [refillRowMainnet_noLeak]
  refine ⟨by omega, by omega, ?_⟩
  intro B
  omega

end EthLib.Consensus
