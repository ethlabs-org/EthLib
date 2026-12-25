module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.TailChargesPricing
public import EthLib.Consensus.Proofs.HonestCoreQuorumRiseFall
import EthLib.Consensus.Proofs.Transition.Totality.ShapeBlock

/-!
# Proofs: the rise charge for existing and new validators

This is pq-orbit-swarm task 500, for the caps that a validator stores from Izar.

From Izar, an existing validator keeps its stored cap by `Run.capAt_eq_of_izar`.

The general bound allows a higher cap and charges credits and opening surplus in that case.

Only a validator absent at `x` pays its full effective balance at the end.
-/

@[expose] public section

namespace EthLib.Consensus

open Base DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## Izar's maximum bounds every cap -/

/-- **From Izar, every cap on a run from genesis is at most Izar's maximum.** -/
theorem capAt_le_izar {g u : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (history : Run config checks g u) (caps : CapOrder preset)
    -- The caps are within Izar's maximum only if that is at least Electra's.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (izar : .izar ≤ u.fork) (i : Nat) :
    StakeFall.capAt u i ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
  cases found : u.state.validators.data[i]? with
  | none => simp [StakeFall.capAt, found]
  | some v =>
    have bound := (history.shaped genesis caps fun _ => raised).storedBound izar v
      (Array.mem_of_getElem? found)
    simpa [StakeFall.capAt, found, maxEffectiveBalanceAtFork, izar] using
      UInt64.le_iff_toNat_le.mp bound

/-- **From Izar, a cap at Izar's maximum is no higher at the end of a run.** -/
theorem capAt_le_of_max {g x u : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (history : Run config checks g x) (tail : Run config checks x u) (caps : CapOrder preset)
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (izar : .izar ≤ x.fork) {i : Nat}
    (atMax : StakeFall.capAt x i = preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) :
    StakeFall.capAt u i ≤ StakeFall.capAt x i := by
  rw [atMax]
  exact capAt_le_izar genesis (history.append tail) caps raised
    (Nat.le_trans izar (fork_le_of_chainSteps tail.chainSteps)) i

/-! ## The rise charge by headroom at the cap at `x` -/

section RiseCapRise

open Cryptography.Bls

/-- The headroom form of position `i` read at its cap at `x`, for a tail from `x` to `u`.

A position present at `x` pays its headroom at `x` and its fall to its least price.

Only if its cap is higher at `u` does it also pay its credits, a window term and its surplus at `x`.

Only a position absent at `x` pays its effective balance at `u` in full. -/
noncomputable def headroomRiseAt (x u : ForkedBeaconState preset) (i : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  if i < x.state.validators.data.size then
    (StakeFall.capAt x i - effectiveAt x i) +
      (if StakeFall.capAt u i ≤ StakeFall.capAt x i then 0
        else StakeFall.credits i events + StakeFall.windowTerm preset + openingSurplusAt x i) +
      StakeFall.penalties i events + StakeFall.partials i events + StakeFall.windowTerm preset +
        openingDeficitAt x i + StakeFall.openingSweepExcessAt x i
  else effectiveAt u i

/-- The rise charge of position `i`: the smaller of `riseCapAt` and the headroom form at `x`. -/
noncomputable def riseCapRiseAt (x u : ForkedBeaconState preset) (i : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  min (riseCapAt x u i events) (headroomRiseAt x u i events)

/-- The rise charge by headroom at `x` is at most task 494's `riseCapAt`. -/
theorem riseCapRiseAt_le (x u : ForkedBeaconState preset)
    (i : Nat) (events : List (BalanceEvent preset)) :
    riseCapRiseAt x u i events ≤ riseCapAt x u i events :=
  Nat.min_le_left _ _

/-- **From PQ, a key held at `u` rises from its least held price by at most `riseCapRiseAt`.**

The `riseCapAt` part is `key_rise_cap`.

A key absent at `x` rises by at most its effective balance at `u`.

A key present at `x` whose cap is no higher at `u` is within the headroom part of `riseCapAt`.

One whose cap is higher is within `key_rise`: its credits, a window term and its surplus. -/
theorem key_rise_capRise {g x u : ForkedBeaconState preset}
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- A run goes from `g` to `x` and a tail from `x` to `u`, and `x` is at Izar or later.
    (history : Run config checks g x) (tail : Run config checks x u) (pq : .pq ≤ x.fork)
    -- The preset orders its caps, and the increment is positive and within the upward band.
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawal delays fit the upgrade.
    (fits : config.UpgradeDelayFits)
    -- The withdrawal delay is at least one epoch.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The longest seed lookahead exceeds the least one.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The keys of `x` and of its deposit queue are distinct.
    (unique : KeysDistinct pq x.state)
    -- The registrations of the run to `x` are held by the owners of their keys.
    (possessed : history.RegistrationsPossessed)
    {horizon : Epoch}
    -- The registry of `x` leaves room up to the horizon.
    (room : AnchorRegistryRoom preset x.state horizon)
    -- The tail ends by the horizon, and `k` is a key of a core held at `u`.
    (inHorizon : getCurrentEpoch u.state ≤ horizon) {k : BLSPubkey} (held : k ∈ heldRefKeys u.state)
    -- The current epoch of `u` is at most `high + 1`.
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    -- The tail replays to the balance events `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    -- The rise of `k` from its least held weight is at most its rise charge.
    effectiveWeight u.state k - (minWeight tail k).getD 0 ≤
      riseCapRiseAt x u (keyPosition u.state k) events := by
  have wide := key_rise_cap genesis history tail pq caps bands fits withdrawDelay twoSlots
    lookahead unique possessed room inHorizon held cover replayed
  unfold riseCapRiseAt
  refine le_min wide ?_
  have byCredits := key_rise genesis history tail pq caps bands unique held cover replayed
  unfold headroomRiseAt
  split
  · rename_i inside
    by_cases low : StakeFall.capAt u (keyPosition u.state k) ≤
        StakeFall.capAt x (keyPosition u.state k)
    · -- The headroom part of `riseCapAt` reads the cap at `u`, which is no higher.
      have byHeadroom := wide.trans (Nat.min_le_right _ _)
      simp only [inside, ↓reduceIte] at byHeadroom
      simp only [low, ↓reduceIte]
      omega
    · simp only [low, ↓reduceIte]
      omega
  · -- The rise is at most the effective balance at `u`, which the key's position holds.
    have uniqueU := unique.chainSteps tail.chainSteps
    obtain ⟨i', v', found', key'⟩ := present_of_held held
    obtain ⟨vk, readK, keyK⟩ := keyPosition_spec (s := u.state) (k := k)
      ⟨v', by simpa using Array.mem_of_getElem? found', key'⟩
    have atU := effectiveWeight_eq_effectiveAt_of_run
      (Nat.le_trans pq (fork_le_of_chainSteps tail.chainSteps)) (Run.nil : Run config checks u u)
      uniqueU readK
    rw [keyK] at atU
    have eta : effectiveAt (⟨u.fork, u.state⟩ : ForkedBeaconState preset)
        (keyPosition u.state k) = effectiveAt u (keyPosition u.state k) := rfl
    rw [eta] at atU
    omega

end RiseCapRise

/-! ## The cap-risers' charges over a set of keys -/

section ChargesCapRise

open Cryptography.Bls

/-- The headroom at `x` of the keys `K` held at `u`, each at its first position there.

A key present at `x` has its cap at `x` less its effective balance there.

A key absent at `x` has its effective balance at `u`. -/
noncomputable def headroomRiseOf (x u : ForkedBeaconState preset) (K : Finset BLSPubkey) : Nat :=
  ∑ k ∈ K, if keyPosition u.state k < x.state.validators.data.size then
    StakeFall.capAt x (keyPosition u.state k) - effectiveAt x (keyPosition u.state k)
  else effectiveAt u (keyPosition u.state k)

/-- Whether the key `k`, present at `x`, has a higher cap at `u` than at `x`. -/
def capRose (x u : ForkedBeaconState preset) (k : BLSPubkey) : Prop :=
  keyPosition u.state k < x.state.validators.data.size ∧
    StakeFall.capAt x (keyPosition u.state k) < StakeFall.capAt u (keyPosition u.state k)

instance (x u : ForkedBeaconState preset) (k : BLSPubkey) : Decidable (capRose x u k) := by
  unfold capRose
  infer_instance

/-- The charges of the keys `K` present at `x` whose cap is higher at `u`.

Each pays its credits, a window term and its surplus at `x`. -/
noncomputable def capRiseChargesOf (x u : ForkedBeaconState preset)
    (K : Finset BLSPubkey) (events : List (BalanceEvent preset)) : Nat :=
  ∑ k ∈ K, if capRose x u k then
    StakeFall.credits (keyPosition u.state k) events + StakeFall.windowTerm preset +
      openingSurplusAt x (keyPosition u.state k)
  else 0

/-- **The keys whose cap rises pay their credits, a window term each, and one opening surplus.**

Their surpluses together are within the opening surplus of `x`, whatever their number. -/
theorem capRiseChargesOf_le (x u : ForkedBeaconState preset)
    (K : Finset BLSPubkey) (present : ∀ k ∈ K, ∃ v ∈ u.state.validators.data.toList, v.pubkey = k)
    (events : List (BalanceEvent preset)) :
    capRiseChargesOf x u K events ≤
      ∑ k ∈ K, (if capRose x u k then
        StakeFall.credits (keyPosition u.state k) events + StakeFall.windowTerm preset else 0) +
        openingSurplus x := by
  classical
  -- The risers sit at distinct positions of `x`.
  set R := K.filter (capRose x u)
  have injective : Set.InjOn (keyPosition u.state) R := by
    intro k member k' member' same
    obtain ⟨v, read, key⟩ := keyPosition_spec (present k (Finset.mem_filter.mp member).1)
    obtain ⟨v', read', key'⟩ := keyPosition_spec (present k' (Finset.mem_filter.mp member').1)
    rw [same, read'] at read
    rw [← key, ← key', Option.some.inj read]
  have surplus : ∑ k ∈ R, openingSurplusAt x (keyPosition u.state k) ≤ openingSurplus x := by
    unfold openingSurplus StakeFall.registrySurplus
    rw [← Finset.sum_image (f := fun i => openingSurplusAt x i) injective]
    refine Finset.sum_le_sum_of_subset fun i member => ?_
    obtain ⟨k, inR, rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_range.mpr (Finset.mem_filter.mp inR).2.1
  unfold capRiseChargesOf
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_add_distrib]
  exact Nat.add_le_add_left surplus _

/-- **From Izar, no key at Izar's maximum at `x` has a cap that rises.**

So the cap-risers' charges vanish at a state whose keys present at `x` all sit at that maximum. -/
theorem capRiseChargesOf_eq_zero {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x u) (caps : CapOrder preset)
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (izar : .izar ≤ x.fork) (K : Finset BLSPubkey)
    (atMax : ∀ k ∈ K, keyPosition u.state k < x.state.validators.data.size →
      StakeFall.capAt x (keyPosition u.state k) = preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
    (events : List (BalanceEvent preset)) :
    capRiseChargesOf x u K events = 0 := by
  unfold capRiseChargesOf
  refine Finset.sum_eq_zero fun k member => ?_
  split
  · rename_i risen
    exact absurd (capAt_le_of_max genesis history tail caps raised izar
      (atMax k member risen.1)) (Nat.not_le_of_lt risen.2)
  · rfl

/-- The rise charges of the keys `S` held at `u`, by headroom at `x`. -/
noncomputable def riseChargesCapRise (x u : ForkedBeaconState preset)
    (S : Finset BLSPubkey) (events : List (BalanceEvent preset)) : Nat :=
  ∑ k ∈ S, riseCapRiseAt x u (keyPosition u.state k) events

/-- The balance charges a tail observes, by headroom at `x`.

It is `balanceChargesCap` with `riseChargesCapRise` for the rises. -/
noncomputable def balanceChargesCapRise {x u : ForkedBeaconState preset}
    (tail : Run config checks x u) (high : Nat) : Nat :=
  2 * fallChargesAt x (tailEvents tail high) +
    riseChargesCapRise x u (recentRefKeys u.state) (tailEvents tail high) +
    2 * riseChargesCapRise x u (recentRefKeys u.state \ refKeys u.state) (tailEvents tail high)

/-- The balance charges by headroom at `x` are at most task 494's `balanceChargesCap`. -/
theorem balanceChargesCapRise_le {x u : ForkedBeaconState preset} (tail : Run config checks x u)
    (high : Nat) : balanceChargesCapRise tail high ≤ balanceChargesCap tail high := by
  unfold balanceChargesCapRise balanceChargesCap riseChargesCapRise riseChargesCap
  have one := Finset.sum_le_sum fun k (_ : k ∈ recentRefKeys u.state) =>
    riseCapRiseAt_le x u (keyPosition u.state k) (tailEvents tail high)
  have two := Finset.sum_le_sum fun k (_ : k ∈ recentRefKeys u.state \ refKeys u.state) =>
    riseCapRiseAt_le x u (keyPosition u.state k) (tailEvents tail high)
  omega

open DirectSafety.Apriori.Internal in
/-- **The headline by headroom at `x`, from PQ: task 494's headline with `riseCapRiseAt`.**

It reads each key present at `x` at its cap there.

It charges the keys whose cap rises `capRiseChargesOf` (`capRiseChargesOf_le`).

That charge is zero at a state whose keys sit at Izar's maximum (`capRiseChargesOf_eq_zero`).

The rest is as in `Run.balanceChargesCap_le_priced`.

The tail runs from `x`, on a run from genesis, to `u` within the horizon `high + 1`.

It ends short of half a slashings vector after `x`, and the recovery rate is at least the bias.

At each state that splits it the base-reward total is at least `T`.

There a seat has at most `U` candidates.

The scores at `x` are at most `bound`.

Then twice the falls and three times the rises are at most:

- the penalties of `refKeys x` and of the recent keys at `u`, each at `Run.leakPenaltyPrice`;
- one slashing charge per newly slashed position, for each;
- the observed partials of those keys and their headroom at `x` (`headroomRiseOf`);
- the charges of those whose cap rises (`capRiseChargesOf`);
- the opening deficit and the sweep excess at `x` of the recent keys;
- the window term of each recent key.

The recent keys at `u` count once for the boundary keys too, which are among them. -/
theorem Run.balanceChargesCapRise_le_priced
    {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x u) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (short : (getCurrentEpoch u.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events)
    {bound : Nat} (scored : ScoresAtMost bound x) {T U : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    balanceChargesCapRise tail high ≤
      2 * (keysPenaltyPrice tail (refKeys x.state).card T U bound +
          (newlySlashed x u).card * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) +
          partialsOf x (refKeys x.state) events) +
        3 * (keysPenaltyPrice tail (recentRefKeys u.state).card T U bound +
          (newlySlashed x u).card * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) +
          partialsOf u (recentRefKeys u.state) events +
          (recentRefKeys u.state).card * StakeFall.windowTerm preset +
          headroomRiseOf x u (recentRefKeys u.state) +
          capRiseChargesOf x u (recentRefKeys u.state) events +
          deficitOf x u (recentRefKeys u.state)) := by
  classical
  have tailEv : tailEvents tail high = events := by
    simp [tailEvents, replayed, Except.toOption]
  -- The falls: the penalties of `refKeys x` at their positions there, and their partials.
  have presentX : ∀ k ∈ refKeys x.state, ∃ v ∈ x.state.validators.data.toList, v.pubkey = k :=
    fun k member => present_of_recentRefKeys (refKeys_subset_recentRefKeys _ member)
  have fallPen := Run.penalties_keys_le genesis history tail pq caps raised lookahead delay recovers
    short replayed (refKeys x.state) (Nat.le_refl _) presentX
    (fun k member => keyPosition_lt (presentX k member))
    (fun k member flagged => by
      obtain ⟨v, read, key⟩ := keyPosition_spec (presentX k member)
      simp only [slashedFlagAt, read, Option.map_some, Option.some.injEq] at flagged
      simp only [refKeys, Finset.mem_filter] at member
      exact member.2 ⟨v, Array.mem_toList_iff.mpr (Array.mem_of_getElem? read), key, flagged⟩)
    scored positive floor uplift
  have fallEq : fallChargesAt x events =
      ∑ k ∈ refKeys x.state, StakeFall.penalties (keyPosition x.state k) events +
        partialsOf x (refKeys x.state) events := by
    simp only [fallChargesAt, partialsOf, Finset.sum_add_distrib]
  -- The rises: the boundary keys are among the recent keys.
  have boundary : riseChargesCapRise x u ((recentRefKeys u.state) \ refKeys u.state) events ≤
      riseChargesCapRise x u (recentRefKeys u.state) events :=
    Finset.sum_le_sum_of_subset Finset.sdiff_subset
  -- Each recent key pays at most its headroom form at `x`.
  have each : ∀ k ∈ (recentRefKeys u.state), riseCapRiseAt x u (keyPosition u.state k) events ≤
      (if keyPosition u.state k < x.state.validators.data.size then
          StakeFall.penalties (keyPosition u.state k) events else 0) +
        StakeFall.partials (keyPosition u.state k) events + StakeFall.windowTerm preset +
        (if keyPosition u.state k < x.state.validators.data.size then
            StakeFall.capAt x (keyPosition u.state k) - effectiveAt x (keyPosition u.state k)
          else effectiveAt u (keyPosition u.state k)) +
        (openingDeficitAt x (keyPosition u.state k) +
          StakeFall.openingSweepExcessAt x (keyPosition u.state k)) +
        (if capRose x u k then
          StakeFall.credits (keyPosition u.state k) events + StakeFall.windowTerm preset +
            openingSurplusAt x (keyPosition u.state k)
        else 0) := by
    intro k _
    refine (Nat.min_le_right _ _).trans ?_
    unfold headroomRiseAt capRose
    by_cases here : keyPosition u.state k < x.state.validators.data.size
    · by_cases low : StakeFall.capAt u (keyPosition u.state k) ≤
          StakeFall.capAt x (keyPosition u.state k)
      · simp only [here, low, ↓reduceIte, Nat.not_lt.mpr low, and_false]
        omega
      · simp only [here, low, ↓reduceIte, Nat.lt_of_not_le low, and_self]
        omega
    · simp only [here, ↓reduceIte, false_and]
      omega
  have riseSum := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib] at riseSum
  rw [← Finset.sum_filter] at riseSum
  have presentU : ∀ k ∈ (recentRefKeys u.state),
      ∃ v ∈ u.state.validators.data.toList, v.pubkey = k :=
    fun k member => present_of_recentRefKeys member
  have risePen := Run.penalties_keys_le genesis history tail pq caps raised lookahead delay recovers
    short replayed ((recentRefKeys u.state).filter
      (fun k => keyPosition u.state k < x.state.validators.data.size))
    ((Finset.card_filter_le _ _).trans (Nat.le_refl (recentRefKeys u.state).card))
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
        simp only [recentRefKeys, Finset.mem_filter] at inR
        exact inR.2 ⟨v, Array.mem_toList_iff.mpr (Array.mem_of_getElem? read), key, marked⟩)
    scored positive floor uplift
  have windowSum : ∑ k ∈ (recentRefKeys u.state), StakeFall.windowTerm preset =
      (recentRefKeys u.state).card * StakeFall.windowTerm preset := by
    rw [Finset.sum_const, smul_eq_mul]
  unfold balanceChargesCapRise
  rw [tailEv]
  unfold riseChargesCapRise at boundary ⊢
  simp only [partialsOf, headroomRiseOf, capRiseChargesOf, deficitOf, Finset.sum_add_distrib]
    at fallEq riseSum ⊢
  omega

end ChargesCapRise

end EthLib.Consensus
