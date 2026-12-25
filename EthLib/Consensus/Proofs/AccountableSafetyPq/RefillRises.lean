module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.BoundaryPricing
public import EthLib.Consensus.Proofs.AccountableSafetyPq.DirectShareJoint
import EthLib.Consensus.Proofs.Transition.FinalizedEpoch

/-!
# Proofs: refill rises once, on task 512's exact split

A recent key's partial is real stake only when a later credit refills it.

So every recent key takes its credit form at weight 1; the boundary's extra copies keep the minimum.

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
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    {high : Nat}
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (noSlashing : (newlySlashed x y).card = 0) :
    sourceCredits .slashings events = 0 := by
  obtain ⟨support, once⟩ := history.whistleblower_sites genesis tail pq caps raised replayed
  obtain ⟨found, foundOk, bounded⟩ := history.balanceEvents_bounded tail genesis high
  rw [replayed, Except.ok.injEq] at foundOk
  subst foundOk
  have empty : newlySlashed x y = ∅ := Finset.card_eq_zero.mp noSlashing
  -- No event newly slashes a position, since none is newly slashed from `x` to `y`.
  have none : ∀ e ∈ events, ∀ i : Nat,
      (!(e.before.state.validators.data[i]?.map (·.slashed)).getD true &&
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
    riseChargesMin x u (recentRefKeys u.state) (tailEvents tail high) +
    2 * riseChargesMin x u (recentRefKeys u.state \ refKeys u.state) (tailEvents tail high)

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

The tail's consolidation credit pool and block rewards stay observed.

So do the deposits of the recent keys that joined after `x`; the others have none. -/
theorem Run.balanceChargesMinNoPartials_le_refill {g x u : ForkedBeaconState preset}
    -- The state `g` is a genesis state, and a run goes from `g` to `x`.
    (genesis : Genesis config checks g) (history : Run config checks g x)
    -- A tail goes from `x` to `u`, `x` is at Izar or later, and the preset orders its caps.
    (tail : Run config checks x u) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- From Izar, the largest effective balance of Electra is at most that of Izar.
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The longest seed lookahead exceeds the least one.
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The withdrawal delay is at least one epoch.
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The tail spans fewer epochs than half the slashings vector, rounded up.
    (short : (getCurrentEpoch u.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    -- The tail replays to the balance events `events`.
    (replayed : tail.balanceEvents high = .ok events)
    -- The floor `T` is positive.
    {T U : Nat} (positive : 0 < T)
    -- Each state of the tail has a base reward total of at least `T`.
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    -- From Izar, each orbit of the tail was drawn from at most `U` candidates per member.
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    -- No position unslashed at `x` is slashed at `u`.
    (noSlashing : (newlySlashed x u).card = 0) :
    -- The charges per key without the fall partials are at most the following sum.
    balanceChargesMinNoPartials tail high ≤
      -- Twice the flag price and the inactivity penalties of the reference keys of `x`.
      2 * (tail.flagsPrice (refKeys x.state).card T U +
          tail.inactivityPenalties ((refKeys x.state).image (keyPosition x.state))) +
        -- The rewards of the recent keys of `u`.
        ∑ j ∈ (recentRefKeys u.state).image (keyPosition u.state),
          (events.map (rewardCredit j)).sum +
        -- The credits of the deposits that created recent keys after `x`.
        newDepositCredits x ((recentRefKeys u.state).image (keyPosition u.state)) events +
        -- What the consolidation events credit.
        sourceCredits .consolidations events +
        -- A window term for each recent key.
        (recentRefKeys u.state).card * StakeFall.windowTerm preset +
        -- The opening surplus at `x` of each recent key.
        ∑ k ∈ recentRefKeys u.state, openingSurplusAt x (keyPosition u.state k) +
        -- Twice the rise charges per key of the recent keys of `u` outside its reference keys.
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
  rw [noSlashing, Nat.zero_mul, Nat.add_zero] at fallPen
  -- Every recent key takes its credit form, which bounds its per-key minimum.
  have credited : riseChargesMin x u (recentRefKeys u.state) events ≤
      ∑ k ∈ recentRefKeys u.state, creditRiseAt x (keyPosition u.state k) events :=
    Finset.sum_le_sum fun _ _ => Nat.min_le_right _ _
  have credits := Run.recentCreditRises_le_newDeposits genesis history tail pq replayed
    (recentRefKeys u.state) (Finset.Subset.refl _)
  have slashings := Run.slashingCredits_eq_zero genesis history tail pq caps raised replayed
    noSlashing
  unfold balanceChargesMinNoPartials fallPenaltiesAt
  rw [tailEv]
  omega

/-! ## The capped mainnet row with each recent key by credits

The floor is 34,000,000 ETH and the uplift is 10 at every split state.

The starting scores and newly slashed count are zero, with at most 7,168 / 14,336 keys.

`B` is the observed boundary minimum before its two extra copies, as in task 512.

`D` is the remaining observed price at its headline weights, listed in PQ-FORK. -/

/-- The capped row: the falls' penalties and one reward price for the recent keys.

`D` holds the deposits of recent keys that joined after the start. -/
def refillRowMainnet (n L B D : Nat) : Nat :=
  2 * leakPenaltySum Preset.mainnet Config.mainnet (flagRowMainnet 10 7168)
      (7168 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat) 0 n L +
    14336 * StakeFall.windowTerm Preset.mainnet + n * rewardRowMainnet 10 14336 +
    2 * B + D

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

At W = 860 without leaks, twice the row is 246,455.443491880 ETH plus `4 · B + 2 · D`. -/
theorem refillRowMainnet_noLeak (B D : Nat) :
    2 * refillRowMainnet 860 0 B D = 246455443491880 + 4 * B + 2 * D := by
  obtain ⟨one, -, -, -⟩ := flagRowMainnet_values
  have reward := rewardRowMainnet_values.1
  have fixed : 2 * refillRowMainnet 860 0 0 0 = 246455443491880 := by
    simp only [refillRowMainnet, one, reward, leakPenaltySum_eq_rec]
    decide +kernel
  simp only [refillRowMainnet] at fixed ⊢
  omega

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**The W = 860 row fits the room exactly when `4 · B + 2 · D` fits 3,121,683.556508120 ETH.** -/
theorem refillRowMainnet_fits_iff (B D : Nat) :
    2 * refillRowMainnet 860 0 B D ≤ 3368139 * 10 ^ 9 ↔ 4 * B + 2 * D ≤ 3121683556508120 := by
  rw [refillRowMainnet_noLeak]
  omega

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**With `D = 0`, the boundary allowance is 780,420.889127030 ETH, sharp to one Gwei.**

This is a sensitivity in observed charges, not a protocol bound on the boundary. -/
theorem refillRowMainnet_boundary_limit :
    2 * refillRowMainnet 860 0 780420889127030 0 ≤ 3368139 * 10 ^ 9 ∧
      3368139 * 10 ^ 9 < 2 * refillRowMainnet 860 0 780420889127031 0 ∧
      ∀ B, 2 * refillRowMainnet 860 0 B 0 ≤ 3368139 * 10 ^ 9 ↔ B ≤ 780420889127030 := by
  simp only [refillRowMainnet_noLeak]
  refine ⟨by omega, by omega, ?_⟩
  intro B
  omega

/-! ## The core balance law per key -/

section LawMin

open DirectSafety Cryptography.Bls

/-- The law of `CoreBalanceLaw`, with the balance charges per key. -/
def CoreBalanceLawMin (checks : SignatureChecks) (balance : ForkedBeaconState preset → Nat → Nat) :
    Prop :=
  ∀ {g x u : ForkedBeaconState preset}
  (shared : Run config checks g x) (tail : Run config checks x u) (high : Nat),
  Genesis (config := config) (checks := checks) g → CapOrder preset → RingWindow preset →
  preset.IncrementWithinUpwardBand → config.UpgradeDelayFits →
  1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
  ∀ horizon : Epoch, AnchorRegistryRoom preset x.state horizon → high + 1 ≤ horizon.toNat →
  shared.RegistrationsPossessed → ¬ LegacyKeyCollision shared.legacyKeys →
  PqInSharedPrefix x →
  (getCurrentEpoch u.state).toNat ≤ high + 1 →
    coreBalanceDrift tail ≤ balance x high + balanceChargesMin tail high

/-- **The core balance law per key.**

It is the law by headroom with each rise charged by `riseMinAt`, through `heldKeys_rise_le_min`. -/
theorem coreBalanceLawMin {checks : SignatureChecks} :
    CoreBalanceLawMin (preset := preset) (config := config) checks coreBalanceBudget := by
  intro g x u shared tail high genesis caps ring bands delays withdrawDelay twoSlots horizon room
    inHorizon possessed keys upgraded within
  classical
  have pq : .pq ≤ x.fork := upgraded
  have unique := shared.keysDistinct_of_noLegacyKeyCollision genesis possessed.applied keys pq
  obtain ⟨events, replayed, -⟩ := shared.balanceEvents_bounded tail genesis high
  have tailEv : tailEvents tail high = events := by
    simp [tailEvents, replayed, Except.toOption]
  have inH : getCurrentEpoch u.state ≤ horizon := UInt64.le_iff_toNat_le.mpr (by omega)
  have falls := refKeys_fall_le genesis shared tail pq caps bands delays withdrawDelay twoSlots
    ring.seedRoom unique possessed room inH within replayed
  have recent := heldKeys_rise_le_min genesis shared tail pq caps bands delays withdrawDelay
    twoSlots ring.seedRoom unique possessed room inH (recentRefKeys u.state)
    (recentRefKeys_subset_heldRefKeys _) within replayed
  have boundary := heldKeys_rise_le_min genesis shared tail pq caps bands delays withdrawDelay
    twoSlots ring.seedRoom unique possessed room inH (recentRefKeys u.state \ refKeys u.state)
    (Finset.sdiff_subset.trans (recentRefKeys_subset_heldRefKeys _)) within replayed
  have filtered : ∑ k ∈ (refKeys x.state).filter (¬ SlashedAt u.state ·),
      (effectiveWeight x.state k - (minWeight tail k).getD 0) ≤
      ∑ k ∈ refKeys x.state, (effectiveWeight x.state k - (minWeight tail k).getD 0) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have fallSplit : ∑ k ∈ refKeys x.state, (StakeFall.penalties (keyPosition x.state k) events +
        StakeFall.partials (keyPosition x.state k) events + StakeFall.windowTerm preset +
          openingDeficitAt x (keyPosition x.state k) +
          StakeFall.openingSweepExcessAt x (keyPosition x.state k)) =
      fallChargesAt x events + StakeFall.windowTerm preset * (refKeys x.state).card +
        openingDeficit x + openingSweepExcess x := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, fallChargesAt,
      openingDeficit, openingSweepExcess]
    ring
  unfold coreBalanceDrift coreBalanceBudget balanceChargesMin riseChargesMin
  rw [tailEv]
  omega

end LawMin

namespace DirectSafety

open Uint64 Models.Network

/-! ## The observed charges per key without the fall partials -/

/-- The largest charges per key without the fall partials that a tail observes. -/
noncomputable def derivedBalanceChargesMinNoPartials {x : ForkedBeaconState preset}
    (high : Nat) : {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => balanceChargesMinNoPartials (Run.nil : Run config checks x x) high
  | y, .snoc pre step =>
    if (getCurrentEpoch y.state).toNat ≤ high + 1 then
      max (derivedBalanceChargesMinNoPartials high pre)
        (balanceChargesMinNoPartials (pre.snoc step) high)
    else derivedBalanceChargesMinNoPartials high pre

/-- The charges at an in-horizon end of a tail are at most the tail's observed charges. -/
theorem balanceChargesMinNoPartials_le_derived {x y : ForkedBeaconState preset} (high : Nat)
    (tail : Run config checks x y) (within : (getCurrentEpoch y.state).toNat ≤ high + 1) :
    balanceChargesMinNoPartials tail high ≤ derivedBalanceChargesMinNoPartials high tail := by
  cases tail with
  | nil => exact le_rfl
  | snoc pre step =>
    simp only [derivedBalanceChargesMinNoPartials, within, ite_true]
    exact le_max_right _ _

/-- A step keeps or raises the observed charges per key without the fall partials. -/
theorem derivedBalanceChargesMinNoPartials_le_snoc {x m n : ForkedBeaconState preset}
    (high : Nat) (pre : Run config checks x m) (step : Step config checks m n) :
    derivedBalanceChargesMinNoPartials high pre ≤
      derivedBalanceChargesMinNoPartials high (pre.snoc step) := by
  simp only [derivedBalanceChargesMinNoPartials]
  split
  · exact le_max_left _ _
  · exact le_rfl

/-- **The observed charges are at most any bound on every in-horizon prefix.** -/
theorem derivedBalanceChargesMinNoPartials_le_of_prefixes {x : ForkedBeaconState preset}
    (high B : Nat) :
    ∀ {y : ForkedBeaconState preset} (tail : Run config checks x y),
      (getCurrentEpoch x.state).toNat ≤ high + 1 →
      (∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
        (rest : Run config checks u y), tail = pre.append rest →
          (getCurrentEpoch u.state).toNat ≤ high + 1 → balanceChargesMinNoPartials pre high ≤ B) →
      derivedBalanceChargesMinNoPartials high tail ≤ B
  | _, .nil, start, each => each .nil .nil rfl start
  | _, .snoc pre step, start, each => by
    have prior := derivedBalanceChargesMinNoPartials_le_of_prefixes high B pre start
      fun p r same within => each p (r.snoc step) (by rw [same]; rfl) within
    simp only [derivedBalanceChargesMinNoPartials]
    split
    · exact max_le prior (each (pre.snoc step) .nil rfl ‹_›)
    · exact prior

/-! ## The direct share with the fall partials inside the departure term, per key -/

/-- A tail's observed drift fits the budgets, the opening, the carry and its partial-free charges.

The balance charges are read per key, through `coreBalanceLawMin`.

Twice the queue entries at `x` due in the window pay the partials that `x` queued. -/
theorem derivedDrift_le_coreDriftJointMin {balance : ForkedBeaconState preset → Nat → Nat}
    -- The core balance law per key holds for the balance budget `balance`.
    (balances : CoreBalanceLawMin (config := config) checks balance)
    -- A shared run goes from `g` to `x`.
    {g x y : ForkedBeaconState preset} (shared : Run config checks g x)
    -- A tail goes from `x` to `y`, and the window ends at epoch `high + 1`.
    (tail : Run config checks x y) (high : Nat)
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
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {horizon : Epoch}
    -- The registry of `x` leaves room up to the horizon, and the window ends by the horizon.
    (room : AnchorRegistryRoom preset x.state horizon) (inHorizon : high + 1 ≤ horizon.toNat)
    -- The registrations of the shared run are held by the owners of their keys.
    (possessed : shared.RegistrationsPossessed)
    -- No two keys of the shared run derive one legacy key at the upgrade to Izar.
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    -- The state `x` is at Izar or later.
    (upgraded : PqInSharedPrefix x)
    -- The current epoch of `x` is at most `high + 1`.
    (start : (getCurrentEpoch x.state).toNat ≤ high + 1) :
    -- The tail's drift is at most the membership budget and twice the due partials that `x` queued.
    derivedDrift high tail ≤
      coreMembershipBudgetPq (config := config) x high + 2 * dueQueuedPartials x high +
        -- Then the balance budget, the opening, twice the carry and the charges without partials.
        balance x high + openingRotation x + 2 * pinCarryExcess (config := config) x.state +
        derivedBalanceChargesMinNoPartials high tail := by
  refine derivedDrift_le_of_prefixes high start
    (fun pre => coreMembershipBudgetPq (config := config) x high + 2 * dueQueuedPartials x high +
      balance x high + openingRotation x + 2 * pinCarryExcess (config := config) x.state +
      derivedBalanceChargesMinNoPartials high pre)
    (fun pre step _ =>
      Nat.add_le_add_left (derivedBalanceChargesMinNoPartials_le_snoc high pre step) _)
    (fun pre _ within => ?_) tail
  -- The fall partials leave the balance charges and ride in the membership law's departure term.
  have split := stateDrift_le_coreMembershipDrift_add pre
  have member := coreMembershipLawPqJoint (config := config) shared pre high genesis caps raised
    ring order fits twoSlots possessed keys upgraded within
  have balanced := balances shared pre high genesis caps ring bands delays withdrawDelay twoSlots
    horizon room inHorizon possessed keys upgraded within
  have weights := balanceChargesMin_eq_noPartials pre high
  have charged := balanceChargesMinNoPartials_le_derived high pre within
  omega

/-- **Direct accountable safety with the fall partials inside the departure term, per key.**

It is `accountableDriftBoundPqJoint` with the charges read per key (`coreBalanceLawMin`).

Those partials ride in the departure term, with twice the entries at `x` due by `fin(b) + 1`. -/
theorem accountableDriftBoundPqJointMin {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis (config := config) (checks := checks) g)
    (possessed : shared.RegistrationsPossessed)
    (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (order : ExitChurnOrder config)
    (fits : RingStakeFits config preset) (bands : preset.IncrementWithinUpwardBand)
    (delays : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (room : AnchorRegistryRoom preset x.state (b.state.finalizedCheckpoint.epoch + 1))
    (upgraded : PqInSharedPrefix x)
    (start : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint) :
    (Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          2 * (coreMembershipBudgetPq (config := config) x
              b.state.finalizedCheckpoint.epoch.toNat +
            2 * dueQueuedPartials x b.state.finalizedCheckpoint.epoch.toNat +
            coreBalanceBudget x b.state.finalizedCheckpoint.epoch.toNat) +
          2 * openingRotation x + 4 * pinCarryExcess (config := config) x.state +
          2 * max (derivedBalanceChargesMinNoPartials b.state.finalizedCheckpoint.epoch.toNat left)
            (derivedBalanceChargesMinNoPartials b.state.finalizedCheckpoint.epoch.toNat right) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys := by
  -- A collision of the prefix's legacy keys is the bound's last alternative.
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr keys
  rcases accountable_safety shared left right parameters genesis (fun _ => upgraded) possessed
    enoughA enoughB ordered conflict with evidence | collision
  · rcases evidence with bound | hashes
    · -- The horizon `fin(b) + 1` does not overflow: `fin(b)` is at most `b`'s current epoch.
      have finLe := UInt64.le_iff_toNat_le.mp
        ((shared.append right).finalized_le_currentEpoch genesis.invariant)
      have notFar := getCurrentEpoch_succ_lt_farFuture twoSlots b.state
      have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      have inHorizon : b.state.finalizedCheckpoint.epoch.toNat + 1 ≤
          (b.state.finalizedCheckpoint.epoch + 1).toNat := by
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      have onLeft := derivedDrift_le_coreDriftJointMin coreBalanceLawMin shared left _ genesis
        caps raised window order fits bands delays withdrawDelay twoSlots room inHorizon
          possessed keys upgraded
        start
      have onRight := derivedDrift_le_coreDriftJointMin coreBalanceLawMin shared right _ genesis
        caps raised window order fits bands delays withdrawDelay twoSlots room inHorizon
          possessed keys upgraded
        start
      have chargesLe := le_max_left
        (derivedBalanceChargesMinNoPartials b.state.finalizedCheckpoint.epoch.toNat left)
        (derivedBalanceChargesMinNoPartials b.state.finalizedCheckpoint.epoch.toNat right)
      have chargesRe := le_max_right
        (derivedBalanceChargesMinNoPartials b.state.finalizedCheckpoint.epoch.toNat left)
        (derivedBalanceChargesMinNoPartials b.state.finalizedCheckpoint.epoch.toNat right)
      exact .inl (.inl (by omega))
    · exact .inl (.inr hashes)
  · exact .inr collision

/-- The observed terms of the direct reading with the fall partials inside the departure term.

They are `directObservedPqJoint`'s, with the charges read per key.

They add four times the queue entries at `x` due by `high + 1`, an observed term at `x`. -/
noncomputable def directObservedPqJointMin (x : ForkedBeaconState preset) (high : Nat)
    {a b : ForkedBeaconState preset} (left : Run config checks x a)
    (right : Run config checks x b) : Nat :=
  4 * windowQueuedCoreExitStake x high + 2 * openingRotation x +
    4 * pinCarryExcess (config := config) x.state + 4 * openingDeficit x +
    4 * openingSweepExcess x +
    4 * dueQueuedPartials x high +
    2 * max (derivedBalanceChargesMinNoPartials high left)
      (derivedBalanceChargesMinNoPartials high right) +
    slashedRefStake x.state

/-- **The core total is at most three times the accountable stake and the direct charges.**

It is `accountable_share_direct_joint` with the charges read per key.

Its tail charge meets the W = 860 row only as arithmetic; its six observations at `x` stay. -/
theorem accountable_share_direct_jointMin {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis (config := config) (checks := checks) g)
    (possessed : shared.RegistrationsPossessed)
    (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (order : ExitChurnOrder config)
    (fits : RingStakeFits config preset) (bands : preset.IncrementWithinUpwardBand)
    (delays : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (room : AnchorRegistryRoom preset x.state (b.state.finalizedCheckpoint.epoch + 1))
    (upgraded : PqInSharedPrefix x)
    (start : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    {total : UInt64} (core : getTotalCoreBalance x.state upgraded = .ok total) :
    (total.toNat ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          directChargesPq config preset (windowEpochs x b.state.finalizedCheckpoint.epoch.toNat) +
          directObservedPqJointMin (config := config) x b.state.finalizedCheckpoint.epoch.toNat left
            right ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys := by
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr keys
  rcases accountableDriftBoundPqJointMin (config := config) (checks := checks) shared left right
    parameters genesis possessed
      caps raised window order fits bands delays withdrawDelay twoSlots room upgraded
    start enoughA enoughB ordered conflict with bound | collision
  · rcases bound with drift | hashes
    · refine .inl (.inl ?_)
      have unique := Run.pubkeysDistinct_of_noLegacyKeyCollision shared genesis possessed.applied
        keys
      have totalLe := totalCore_le_refKeys upgraded unique core
      have early : g.fork < .pq := by rw [genesis.phase0]; decide
      -- The shared run is past Izar, so Electra's maximum is at most Izar's.
      have maxima := UInt64.le_iff_toNat_le.mp (raised (Nat.le_trans (by decide) upgraded))
      -- The entry bank is at most three maximal balances from genesis.
      have bank : coreEntryBankAt x ≤ 3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
        have pq : .pq ≤ x.fork := upgraded
        unfold coreEntryBankAt
        simp only [pq, ↓reduceDIte]
        exact (shared.coreEntryWithin caps genesis raised).le upgraded
      -- The core holds at most `CORE_SIZE` reference keys.
      have card := card_refKeys_le (config := config) upgraded
        (shared.attestingSetsSized_of_lt early)
      have cards := Nat.mul_le_mul_left (StakeFall.windowTerm preset) card
      unfold coreMembershipBudgetPq coreBalanceBudget at drift
      unfold directChargesPq directObservedPqJointMin
      set W := windowEpochs x b.state.finalizedCheckpoint.epoch.toNat
      have rates : W * (6 * pinExitChurn config preset + 4 * pinConsolidationChurn config preset) =
          6 * (W * pinExitChurn config preset) + 4 * (W * pinConsolidationChurn config preset) := by
        ring
      have pair : W * (pinExitChurn config preset + pinConsolidationChurn config preset) =
          W * pinExitChurn config preset + W * pinConsolidationChurn config preset := by ring
      omega
    · exact .inl (.inr hashes)
  · exact .inr collision

end DirectSafety

end EthLib.Consensus
