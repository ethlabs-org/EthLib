module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.AccountableBound
import EthLib.Consensus.Proofs.Transition.FinalizedEpoch

/-!
# The balance drift at PQ, credited by a quorum's own voters (pq-orbit-swarm task 479)

A quorum at a tail's end credits its voters' falls against the drift (`voterCredit`).

This module bounds what is left of the balance part by charges the tail observes.

Only the falls of the quorum's non-voters and accountable voters are charged.

The voters' rises count twice more, since their falls are credited.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The full fall charges of the keys `S` of `x`, each at its first position at `x`.

Each key pays its penalties and partials in the tail's replay, the window term and its deficit. -/
noncomputable def fallChargesOn (x : ForkedBeaconState preset) (S : Finset BLSPubkey)
    (events : List (BalanceEvent preset)) : Nat :=
  ∑ k ∈ S, (StakeFall.penalties (keyPosition x.state k) events +
    StakeFall.partials (keyPosition x.state k) events + StakeFall.windowTerm preset +
      openingDeficitAt x (keyPosition x.state k) +
      StakeFall.openingSweepExcessAt x (keyPosition x.state k))

/-- The balance charges of a tail that remain after the credit of a quorum `Q` at its end.

The falls of `x`'s keys outside `Q` count twice, and those of `Q`'s voters in `excluded` once.

The rises of the recent voters at the end count once, of its boundary keys twice more.

The rises of `x`'s keys in `Q` count twice more. -/
noncomputable def creditedChargesAt (excluded Q : Finset BLSPubkey)
    {x u : ForkedBeaconState preset} (tail : Run config checks x u) (high : Nat) : Nat := by
  classical
  exact 2 * fallChargesOn x (refKeys x.state \ Q) (tailEvents tail high) +
    fallChargesOn x ((refKeys x.state ∩ Q).filter (· ∈ excluded)) (tailEvents tail high) +
    riseChargesAt x u (recentRefKeys u.state) (tailEvents tail high) +
    2 * riseChargesAt x u (recentRefKeys u.state \ refKeys u.state) (tailEvents tail high) +
    2 * riseChargesAt x u (refKeys x.state ∩ Q) (tailEvents tail high)

/-- **The balance drift of a tail from PQ, credited by a quorum `Q` at its end.**

`Q` is any set of recent voters at the end, and `excluded` any set of keys.

What the credit leaves is at most the charges `creditedChargesAt` that the tail observes.

The premises are those of `CoreBalanceLaw`. -/
theorem coreBalance_credited {g x u : ForkedBeaconState preset}
    (shared : Run config checks g x) (tail : Run config checks x u) (high : Nat)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (ring : RingWindow preset) (bands : preset.IncrementWithinUpwardBand)
    (delays : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {horizon : Epoch}
    (room : AnchorRegistryRoom preset x.state horizon) (inHorizon : high + 1 ≤ horizon.toNat)
    (possessed : shared.RegistrationsPossessed)
    (keys : ¬ LegacyKeyCollision shared.legacyKeys) (upgraded : PqInSharedPrefix x)
    (within : (getCurrentEpoch u.state).toNat ≤ high + 1)
    (excluded Q : Finset BLSPubkey) (recentQ : Q ⊆ recentRefKeys u.state) :
    coreBalanceDrift tail ≤
      voterCredit excluded Q x u + creditedChargesAt excluded Q tail high := by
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
  have recent := heldKeys_rise_le genesis shared tail pq caps bands unique (recentRefKeys u.state)
    (recentRefKeys_subset_heldRefKeys _) within replayed
  have boundary := heldKeys_rise_le genesis shared tail pq caps bands unique
    (recentRefKeys u.state \ refKeys u.state)
    (Finset.sdiff_subset.trans (recentRefKeys_subset_heldRefKeys _)) within replayed
  have voters := heldKeys_rise_le genesis shared tail pq caps bands unique V heldV within replayed
  have fallSplit := splitRef fun k => effectiveWeight x.state k - (minWeight tail k).getD 0
  have voterFalls := splitV fun k => effectiveWeight x.state k - (minWeight tail k).getD 0
  have voterRises := splitV fun k => effectiveWeight u.state k - (minWeight tail k).getD 0
  unfold coreBalanceDrift voterCredit creditedChargesAt riseChargesAt
  rw [tailEv]
  -- From Izar the opening surplus covers a rise of the cap, so no term counts it.
  simp only [show .izar ≤ x.fork from Nat.le_trans (by decide) pq, ↓reduceIte, Nat.add_zero]
  dsimp only [V, Vn, Ve] at *
  omega

/-- The largest observed charge over eligible quorums at a tail's end. -/
noncomputable def creditedCharges (excluded : Finset BLSPubkey) {x u : ForkedBeaconState preset}
    (tail : Run config checks x u) (high : Nat) : Nat :=
  (quorumsAt u).sup fun Q => creditedChargesAt excluded Q tail high

/-- The largest credited charges that a tail observes, up to epoch `high + 1`. -/
noncomputable def derivedCreditedCharges (excluded : Finset BLSPubkey)
    {x : ForkedBeaconState preset} (high : Nat) :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => creditedCharges excluded (Run.nil : Run config checks x x) high
  | y, .snoc pre step =>
    if (getCurrentEpoch y.state).toNat ≤ high + 1 then
      max (derivedCreditedCharges excluded high pre) (creditedCharges excluded (pre.snoc step) high)
    else derivedCreditedCharges excluded high pre

/-- A step keeps or raises the observed credited charges. -/
theorem derivedCreditedCharges_le_snoc (excluded : Finset BLSPubkey)
    {x m n : ForkedBeaconState preset} (high : Nat)
    (pre : Run config checks x m) (step : Step config checks m n) :
    derivedCreditedCharges excluded high pre ≤
      derivedCreditedCharges excluded high (pre.snoc step) := by
  simp only [derivedCreditedCharges]
  split
  · exact le_max_left _ _
  · exact le_rfl

/-- The credited charges at an in-horizon end of a tail are at most the tail's observed ones. -/
theorem creditedCharges_le_derived (excluded : Finset BLSPubkey)
    {x y : ForkedBeaconState preset} (high : Nat)
    (tail : Run config checks x y) (within : (getCurrentEpoch y.state).toNat ≤ high + 1) :
    creditedCharges excluded tail high ≤ derivedCreditedCharges excluded high tail := by
  cases tail with
  | nil => exact le_rfl
  | snoc pre step =>
    simp only [derivedCreditedCharges, within, ite_true]
    exact le_max_right _ _

/-- The observed credited drift is at most a bound that grows along the run.

The bound covers every in-horizon prefix. -/
theorem derivedCreditedDrift_le_of_prefixes (excluded : Finset BLSPubkey)
    {x y : ForkedBeaconState preset} (high : Nat)
    (startEpoch : (getCurrentEpoch x.state).toNat ≤ high + 1)
    (bound : {u : ForkedBeaconState preset} → Run config checks x u → Nat)
    (grows : ∀ {m n : ForkedBeaconState preset} (pre : Run config checks x m)
      (step : Step config checks m n), bound pre ≤ bound (pre.snoc step))
    (covers : ∀ {u : ForkedBeaconState preset} (pre : Run config checks x u),
      (getCurrentEpoch u.state).toNat ≤ high + 1 → creditedStateDrift excluded x u ≤ bound pre)
    (tail : Run config checks x y) :
    derivedCreditedDrift excluded high tail ≤ bound tail := by
  induction tail with
  | nil => exact covers .nil startEpoch
  | snoc pre step ih =>
    have past := ih.trans (grows pre step)
    simp only [derivedCreditedDrift]
    split
    · rename_i within
      exact max_le past (covers (pre.snoc step) within)
    · exact past

/-- A tail's credited drift is at most the membership budget, the opening, the carry and charges.

The charges are the credited charges that the tail observes. -/
theorem derivedCreditedDrift_le_budget {g x y : ForkedBeaconState preset}
    -- A quorum credits the fall of a key of `excluded` once, and not three times.
    (excluded : Finset BLSPubkey)
    -- A shared run goes to `x` and a tail to `y`, and the window ends at epoch `high + 1`.
    (shared : Run config checks g x) (tail : Run config checks x y) (high : Nat)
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
    -- The tail's credited drift is at most the membership budget, the opening and twice the carry.
    derivedCreditedDrift excluded high tail ≤
      coreMembershipBudgetPq (config := config) x high + openingRotation x +
        -- It also pays the credited charges that the tail observes.
        2 * pinCarryExcess (config := config) x.state +
        derivedCreditedCharges excluded high tail := by
  refine derivedCreditedDrift_le_of_prefixes excluded high start
    (fun pre => coreMembershipBudgetPq (config := config) x high + openingRotation x +
      2 * pinCarryExcess (config := config) x.state + derivedCreditedCharges excluded high pre)
    (fun pre step => Nat.add_le_add_left (derivedCreditedCharges_le_snoc excluded high pre step) _)
    (fun pre within => ?_) tail
  -- Each quorum at the prefix's end leaves the membership drift and its credited charges.
  have member :=
    coreMembershipLawPq shared pre high genesis caps raised ring order fits twoSlots
      possessed keys upgraded within
  have charged := creditedCharges_le_derived excluded high pre within
  unfold creditedStateDrift
  refine Finset.sup_le fun Q quorum => ?_
  have recentQ : Q ⊆ recentRefKeys _ :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp quorum).1
  have split := stateDrift_le_coreMembershipDrift_add pre
  have balanced := coreBalance_credited shared pre high genesis caps ring bands delays
    withdrawDelay twoSlots room inHorizon possessed keys upgraded within excluded Q
    recentQ
  have least : creditedChargesAt excluded Q pre high ≤ creditedCharges excluded pre high :=
    Finset.le_sup (f := fun Q => creditedChargesAt excluded Q pre high) quorum
  omega

/-- **Direct accountable safety from PQ, credited by each branch's quorum, with charges observed.**

The accountable stake counts three times, and each tail's drift is credited by its quorums.

The tail's balance charges stay observed: falls only of the non-voters and accountable voters. -/
theorem accountableDriftBoundPq_credited_observed {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis (config := config) (checks := checks) g)
    (possessed : shared.RegistrationsPossessed)
    (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset)
    (order : ExitChurnOrder config) (fits : RingStakeFits config preset)
    (bands : preset.IncrementWithinUpwardBand) (delays : config.UpgradeDelayFits)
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
          2 * coreMembershipBudgetPq (config := config) x
            b.state.finalizedCheckpoint.epoch.toNat +
          2 * openingRotation x + 4 * pinCarryExcess (config := config) x.state +
          2 * max (derivedCreditedCharges (accountableKeys shared left right)
              b.state.finalizedCheckpoint.epoch.toNat left)
            (derivedCreditedCharges (accountableKeys shared left right)
              b.state.finalizedCheckpoint.epoch.toNat right) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys := by
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr keys
  rcases accountable_safety_credited shared left right parameters genesis (fun _ => upgraded)
    possessed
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
      have onLeft := derivedCreditedDrift_le_budget (accountableKeys shared left right) shared
        left _
        genesis caps raised window order fits bands delays withdrawDelay twoSlots room inHorizon
          possessed keys
        upgraded start
      have onRight := derivedCreditedDrift_le_budget (accountableKeys shared left right) shared
        right _
        genesis caps raised window order fits bands delays withdrawDelay twoSlots room inHorizon
          possessed keys
        upgraded start
      have le₁ := le_max_left
        (derivedCreditedCharges (accountableKeys shared left right)
          b.state.finalizedCheckpoint.epoch.toNat left)
        (derivedCreditedCharges (accountableKeys shared left right)
          b.state.finalizedCheckpoint.epoch.toNat right)
      have le₂ := le_max_right
        (derivedCreditedCharges (accountableKeys shared left right)
          b.state.finalizedCheckpoint.epoch.toNat left)
        (derivedCreditedCharges (accountableKeys shared left right)
          b.state.finalizedCheckpoint.epoch.toNat right)
      have both : max
          (derivedCreditedDrift (accountableKeys shared left right)
            b.state.finalizedCheckpoint.epoch.toNat left)
          (derivedCreditedDrift (accountableKeys shared left right)
            b.state.finalizedCheckpoint.epoch.toNat right) ≤
          coreMembershipBudgetPq (config := config) x b.state.finalizedCheckpoint.epoch.toNat +
            openingRotation x + 2 * pinCarryExcess (config := config) x.state +
            max (derivedCreditedCharges (accountableKeys shared left right)
                b.state.finalizedCheckpoint.epoch.toNat left)
              (derivedCreditedCharges (accountableKeys shared left right)
                b.state.finalizedCheckpoint.epoch.toNat right) :=
        max_le (by omega) (by omega)
      exact .inl (.inl (by omega))
    · exact .inl (.inr hashes)
  · exact .inr collision

end EthLib.Consensus.DirectSafety
