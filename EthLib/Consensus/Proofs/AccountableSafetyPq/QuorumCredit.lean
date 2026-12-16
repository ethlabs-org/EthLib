module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.AccountableBound

/-!
# The balance drift at PQ, credited by a quorum's own voters (pq-orbit-swarm task 479)

A quorum at a tail's end credits its voters' falls against the drift (`voterCredit`).

This module bounds what is left of the balance part by charges the tail observes.

Only the falls of the quorum's non-voters and accountable voters are charged.

The voters' rises count twice more, since their falls are credited.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The full fall charges of the keys `S` of `x`, each at its first position at `x`.

Each key pays its penalties and partials in the tail's replay, the window term and its deficit. -/
noncomputable def fallChargesOn (x : ForkedBeaconState preset) (S : Finset BLSPubkey)
    (events : List (BalanceEvent preset)) : Nat :=
  ∑ k ∈ S, (StakeFall.penalties (keyPosition x.state k) events +
    StakeFall.partials (keyPosition x.state k) events + StakeFall.windowTerm preset +
      openingDeficitAt x (keyPosition x.state k))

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
    (keys : ¬ LegacyKeyCollision shared.legacyKeys) (upgraded : PqInSharedPrefix x)
    (within : (getCurrentEpoch u.state).toNat ≤ high + 1)
    (excluded Q : Finset BLSPubkey) (recentQ : Q ⊆ recentRefKeys u.state) :
    coreBalanceDrift tail ≤ voterCredit excluded Q x u + creditedChargesAt excluded Q tail high := by
  classical
  have pq : .pq ≤ x.fork := upgraded
  have unique := shared.pubkeysDistinct_of_keys genesis keys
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
      withdrawDelay twoSlots ring.seedRoom unique room inH within replayed (sub member)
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
  dsimp only [V, Vn, Ve] at *
  omega

end EthLib.Consensus.DirectSafety
