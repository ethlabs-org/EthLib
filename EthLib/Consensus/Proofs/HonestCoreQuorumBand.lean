module

public import EthLib.Consensus.Proofs.HonestCoreQuorumLight

/-!
# The honest core quorum with each member's movement charged once

`quorum_of_genesis_top` bounds the rise of every subset of a core by one `R`.

It bounds the fall of the honest members by one `F`.

Its proof applies them once per hop and once per set, so its margin charges `10R + 6F`.

When `R` and `F` hold a per-member band, each member pays it up to 16 times.

This module charges each member's movement once, at its own coefficient in the margin.

`moves` bounds each member's total movement of effective balance over two hops of a run by `d v`.

The hops run from `x` to a state `s`, then from `s` to a later state `u`.

`d v` covers every cause of movement: the hysteresis band and the member's own balance changes.

Those include penalties, slashing and partial withdrawals.

- `charge_le`: a member moving by `m₁ + m₂` costs at most `(2 + [H] + 3·[T]) · (m₁ + m₂)`.
- `quorum_next_epoch_band`: the `e + 1` case.
- `quorum_two_epochs_band`: the `e + 2` case, with the movement observed on the run to `t`.
- `quorum_of_genesis_band`: both, from a run from genesis, with one margin at `x`.

`quorum_of_genesis_top` stays as it is.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config}

/-- The distance between two natural numbers. -/
def natDist (a b : Nat) : Nat := (a - b) + (b - a)

/-- The rise of a set from weights `a` to weights `t`, member by member. -/
def riseOf (a t : ValidatorIndex → Nat) (S : Finset ValidatorIndex) : Nat :=
  ∑ v ∈ S, (t v - a v)

/-- The fall of a set from weights `a` to weights `t`, member by member. -/
def fallOf (a t : ValidatorIndex → Nat) (S : Finset ValidatorIndex) : Nat :=
  ∑ v ∈ S, (a v - t v)

/-- A set weighs at `t` at most its weight at `a` plus its members' rises. -/
theorem stake_le_add_riseOf (a t : ValidatorIndex → Nat) (S : Finset ValidatorIndex) :
    stake t S ≤ stake a S + riseOf a t S := by
  unfold stake riseOf
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ => by omega

/-- A set weighs at `a` at most its weight at `t` plus its members' falls. -/
theorem stake_le_add_fallOf (a t : ValidatorIndex → Nat) (S : Finset ValidatorIndex) :
    stake a S ≤ stake t S + fallOf a t S := by
  unfold stake fallOf
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ => by omega

/-- A sum over a subset of `U` is the sum over `U` of the terms kept by membership. -/
private theorem sum_subset_ite {S U : Finset ValidatorIndex} (sub : S ⊆ U)
    (f : ValidatorIndex → Nat) [DecidablePred (· ∈ S)] :
    ∑ v ∈ S, f v = ∑ v ∈ U, if v ∈ S then f v else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext v
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨sub h, h⟩, fun h => h.2⟩

/-- **Each member's movement is charged once.**

Take the core `C` read at `x`, the core `W` read at `t` and the honest members `H` of `C`.

Take the committees `T`, and the weights `wx`, `wa` and `wt` of the two hops.

The six charges of the `e + 2` margin are at most twice the movement of `C ∪ W`.

Add once the movement of `H`, and three times that of the members of `C ∪ W` in `T`.

A member's movement is its total over the two hops, `m₁ + m₂`, at most `d v`. -/
theorem charge_le {wx wa wt d : ValidatorIndex → Nat} {C W H T : Finset ValidatorIndex}
    (honestSub : H ⊆ C) (moves : ∀ v, natDist (wx v) (wa v) + natDist (wa v) (wt v) ≤ d v) :
    2 * riseOf wx wa C + 3 * fallOf wx wa H + 3 * riseOf wx wa (C ∩ T) +
        2 * riseOf wa wt W + 3 * fallOf wa wt (H ∩ W) + 3 * riseOf wa wt (W ∩ T) ≤
      2 * stake d (C ∪ W) + stake d H + 3 * stake d ((C ∪ W) ∩ T) := by
  classical
  set U := C ∪ W
  have cU : C ⊆ U := Finset.subset_union_left
  have wU : W ⊆ U := Finset.subset_union_right
  have hU : H ⊆ U := honestSub.trans cU
  have ctU : C ∩ T ⊆ U := Finset.inter_subset_left.trans cU
  have wtU : W ∩ T ⊆ U := Finset.inter_subset_left.trans wU
  have hwU : H ∩ W ⊆ U := Finset.inter_subset_left.trans hU
  have utU : U ∩ T ⊆ U := Finset.inter_subset_left
  unfold riseOf fallOf stake
  rw [sum_subset_ite cU, sum_subset_ite hU, sum_subset_ite ctU, sum_subset_ite wU,
    sum_subset_ite hwU, sum_subset_ite wtU, sum_subset_ite hU (d ·), sum_subset_ite utU (d ·)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have m := moves v
  unfold natDist at m
  have hc : v ∈ H → v ∈ C := fun h => honestSub h
  split_ifs <;> simp only [Finset.mem_inter] at * <;>
    first | omega | (exfalso; tauto)

/-- The weights of a state, as a function of the index. -/
abbrev weightAt (s : BeaconState preset .pq) : ValidatorIndex → Nat := fun v => balanceAt s v.toNat

/-- **The quorum premise at the end of `e + 1`, each member's movement charged once.**

`C` is `x`'s core of `e + 1` and `H` its honest members.

`moves` bounds each member's movement from `x` to `t` by `d v`.

The margin charges the top stake of `N` members once, plus `2·d(C) + d(H) + 3·top_N(d)`. -/
theorem quorum_next_epoch_band {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    {x t : BeaconState preset .pq} (run : Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩)
    (next : (getCurrentEpoch t).toNat = (getCurrentEpoch x).toNat + 1)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet)
    {committees : List (Array ValidatorIndex)} (honest : Finset ValidatorIndex) {N : Nat}
    (d : ValidatorIndex → Nat)
    (moves : ∀ v, natDist (balanceAt x v.toNat) (balanceAt t v.toNat) ≤ d v)
    (count : (committees.flatMap Array.toList).toFinset.card ≤ N)
    (margin : 2 * stake (weightAt x) (Models.Network.heldCore (by decide) x (getCurrentEpoch t)) +
        3 * topStake (weightAt x) (Models.Network.heldCore (by decide) x (getCurrentEpoch t)) N +
        (2 * stake d (Models.Network.heldCore (by decide) x (getCurrentEpoch t)) +
          stake d (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch t))) +
          3 * topStake d (Models.Network.heldCore (by decide) x (getCurrentEpoch t)) N) ≤
      3 * stake (weightAt x)
        (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch t)))) :
    2 * stake (fun index => balanceAt t index.toNat) attestingSet.core.data.toList.toFinset ≤
      3 * stake (fun index => balanceAt t index.toNat)
        (honest.filter (· ∈ attestingSet.core.data) \ (committees.flatMap Array.toList).toFinset)
    := by
  classical
  have held : Models.Network.heldCore (by decide) x (getCurrentEpoch t) =
      attestingSet.core.data.toList.toFinset := by
    have same := Models.Network.Run.getAttestingSet_next (e := getCurrentEpoch t) lookahead three
      run (Nat.le_refl _) (Nat.le_refl _) next (Nat.le_trans (Nat.le_of_eq next) (Nat.le_succ _))
    unfold Models.Network.heldCore
    rw [← same, read]
  have filterEq : honest.filter (· ∈ attestingSet.core.data.toList.toFinset) =
      honest.filter (· ∈ attestingSet.core.data) := by
    ext v
    simp
  rw [held, filterEq] at margin
  set C := attestingSet.core.data.toList.toFinset
  set T := (committees.flatMap Array.toList).toFinset
  set H := honest.filter (· ∈ attestingSet.core.data)
  have sub : H ⊆ C := by
    intro v member
    simpa [C] using (Finset.mem_filter.mp member).2
  -- One hop: the second hop of `charge_le` is empty.
  have charge := charge_le (wx := weightAt x) (wa := weightAt t) (wt := weightAt t) (d := d)
    (W := C) (T := T) sub (fun v => by
      have := moves v
      unfold natDist at this ⊢
      simp only [weightAt]
      omega)
  have selfRise : riseOf (weightAt t) (weightAt t) C = 0 := by simp [riseOf]
  have selfFall : fallOf (weightAt t) (weightAt t) (H ∩ C) = 0 := by simp [fallOf]
  have selfRiseT : riseOf (weightAt t) (weightAt t) (C ∩ T) = 0 := by simp [riseOf]
  rw [Finset.union_self] at charge
  have top := stake_le_topStake (w := d) (C := C) (S := C ∩ T) Finset.inter_subset_left
    ((Finset.card_le_card Finset.inter_subset_right).trans count)
  have topX := stake_le_topStake (w := weightAt x) (C := C) (S := C ∩ T) Finset.inter_subset_left
    ((Finset.card_le_card Finset.inter_subset_right).trans count)
  have excluded : stake (weightAt t) (C ∩ T) ≤
      topStake (weightAt x) C N + riseOf (weightAt x) (weightAt t) (C ∩ T) := by
    have := stake_le_add_riseOf (weightAt x) (weightAt t) (C ∩ T)
    omega
  exact quorum_of_margin_excluded sub (stake_le_add_riseOf (weightAt x) (weightAt t) C)
    (stake_le_add_fallOf (weightAt x) (weightAt t) H) excluded (by omega)

/-- **The quorum premise at the end of `e + 2`, each member's movement charged once.**

`C₁` is `x`'s core of `e + 1`, `W` the core `t` reads, and `H` the honest members of `C₁`.

The run's update at `e` writes `W` from `C₁` (`Run.core_two_epochs`).

`moves` bounds each member's movement over the two hops by `d v`.

The hops run from `x` to a state `s` that reaches `t`, then from `s` to `t`.

The margin charges the top stake, the carry and the churn as `quorum_two_epochs_top` at `R = F = 0`.

It adds `2·d(C₁ ∪ W) + d(H) + 3·top_N(d)` over `C₁ ∪ W`. -/
theorem quorum_two_epochs_band (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (three : preset.ATTESTING_SET_EPOCHS = 3) (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {x t : BeaconState preset .pq} (run : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩)
    (sized : AttestingSetsSized config x) (nodup : AttestingSetsNodup x)
    (two : (getCurrentEpoch t).toNat = (getCurrentEpoch x).toNat + 2)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet)
    {committees : List (Array ValidatorIndex)} (honest : Finset ValidatorIndex) {N C : Nat}
    (d : ValidatorIndex → Nat)
    (moves : ∀ s : BeaconState preset .pq, Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, s⟩) →
      Nonempty (Run config .bls ⟨.pq, s⟩ ⟨.pq, t⟩) →
      ∀ v, natDist (balanceAt x v.toNat) (balanceAt s v.toNat) +
        natDist (balanceAt s v.toNat) (balanceAt t v.toNat) ≤ d v)
    (count : (committees.flatMap Array.toList).toFinset.card ≤ N)
    (churns : ∀ mid update : BeaconState preset .pq, Models.Network.Run.UpdateAt run mid update →
      getCurrentEpoch update = getCurrentEpoch x →
      ∀ churn, getCoreEntryChurnLimit config update = .ok churn → churn.toNat ≤ C)
    (active : ∀ v ∈ honest.filter
      (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)),
      isActiveAt x (getCurrentEpoch x + 2) v.toNat = true)
    (margin : 2 * stake (weightAt x)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) +
        2 * ((x.coreEntryBalance (by decide)).toNat + C) +
        3 * (topStake (weightAt x)
            (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) N +
          (x.coreEntryBalance (by decide)).toNat + C) +
        (2 * stake d (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1) ∪
            attestingSet.core.data.toList.toFinset) +
          stake d (honest.filter
            (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))) +
          3 * topStake d (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1) ∪
            attestingSet.core.data.toList.toFinset) N) ≤
      3 * stake (weightAt x)
        (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)))) :
    2 * stake (fun index => balanceAt t index.toNat) attestingSet.core.data.toList.toFinset ≤
      3 * stake (fun index => balanceAt t index.toNat)
        (honest.filter (· ∈ attestingSet.core.data) \ (committees.flatMap Array.toList).toFinset)
    := by
  classical
  obtain ⟨mid, update, after, input, updateEpoch, readEq, coreEq, same, moved, ⟨toAfter⟩, ⟨post⟩,
    carry⟩ := Run.core_two_epochs lookahead three (Nat.le_refl _) run sized nodup two
  set C₁ := Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)
  set W := attestingSet.core.data.toList.toFinset
  set T := (committees.flatMap Array.toList).toFinset
  set H := honest.filter (· ∈ C₁)
  set wx := weightAt x
  set wa := weightAt after
  set wt := weightAt t
  set E := (x.coreEntryBalance (by decide)).toNat
  -- The update input weighs every set as `after` does.
  have atAfter : ∀ S, stake (effectiveBalanceNat update) S = stake wa S := fun S =>
    (stake_balanceAt_of_validators (other := after) (congrArg (·.data) same) S).symm
  have hSub : H ⊆ C₁ := fun _ h => (Finset.mem_filter.mp h).2
  have charge := charge_le (wx := wx) (wa := wa) (wt := wt) (d := d) (W := W) (T := T) hSub
    (fun v => moves after ⟨toAfter⟩ ⟨post⟩ v)
  have topD := stake_le_topStake (w := d) (C := C₁ ∪ W) (S := (C₁ ∪ W) ∩ T)
    Finset.inter_subset_left ((Finset.card_le_card Finset.inter_subset_right).trans count)
  have topX := stake_le_topStake (w := wx) (C := C₁) (S := C₁ ∩ T) Finset.inter_subset_left
    ((Finset.card_le_card Finset.inter_subset_right).trans count)
  have interEq : H ∩ W = H.filter (· ∈ W) := (Finset.filter_mem_eq_inter).symm
  rw [interEq] at charge
  -- The slack carried through the update.
  set L := topStake wx C₁ N + riseOf wx wa (C₁ ∩ T) + E + C + riseOf wa wt (W ∩ T)
  set S := 2 * riseOf wa wt W + 3 * fallOf wa wt (H.filter (· ∈ W)) + 3 * L
  -- The margin at the update input.
  have riseOne := stake_le_add_riseOf wx wa C₁
  have fallOne := stake_le_add_fallOf wx wa H
  have churnLe := churns mid update input updateEpoch
  have activeU := input.active_of_x seedLookahead updateEpoch active
  obtain ⟨-, next, -, -, -, -, -, updated⟩ := input
  have edge : processAttestingSetUpdate config update (by decide) = .ok next := by
    have := EpochStage.action_cases.mp updated
    simpa only [EpochStage.Edge, show Fork.pq ≤ Fork.pq from Nat.le_refl _, ↓reduceDIte] using this
  have readH : honest.filter (· ∈ Models.Network.updateRead (by decide) update) = H := by
    rw [readEq]
  have quorum := updateWritten_honestQuorum lookahead edge
    (honest.filter (· ∈ Models.Network.updateRead (by decide) update))
    (fun _ member => (Finset.mem_filter.mp member).2)
    (by rw [readEq]; exact activeU) churnLe S (by
      rw [readEq]
      simp only [atAfter]
      have e1 : stake wa (honest.filter (· ∈ C₁)) = stake wa H := rfl
      omega)
  -- The written core is the one `t` reads.
  have epochT : getCurrentEpoch x + 2 = getCurrentEpoch t := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (two ▸ (getCurrentEpoch t).toNat_lt)]
    omega)
  have written : Models.Network.updateWritten config (by decide) update = W := by
    rw [← coreEq, epochT, Models.Network.heldCore_of_ok read]
  have admitted := updateWritten_admitted_le lookahead edge churnLe
  rw [written, readEq, atAfter] at admitted
  rw [written, readEq] at quorum
  simp only [atAfter] at quorum
  -- The excluded stake at `t`: members of `C₁`, then the admitted.
  have excluded : stake wt (W ∩ T) ≤ L := by
    have rise := stake_le_add_riseOf wa wt (W ∩ T)
    have cover : W ∩ T ⊆ (C₁ ∩ T) ∪ (W \ C₁) := by
      intro v member
      obtain ⟨inW, inT⟩ := Finset.mem_inter.mp member
      by_cases old : v ∈ C₁
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨old, inT⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨inW, old⟩)
    have split := (stake_mono (w := wa) cover).trans (stake_union_le _ _)
    have old := stake_le_add_riseOf wx wa (C₁ ∩ T)
    omega
  have kSub : H.filter (· ∈ W) ⊆ W := fun _ h => (Finset.mem_filter.mp h).2
  have e2 : stake wa ((honest.filter (· ∈ C₁)).filter (· ∈ W)) = stake wa (H.filter (· ∈ W)) := rfl
  have final := quorum_of_margin_excluded kSub (stake_le_add_riseOf wa wt W)
    (stake_le_add_fallOf wa wt (H.filter (· ∈ W))) excluded (by omega)
  have more : H.filter (· ∈ W) \ T ⊆ honest.filter (· ∈ attestingSet.core.data) \ T := by
    intro v member
    simp only [Finset.mem_sdiff, Finset.mem_filter, H, W, List.mem_toFinset,
      Array.mem_toList_iff] at member ⊢
    exact ⟨⟨member.1.1.1, member.1.2⟩, member.2⟩
  exact final.trans (Nat.mul_le_mul_left 3 (stake_mono more))

/-- A set of members, each weighing at most `δ`, weighs at most its size times `δ`. -/
theorem stake_le_card_mul {d : ValidatorIndex → Nat} {δ : Nat} (bounded : ∀ v, d v ≤ δ)
    (S : Finset ValidatorIndex) : stake d S ≤ S.card * δ := by
  calc stake d S ≤ ∑ _v ∈ S, δ := Finset.sum_le_sum fun v _ => bounded v
    _ = S.card * δ := Finset.sum_const_nat fun _ _ => rfl

/-- **The honest core quorum of `plausible_liveness_pq`, each member's movement charged once.**

This is `quorum_of_genesis_top` with the rises and falls of the core bounded member by member.

`moves` bounds each member's total movement over two hops of a run from `x` by `d v`.

It holds for every run that ends by `e + 2`.

`d v` covers every cause of movement: the hysteresis band and the member's own balance changes.

`δmax` bounds `d` on every validator, for the members that the update at `e` admits.

The margin is `quorum_of_genesis_top`'s at `R = F = 0`, plus four charges.

They are twice the movement of `x`'s core of `e + 1`, and twice `CORE_SIZE · δmax` for `e + 2`.

They add once the movement of the honest members, and three times `N · δmax` for the committees.

`quorum_of_genesis_top` stays as it is. -/
theorem quorum_of_genesis_band (caps : CapOrder preset) (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (three : preset.ATTESTING_SET_EPOCHS = 3) (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config .bls g)
    {x : BeaconState preset .pq} (shared : Run config .bls g ⟨.pq, x⟩)
    (honest : Finset ValidatorIndex) (d : ValidatorIndex → Nat) {δmax : Nat}
    (dLe : ∀ v, d v ≤ δmax)
    (moves : ∀ (s u : BeaconState preset .pq), Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, s⟩) →
      Nonempty (Run config .bls ⟨.pq, s⟩ ⟨.pq, u⟩) →
      (getCurrentEpoch u).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∀ v, natDist (balanceAt x v.toNat) (balanceAt s v.toNat) +
        natDist (balanceAt s v.toNat) (balanceAt u v.toNat) ≤ d v)
    (active : ∀ v ∈ honest.filter
      (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)),
      isActiveAt x (getCurrentEpoch x + 2) v.toNat = true)
    (margin : 2 * stake (weightAt x)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) +
        2 * ((x.coreEntryBalance (by decide)).toNat +
          Models.Network.coreEntryChurnCap config preset) +
        3 * (topStake (weightAt x) (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))
            ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
              (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat) +
          (x.coreEntryBalance (by decide)).toNat + Models.Network.coreEntryChurnCap config preset) +
        (2 * (stake d (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) +
            config.CORE_SIZE.toNat * δmax) +
          stake d (honest.filter
            (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))) +
          3 * ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
            (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat * δmax)) ≤
      3 * stake (weightAt x)
        (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)))) :
    ∀ (t : BeaconState preset .pq) (_ : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      (getCurrentEpoch x).toNat < (getCurrentEpoch t).toNat →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      ∀ (attestingSet : AttestingSet preset),
        getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet →
      ∀ committees : List (Array ValidatorIndex), (List.range
          (getCommitteeCountPerSlot t (getCurrentEpoch t)).toNat).mapM
        (fun position => getBeaconCommittee t t.slot position.toUInt64) = .ok committees →
      2 * stake (fun index => balanceAt t index.toNat) attestingSet.core.data.toList.toFinset ≤
        3 * stake (fun index => balanceAt t index.toNat)
          (honest.filter (· ∈ attestingSet.core.data) \
            (committees.flatMap Array.toList).toFinset) := by
  classical
  intro t run after within attestingSet read committees committeesOk
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  have sized : AttestingSetsSized config x := shared.attestingSetsSized_of_lt early
  have count := count_of_run sized t ⟨run⟩ committees committeesOk
  by_cases next : (getCurrentEpoch t).toNat = (getCurrentEpoch x).toNat + 1
  · have epochT : getCurrentEpoch x + 1 = getCurrentEpoch t := UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_add, UInt64.toNat_one,
        Nat.mod_eq_of_lt (next ▸ (getCurrentEpoch t).toNat_lt)]
      omega)
    have moved : ∀ v, natDist (balanceAt x v.toNat) (balanceAt t v.toNat) ≤ d v := fun v => by
      have := moves t t ⟨run⟩ ⟨.nil⟩ within v
      unfold natDist at this ⊢
      omega
    rw [epochT] at margin
    have topC := topStake_le_mul dLe
      (Models.Network.heldCore (by decide) x (getCurrentEpoch t)) ((config.CORE_SIZE.toNat +
        config.ORBIT_SIZE.toNat + (preset.SLOTS_PER_EPOCH.toNat - 1)) /
        preset.SLOTS_PER_EPOCH.toNat)
    exact quorum_next_epoch_band lookahead three run next read honest d moved count (by omega)
  · have two : (getCurrentEpoch t).toNat = (getCurrentEpoch x).toNat + 2 := by omega
    set N := (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
      (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat
    set C₁ := Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)
    set W := attestingSet.core.data.toList.toFinset
    have topU := topStake_le_mul dLe (C₁ ∪ W) N
    -- The core `t` reads has at most `CORE_SIZE` members.
    have sizedT :=
      run.attestingSetsSized sized (Nat.le_refl _) (getCurrentEpoch t) attestingSet read
    have cardW : W.card ≤ config.CORE_SIZE.toNat :=
      (List.toFinset_card_le _).trans (by simpa using sizedT.1)
    have stakeW := stake_le_card_mul dLe W
    have union := stake_union_le (w := d) C₁ W
    have bound : W.card * δmax ≤ config.CORE_SIZE.toNat * δmax := Nat.mul_le_mul_right _ cardW
    have marginTwo : 2 * stake (weightAt x) C₁ +
        2 * ((x.coreEntryBalance (by decide)).toNat +
          Models.Network.coreEntryChurnCap config preset) +
        3 * (topStake (weightAt x) C₁ N + (x.coreEntryBalance (by decide)).toNat +
          Models.Network.coreEntryChurnCap config preset) +
        (2 * stake d (C₁ ∪ W) + stake d (honest.filter (· ∈ C₁)) + 3 * topStake d (C₁ ∪ W) N) ≤
      3 * stake (weightAt x) (honest.filter (· ∈ C₁)) := by
      omega
    exact quorum_two_epochs_band lookahead three seedLookahead run sized
      (shared.attestingSetsNodup_of_lt early) two read honest d
      (fun s first second v => moves s t first second within v) count
      (fun mid update input updateEpoch limit computed =>
        Models.Network.runCoreChurnWithin_of_run caps (Nat.le_refl _) genesis shared update
          (input.within (Nat.le_refl _) updateEpoch) limit computed)
      active marginTwo

end EthLib.Consensus
