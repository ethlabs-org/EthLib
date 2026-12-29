module

public import EthLib.Consensus.Proofs.HonestCoreQuorumLight

/-!
# The honest core quorum with each member's movement charged once

`quorum_of_genesis_top` bounds the rise of every subset of a core by one `R`.

It bounds the fall of the honest members by one `F`.

Its proof applies them once per hop and once per set, so its margin charges `10R + 6F`.

When `R` and `F` hold a per-member band, each member pays it up to 16 times.

This module charges each member's movement once, at its coefficient in the quorum.

The quorum `2·C ≤ 3·H`, for honest members `H` of the core `C`, reads `2·S(C \ H) ≤ S(H)`.

So a member outside `H` costs twice its rise, and a member of `H` once its fall.

An honest member in the last slot's committees costs at most three times its movement.

The update's admitted members are not honest members of `x`'s core.

So being in the committees costs them nothing more: the carry and churn count twice, not five times.

`moves` bounds each member's total movement of effective balance over two hops of a run by `d v`.

The hops run from `x` to a state `s`, then from `s` to a later state `u`.

`d v` covers every cause of movement: the hysteresis band and the member's own balance changes.

Those include rewards, deposits and consolidations, penalties, slashing and partial withdrawals.

The band is `StakeFall.windowTerm` per hop, so up to twice it over the two hops.

- `charge_le`: the six charges of the `e + 2` margin, in the movement `d`.
- `quorum_next_epoch_band`: the `e + 1` case.
- `quorum_two_epochs_band`: the `e + 2` case, with the movement over states between `x` and `t`.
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

/-- A set weighs at `t` its members outside `T` plus those in `T`. -/
theorem stake_sdiff_add_inter (w : ValidatorIndex → Nat) (K T : Finset ValidatorIndex) :
    stake w (K \ T) + stake w (K ∩ T) = stake w K := by
  classical
  unfold stake
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter K T), Finset.sdiff_union_inter]

/-- A set weighs its members outside a subset `H` plus `H`. -/
theorem stake_sdiff_add_of_subset (w : ValidatorIndex → Nat) {H C : Finset ValidatorIndex}
    (sub : H ⊆ C) : stake w (C \ H) + stake w H = stake w C := by
  unfold stake
  exact Finset.sum_sdiff sub

/-- One hop's rise of a set is at most its members' movement. -/
theorem riseOf_le {a t d : ValidatorIndex → Nat} (moves : ∀ v, natDist (a v) (t v) ≤ d v)
    (S : Finset ValidatorIndex) : riseOf a t S ≤ stake d S := by
  unfold riseOf stake
  exact Finset.sum_le_sum fun v _ => by have := moves v; unfold natDist at this; omega

/-- One hop's fall of a set is at most its members' movement. -/
theorem fallOf_le {a t d : ValidatorIndex → Nat} (moves : ∀ v, natDist (a v) (t v) ≤ d v)
    (S : Finset ValidatorIndex) : fallOf a t S ≤ stake d S := by
  unfold fallOf stake
  exact Finset.sum_le_sum fun v _ => by have := moves v; unfold natDist at this; omega

/-- **Each member's movement is charged once, at its coefficient in the quorum.**

Take the core `C` read at `x`, its honest members `H`, and the core `W` read at `t`.

`K` is the members of `H` that stay in `W`.

Take the committees `T`, and the weights `wx`, `wa` and `wt` of the two hops.

The quorum's slack `3·S(H) − 2·S(C)` is `S(H) − 2·S(C \ H)`.

So a member outside `H` costs twice its rise.

A member of `H` outside `T` costs once its fall, and one in `T` at most three times its movement.

So the six charges of the `e + 2` margin are at most `2·d((C ∪ W) \ H) + d(H) + 2·d(H ∩ T)`. -/
theorem charge_le {wx wa wt d : ValidatorIndex → Nat} {C W H T : Finset ValidatorIndex}
    (honestSub : H ⊆ C) (moves : ∀ v, natDist (wx v) (wa v) + natDist (wa v) (wt v) ≤ d v) :
    2 * riseOf wx wa (C \ H) + fallOf wx wa H + 3 * riseOf wx wa (H.filter (· ∈ W) ∩ T) +
        fallOf wa wt (H.filter (· ∈ W) \ T) + 2 * riseOf wa wt (W \ H.filter (· ∈ W)) +
        2 * riseOf wa wt (H.filter (· ∈ W) ∩ T) ≤
      2 * stake d ((C ∪ W) \ H) + stake d H + 2 * stake d (H ∩ T) := by
  classical
  set U := C ∪ W
  set K := H.filter (· ∈ W)
  have hc : ∀ v, v ∈ H → v ∈ C := fun v h => honestSub h
  have cU : C ⊆ U := Finset.subset_union_left
  have wU : W ⊆ U := Finset.subset_union_right
  have kU : K ⊆ U := fun v h => wU (Finset.mem_filter.mp h).2
  unfold riseOf fallOf stake
  rw [sum_subset_ite (Finset.sdiff_subset.trans cU), sum_subset_ite (honestSub.trans cU),
    sum_subset_ite (Finset.inter_subset_left.trans kU),
    sum_subset_ite (Finset.sdiff_subset.trans kU), sum_subset_ite (Finset.sdiff_subset.trans wU),
    sum_subset_ite (Finset.inter_subset_left.trans kU),
    sum_subset_ite (Finset.sdiff_subset : U \ H ⊆ U) (d ·),
    sum_subset_ite (honestSub.trans cU) (d ·),
    sum_subset_ite (Finset.inter_subset_left.trans (honestSub.trans cU)) (d ·)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have m := moves v
  unfold natDist at m
  by_cases hH : v ∈ H
  · have hC : v ∈ C := hc v hH
    by_cases hW : v ∈ W <;> by_cases hT : v ∈ T <;> simp [hH, hC, hW, hT, K, U] <;> omega
  · by_cases hW : v ∈ W <;> by_cases hT : v ∈ T <;> by_cases hC : v ∈ C <;>
      simp [hH, hC, hW, hT, K, U] <;> omega

/-- The weights of a state, as a function of the index. -/
abbrev weightAt (s : BeaconState preset .pq) : ValidatorIndex → Nat := fun v => balanceAt s v.toNat

/-- **The quorum premise at the end of `e + 1`, each member's movement charged once.**

`C` is `x`'s core of `e + 1` and `H` its honest members.

`moves` bounds each member's movement from `x` to `t` by `d v`.

The margin charges the top stake of `N` members three times.

It adds `2·d(C \ H) + d(H) + 2·top_N(d, H)` for the movement.

That is twice the others' movement, once the honest members', and twice more for those in `T`. -/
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
        (2 * stake d (Models.Network.heldCore (by decide) x (getCurrentEpoch t) \
            honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch t))) +
          stake d (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch t))) +
          2 * topStake d
            (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch t))) N) ≤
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
  rw [held] at margin
  set C := attestingSet.core.data.toList.toFinset
  set T := (committees.flatMap Array.toList).toFinset
  set H := honest.filter (· ∈ C)
  have filterEq : honest.filter (· ∈ attestingSet.core.data) = H := by
    ext v
    simp [H, C]
  rw [filterEq]
  have sub : H ⊆ C := fun _ h => (Finset.mem_filter.mp h).2
  set wx := weightAt x
  set wt := weightAt t
  -- The honest members in `T` weigh at most the top stake at `x`.
  have topX := stake_le_topStake (w := wx) (C := C) (S := H ∩ T)
    (Finset.inter_subset_left.trans sub)
    ((Finset.card_le_card Finset.inter_subset_right).trans count)
  have topD := stake_le_topStake (w := d) (C := H) (S := H ∩ T) Finset.inter_subset_left
    ((Finset.card_le_card Finset.inter_subset_right).trans count)
  have mv : ∀ v, natDist (wx v) (wt v) ≤ d v := moves
  have r1 := riseOf_le mv (C \ H)
  have r2 := riseOf_le mv (H ∩ T)
  have f1 := fallOf_le mv (H \ T)
  have dSub := stake_mono (w := d) (Finset.sdiff_subset : H \ T ⊆ H)
  have a := stake_le_add_riseOf wx wt (C \ H)
  have b := stake_le_add_riseOf wx wt (H ∩ T)
  have c := stake_le_add_fallOf wx wt (H \ T)
  have splitX := stake_sdiff_add_of_subset wx sub
  have splitT := stake_sdiff_add_of_subset wt sub
  have hX := stake_sdiff_add_inter wx H T
  have hT := stake_sdiff_add_inter wt H T
  show 2 * stake wt C ≤ 3 * stake wt (H \ T)
  omega

/-- **The quorum premise at the end of `e + 2`, each member's movement charged once.**

`C₁` is `x`'s core of `e + 1`, `W` the core `t` reads, and `H` the honest members of `C₁`.

The run's update at `e` writes `W` from `C₁` (`Run.core_two_epochs`).

`moves` bounds each member's movement over the two hops by `d v`.

The hops run from `x` to a state `s` that reaches `t`, then from `s` to `t`.

The margin charges twice the core, the carry and the churn, and three times the top stake.

The members the update admits are charged once, inside twice the carry and the churn.

It adds `2·d((C₁ ∪ W) \ H) + d(H) + 2·top_N(d, H)` for the movement. -/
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
        3 * topStake (weightAt x)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) N +
        (2 * stake d ((Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1) ∪
            attestingSet.core.data.toList.toFinset) \
            honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))) +
          stake d (honest.filter
            (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))) +
          2 * topStake d (honest.filter
            (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))) N) ≤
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
  set H := honest.filter (· ∈ C₁) with hH
  set K := H.filter (· ∈ W) with hK
  set wx := weightAt x
  set wa := weightAt after
  set wt := weightAt t
  set E := (x.coreEntryBalance (by decide)).toNat
  -- The update input weighs every set as `after` does.
  have atAfter : ∀ S, stake (effectiveBalanceNat update) S = stake wa S := fun S =>
    (stake_balanceAt_of_validators (other := after) (congrArg (·.data) same) S).symm
  have hSub : H ⊆ C₁ := fun _ h => (Finset.mem_filter.mp h).2
  have kSub : K ⊆ W := fun _ h => (Finset.mem_filter.mp h).2
  have kH : K ⊆ H := Finset.filter_subset _ _
  have charge := charge_le (wx := wx) (wa := wa) (wt := wt) (d := d) (W := W) (T := T) hSub
    (fun v => moves after ⟨toAfter⟩ ⟨post⟩ v)
  rw [← hK] at charge
  have topD := stake_le_topStake (w := d) (C := H) (S := H ∩ T) Finset.inter_subset_left
    ((Finset.card_le_card Finset.inter_subset_right).trans count)
  have topX := stake_le_topStake (w := wx) (C := C₁) (S := K ∩ T)
    (Finset.inter_subset_left.trans (kH.trans hSub))
    ((Finset.card_le_card Finset.inter_subset_right).trans count)
  -- The slack carried through the update.
  set S := 3 * (topStake wx C₁ N + riseOf wx wa (K ∩ T)) + fallOf wa wt (K \ T) +
    2 * riseOf wa wt (W \ K) + 2 * riseOf wa wt (K ∩ T)
  -- The margin at the update input.
  have riseOne := stake_le_add_riseOf wx wa (C₁ \ H)
  have fallOne := stake_le_add_fallOf wx wa H
  have splitX := stake_sdiff_add_of_subset wx hSub
  have splitA := stake_sdiff_add_of_subset wa hSub
  have churnLe := churns mid update input updateEpoch
  have activeU := input.active_of_x seedLookahead updateEpoch active
  obtain ⟨-, next, -, -, -, -, -, updated⟩ := input
  have edge : processAttestingSetUpdate config update (by decide) = .ok next := by
    have := EpochStage.action_cases.mp updated
    simpa only [EpochStage.Edge, show Fork.pq ≤ Fork.pq from Nat.le_refl _, ↓reduceDIte] using this
  have quorum := updateWritten_honestQuorum lookahead edge
    (honest.filter (· ∈ Models.Network.updateRead (by decide) update))
    (fun _ member => (Finset.mem_filter.mp member).2)
    (by rw [readEq]; exact activeU) churnLe S (by
      rw [readEq]
      simp only [atAfter]
      rw [← hH]
      omega)
  -- The written core is the one `t` reads.
  have epochT : getCurrentEpoch x + 2 = getCurrentEpoch t := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (two ▸ (getCurrentEpoch t).toNat_lt)]
    omega)
  have written : Models.Network.updateWritten config (by decide) update = W := by
    rw [← coreEq, epochT, Models.Network.heldCore_of_ok read]
  rw [written, readEq] at quorum
  simp only [atAfter] at quorum
  have e2 : stake wa ((honest.filter (· ∈ C₁)).filter (· ∈ W)) = stake wa K := rfl
  -- The second hop, in the net form.
  have splitWA := stake_sdiff_add_of_subset wa kSub
  have splitWT := stake_sdiff_add_of_subset wt kSub
  have kA := stake_sdiff_add_inter wa K T
  have kT := stake_sdiff_add_inter wt K T
  have r2a := stake_le_add_riseOf wa wt (W \ K)
  have r2b := stake_le_add_riseOf wa wt (K ∩ T)
  have f2 := stake_le_add_fallOf wa wt (K \ T)
  have r1k := stake_le_add_riseOf wx wa (K ∩ T)
  have goal : 2 * stake wt W ≤ 3 * stake wt (K \ T) := by omega
  have more : K \ T ⊆ honest.filter (· ∈ attestingSet.core.data) \ T := by
    intro v member
    simp only [Finset.mem_sdiff, Finset.mem_filter, K, H, W, List.mem_toFinset,
      Array.mem_toList_iff] at member ⊢
    exact ⟨⟨member.1.1.1, member.1.2⟩, member.2⟩
  exact goal.trans (Nat.mul_le_mul_left 3 (stake_mono more))

/-- A set of members, each weighing at most `δ`, weighs at most its size times `δ`. -/
theorem stake_le_card_mul {d : ValidatorIndex → Nat} {δ : Nat} {S : Finset ValidatorIndex}
    (bounded : ∀ v ∈ S, d v ≤ δ) : stake d S ≤ S.card * δ := by
  calc stake d S ≤ ∑ _v ∈ S, δ := Finset.sum_le_sum fun v member => bounded v member
    _ = S.card * δ := Finset.sum_const_nat fun _ _ => rfl

/-- `topStake` over `C` is at most `n` times a bound on the weights of `C`'s members. -/
theorem topStake_le_mul_of {w : ValidatorIndex → Nat} {M : Nat} {C : Finset ValidatorIndex}
    (bounded : ∀ v ∈ C, w v ≤ M) (n : Nat) : topStake w C n ≤ n * M := by
  unfold topStake
  refine Finset.sup_le fun S member => ?_
  obtain ⟨sub, small⟩ := Finset.mem_filter.mp member
  have sub := Finset.mem_powerset.mp sub
  calc stake w S ≤ S.card * M := stake_le_card_mul fun v inS => bounded v (sub inS)
    _ ≤ n * M := Nat.mul_le_mul_right M small

/-- **The honest core quorum of `plausible_liveness_pq`, each member's movement charged once.**

This is `quorum_of_genesis_top` with the rises and falls of the core bounded member by member.

`moves` bounds each member's total movement over two hops of a run from `x` by `d v`.

It holds for every run that ends by `e + 2` with no honest validator slashed.

`d v` covers every cause of movement: the hysteresis band and the member's own balance changes.

`δmax` bounds `d` on the members of `x`'s core of `e + 1` and of the cores read by `e + 2`.

It charges the members that the update at `e` admits, which `x` cannot name.

The margin is twice the core, the carry and the churn, plus three times the top stake.

The update's admitted members are charged once, inside twice the carry and the churn.

The movement adds twice `d` over the core's other members and `CORE_SIZE · δmax` for the admitted.

It adds once `d` over the honest members, and twice `N · δmax` for those in the committees.

`quorum_of_genesis_top` stays as it is. -/
theorem quorum_of_genesis_band (caps : CapOrder preset)
    -- Balances at `x` are within Izar's maximum only if that is at least Electra's.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (three : preset.ATTESTING_SET_EPOCHS = 3) (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config .bls g)
    {x : BeaconState preset .pq} (shared : Run config .bls g ⟨.pq, x⟩)
    (honest : Finset ValidatorIndex) (d : ValidatorIndex → Nat) {δmax : Nat}
    (dCore : ∀ v ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1), d v ≤ δmax)
    (dLater : ∀ u : BeaconState preset .pq, Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, u⟩) →
      (getCurrentEpoch u).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest u →
      ∀ attestingSet : AttestingSet preset,
        getAttestingSet u (by decide) (getCurrentEpoch u) = .ok attestingSet →
      ∀ v ∈ attestingSet.core.data.toList.toFinset, d v ≤ δmax)
    (moves : ∀ (s u : BeaconState preset .pq), Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, s⟩) →
      Nonempty (Run config .bls ⟨.pq, s⟩ ⟨.pq, u⟩) →
      (getCurrentEpoch u).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest u →
      ∀ v, natDist (balanceAt x v.toNat) (balanceAt s v.toNat) +
        natDist (balanceAt s v.toNat) (balanceAt u v.toNat) ≤ d v)
    (active : ∀ v ∈ honest.filter
      (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)),
      isActiveAt x (getCurrentEpoch x + 2) v.toNat = true)
    (margin : 2 * stake (weightAt x)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) +
        2 * ((x.coreEntryBalance (by decide)).toNat +
          Models.Network.coreEntryChurnCap config preset) +
        3 * topStake (weightAt x) (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))
          ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
            (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat) +
        (2 * (stake d (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1) \
              honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))) +
            config.CORE_SIZE.toNat * δmax) +
          stake d (honest.filter
            (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))) +
          2 * ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
            (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat * δmax)) ≤
      3 * stake (weightAt x)
        (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)))) :
    ∀ (t : BeaconState preset .pq) (_ : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      (getCurrentEpoch x).toNat < (getCurrentEpoch t).toNat →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      HonestUnslashed honest t →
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
  intro t run after within clean attestingSet read committees committeesOk
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  have sized : AttestingSetsSized config x := shared.attestingSetsSized_of_lt early
  have count := count_of_run sized t ⟨run⟩ committees committeesOk
  by_cases next : (getCurrentEpoch t).toNat = (getCurrentEpoch x).toNat + 1
  · have epochT : getCurrentEpoch x + 1 = getCurrentEpoch t := UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_add, UInt64.toNat_one,
        Nat.mod_eq_of_lt (next ▸ (getCurrentEpoch t).toNat_lt)]
      omega)
    have moved : ∀ v, natDist (balanceAt x v.toNat) (balanceAt t v.toNat) ≤ d v := fun v => by
      have := moves t t ⟨run⟩ ⟨.nil⟩ within clean v
      unfold natDist at this ⊢
      omega
    rw [epochT] at margin dCore
    have topH := topStake_le_mul_of
      (C := honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch t)))
      (fun v member => dCore v (Finset.mem_filter.mp member).2)
      ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat + (preset.SLOTS_PER_EPOCH.toNat - 1)) /
        preset.SLOTS_PER_EPOCH.toNat)
    exact quorum_next_epoch_band lookahead three run next read honest d moved count (by omega)
  · have two : (getCurrentEpoch t).toNat = (getCurrentEpoch x).toNat + 2 := by omega
    set N := (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
      (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat
    set C₁ := Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)
    set W := attestingSet.core.data.toList.toFinset
    set H := honest.filter (· ∈ C₁)
    have topH := topStake_le_mul_of (C := H)
      (fun v member => dCore v (Finset.mem_filter.mp member).2) N
    -- The core `t` reads has at most `CORE_SIZE` members.
    have sizedT :=
      run.attestingSetsSized sized (Nat.le_refl _) (getCurrentEpoch t) attestingSet read
    have cardW : W.card ≤ config.CORE_SIZE.toNat :=
      (List.toFinset_card_le _).trans (by simpa using sizedT.1)
    -- Only the members the update admits need `δmax`.
    have stakeW := stake_le_card_mul (S := W \ C₁) (d := d) (δ := δmax)
      (fun v member =>
        dLater t ⟨run⟩ within clean attestingSet read v (Finset.mem_sdiff.mp member).1)
    have cardAdmitted : (W \ C₁).card ≤ config.CORE_SIZE.toNat :=
      (Finset.card_le_card Finset.sdiff_subset).trans cardW
    have bound : (W \ C₁).card * δmax ≤ config.CORE_SIZE.toNat * δmax :=
      Nat.mul_le_mul_right _ cardAdmitted
    have cover : (C₁ ∪ W) \ H ⊆ (C₁ \ H) ∪ (W \ C₁) := by
      intro v member
      simp only [Finset.mem_sdiff, Finset.mem_union] at member ⊢
      tauto
    have union := (stake_mono (w := d) cover).trans (stake_union_le _ _)
    have marginTwo : 2 * stake (weightAt x) C₁ +
        2 * ((x.coreEntryBalance (by decide)).toNat +
          Models.Network.coreEntryChurnCap config preset) +
        3 * topStake (weightAt x) C₁ N +
        (2 * stake d ((C₁ ∪ W) \ H) + stake d H + 2 * topStake d H N) ≤
      3 * stake (weightAt x) H := by
      omega
    exact quorum_two_epochs_band lookahead three seedLookahead run sized
      (shared.attestingSetsNodup_of_lt early) two read honest d
      (fun s first second v => moves s t first second within clean v) count
      (fun mid update input updateEpoch limit computed =>
        Models.Network.runCoreChurnWithin_of_run caps (Nat.le_refl _) genesis (fun _ => raised)
          shared update (input.within (Nat.le_refl _) updateEpoch) limit computed)
      active marginTwo

end EthLib.Consensus
