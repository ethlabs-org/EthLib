module

public import EthLib.Consensus.Proofs.HonestCoreQuorumBand
public import EthLib.Consensus.Proofs.HonestCoreQuorumRiseFall

/-!
# The band form of the honest core quorum, read along the run

This is pq-orbit-swarm task 497.

`quorum_of_genesis_band` bounds each member's movement by `d v`, fixed before the run.

So `d v` must cover each member's worst run, and the margin adds those worst cases.

A term bounded only over a whole tail is then charged in full to every member.

These are the orbit uplift and the credits.

Its `natDist` also charges the falls of the members outside `H`, which the quorum does not need.

This module charges the quorum's movement along the run itself, by direction.

A member outside `H` pays twice its rise, a member of `H` once its fall.

A member of `H` in the last slot's committees pays at most three times its rise besides.

- `upOf`, `downOf`: a member's rise and fall over two hops.
- `charge_le_dir`: the six charges of the `e + 2` margin, in `upOf` and `downOf`.
- `quorum_next_epoch_charged`, `quorum_two_epochs_charged`: the two cases with the charge bounded.
- `upOf_le`, `fallFirst_le`, `downOf_le`: a member's rise and fall over the two hops of a tail.
  Each costs one window term, read from task 381's ledgers through task 457's position bounds.
- `sum_riseCharge_le`, `sum_fallCharge_le`: the members' charges, within the priced terms.
- `quorum_of_genesis_band_sums`: the quorum from one margin at `x`, with the priced terms.
- `quorum_of_genesis_band_sums_of_coreCredits_of_epochStart`: the same at an epoch's first state.
  There the surplus and the deficit are zero.

`quorum_of_genesis_band` and `quorum_of_genesis_top` stay as they are.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config}

/-- A member's rise over two hops, from weights `a` to `b` to `c`. -/
def upOf (a b c : ValidatorIndex → Nat) (v : ValidatorIndex) : Nat :=
  (b v - a v) + (c v - b v)

/-- A member's fall over two hops, from weights `a` to `b` to `c`. -/
def downOf (a b c : ValidatorIndex → Nat) (v : ValidatorIndex) : Nat :=
  (a v - b v) + (b v - c v)

/-- An honest member's fall over the hops it is charged for.

A member that stays in the core `W` pays both hops' falls, one that leaves pays the first. -/
def honestDownOf (W : Finset ValidatorIndex) (a b c : ValidatorIndex → Nat)
    (v : ValidatorIndex) : Nat :=
  if v ∈ W then downOf a b c v else a v - b v

/-- A sum over a subset of `U` is the sum over `U` of the terms kept by membership. -/
private theorem sum_subset_ite' {S U : Finset ValidatorIndex} (sub : S ⊆ U)
    (f : ValidatorIndex → Nat) [DecidablePred (· ∈ S)] :
    ∑ v ∈ S, f v = ∑ v ∈ U, if v ∈ S then f v else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext v
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨sub h, h⟩, fun h => h.2⟩

/-- **The six charges of the `e + 2` margin, by direction.**

This is `charge_le` with a member's rise and fall in place of its movement.

A member outside `H` pays twice its rise, and a member of `H` once its fall.

A member of `H` that leaves `W` pays only the first hop's fall (`honestDownOf`).

A member of `H` in `T` pays three times its rise besides. -/
theorem charge_le_dir {wx wa wt : ValidatorIndex → Nat} {C W H T : Finset ValidatorIndex}
    (honestSub : H ⊆ C) :
    2 * riseOf wx wa (C \ H) + fallOf wx wa H + 3 * riseOf wx wa (H.filter (· ∈ W) ∩ T) +
        fallOf wa wt (H.filter (· ∈ W) \ T) + 2 * riseOf wa wt (W \ H.filter (· ∈ W)) +
        2 * riseOf wa wt (H.filter (· ∈ W) ∩ T) ≤
      2 * stake (upOf wx wa wt) ((C ∪ W) \ H) + stake (honestDownOf W wx wa wt) H +
        3 * stake (upOf wx wa wt) (H ∩ T) := by
  classical
  set U := C ∪ W
  set K := H.filter (· ∈ W)
  have hc : ∀ v, v ∈ H → v ∈ C := fun v h => honestSub h
  have cU : C ⊆ U := Finset.subset_union_left
  have wU : W ⊆ U := Finset.subset_union_right
  have kU : K ⊆ U := fun v h => wU (Finset.mem_filter.mp h).2
  unfold riseOf fallOf stake
  rw [sum_subset_ite' (Finset.sdiff_subset.trans cU), sum_subset_ite' (honestSub.trans cU),
    sum_subset_ite' (Finset.inter_subset_left.trans kU),
    sum_subset_ite' (Finset.sdiff_subset.trans kU), sum_subset_ite' (Finset.sdiff_subset.trans wU),
    sum_subset_ite' (Finset.inter_subset_left.trans kU),
    sum_subset_ite' (Finset.sdiff_subset : U \ H ⊆ U) (upOf wx wa wt ·),
    sum_subset_ite' (honestSub.trans cU) (honestDownOf W wx wa wt ·),
    sum_subset_ite' (Finset.inter_subset_left.trans (honestSub.trans cU)) (upOf wx wa wt ·)]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  unfold upOf honestDownOf downOf
  by_cases hH : v ∈ H
  · have hC : v ∈ C := hc v hH
    by_cases hW : v ∈ W <;> by_cases hT : v ∈ T <;> simp [hH, hC, hW, hT, K, U]
    omega
  · by_cases hW : v ∈ W <;> by_cases hT : v ∈ T <;> by_cases hC : v ∈ C <;>
      simp [hH, hC, hW, hT, K, U] <;> omega

/-- The members of `H` that stay in the core that `t` reads: the honest members kept. -/
def honestKept (x : BeaconState preset .pq) (honest : Finset ValidatorIndex)
    (attestingSet : AttestingSet preset) : Finset ValidatorIndex :=
  (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))).filter
    (· ∈ attestingSet.core.data.toList.toFinset)

/-- **The quorum premise at the end of `e + 1`, with the charge read along the run.**

This is `quorum_next_epoch_band` with its charges bounded by `M` on the run itself.

The members outside `H` pay twice their rise, those of `H` outside `T` once their fall.

Those of `H` in `T` pay twice their rise. -/
theorem quorum_next_epoch_charged {checks : SignatureChecks}
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    {x t : BeaconState preset .pq} (run : Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩)
    (next : (getCurrentEpoch t).toNat = (getCurrentEpoch x).toNat + 1)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet)
    {committees : List (Array ValidatorIndex)} (honest : Finset ValidatorIndex) {N M : Nat}
    (count : (committees.flatMap Array.toList).toFinset.card ≤ N)
    (charged : 2 * riseOf (weightAt x) (weightAt t)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1) \
            honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))) +
        2 * riseOf (weightAt x) (weightAt t)
          (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) ∩
            (committees.flatMap Array.toList).toFinset) +
        fallOf (weightAt x) (weightAt t)
          (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) \
            (committees.flatMap Array.toList).toFinset) ≤ M)
    (margin : 2 * stake (weightAt x)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) +
        3 * topStake (weightAt x)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) N +
        M ≤
      3 * stake (weightAt x)
        (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)))) :
    2 * stake (fun index => balanceAt t index.toNat) attestingSet.core.data.toList.toFinset ≤
      3 * stake (fun index => balanceAt t index.toNat)
        (honest.filter (· ∈ attestingSet.core.data) \ (committees.flatMap Array.toList).toFinset)
    := by
  classical
  have epochT : getCurrentEpoch x + 1 = getCurrentEpoch t := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, UInt64.toNat_one,
      Nat.mod_eq_of_lt (next ▸ (getCurrentEpoch t).toNat_lt)]
    omega)
  have held : Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1) =
      attestingSet.core.data.toList.toFinset := by
    have same := Models.Network.Run.getAttestingSet_next (e := getCurrentEpoch t) lookahead three
      run (Nat.le_refl _) (Nat.le_refl _) next (Nat.le_trans (Nat.le_of_eq next) (Nat.le_succ _))
    unfold Models.Network.heldCore
    rw [epochT, ← same, read]
  rw [held] at margin charged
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
  have a := stake_le_add_riseOf wx wt (C \ H)
  have b := stake_le_add_riseOf wx wt (H ∩ T)
  have c := stake_le_add_fallOf wx wt (H \ T)
  have splitX := stake_sdiff_add_of_subset wx sub
  have splitT := stake_sdiff_add_of_subset wt sub
  have hX := stake_sdiff_add_inter wx H T
  have hT := stake_sdiff_add_inter wt H T
  show 2 * stake wt C ≤ 3 * stake wt (H \ T)
  omega

/-- **The quorum premise at the end of `e + 2`, with the charge read along the run.**

This is `quorum_two_epochs_band` with its six charges bounded by `M` at every split of the run.

The split state `s` reaches `t`, so the charges are those of one run, not each member's worst run.

`charge_le_dir` bounds them by direction. -/
theorem quorum_two_epochs_charged (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (three : preset.ATTESTING_SET_EPOCHS = 3) (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {x t : BeaconState preset .pq} (run : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩)
    (sized : AttestingSetsSized config x) (nodup : AttestingSetsNodup x)
    (two : (getCurrentEpoch t).toNat = (getCurrentEpoch x).toNat + 2)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet)
    {committees : List (Array ValidatorIndex)} (honest : Finset ValidatorIndex) {N C : Nat}
    {M : Nat}
    (charged : ∀ s : BeaconState preset .pq, Nonempty (Run config .bls ⟨.pq, x⟩ ⟨.pq, s⟩) →
      Nonempty (Run config .bls ⟨.pq, s⟩ ⟨.pq, t⟩) →
      (getCurrentEpoch s).toNat = (getCurrentEpoch x).toNat + 1 →
      2 * riseOf (weightAt x) (weightAt s)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1) \
            honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))) +
        fallOf (weightAt x) (weightAt s)
          (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))) +
        3 * riseOf (weightAt x) (weightAt s) (honestKept x honest attestingSet ∩
          (committees.flatMap Array.toList).toFinset) +
        fallOf (weightAt s) (weightAt t) (honestKept x honest attestingSet \
          (committees.flatMap Array.toList).toFinset) +
        2 * riseOf (weightAt s) (weightAt t)
          (attestingSet.core.data.toList.toFinset \ honestKept x honest attestingSet) +
        2 * riseOf (weightAt s) (weightAt t) (honestKept x honest attestingSet ∩
          (committees.flatMap Array.toList).toFinset) ≤ M)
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
        M ≤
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
  have charge : 2 * riseOf wx wa (C₁ \ H) + fallOf wx wa H + 3 * riseOf wx wa (K ∩ T) +
      fallOf wa wt (K \ T) + 2 * riseOf wa wt (W \ K) + 2 * riseOf wa wt (K ∩ T) ≤ M :=
    charged after ⟨toAfter⟩ ⟨post⟩ moved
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


/-! ## Each member's rise and fall over the two hops, from the ledgers -/

/-- **From PQ, a position's rise over two hops of a tail costs one window term.**

The hops run from `x` to `s` to the tail's end `t`.

Each part of the rise is a rise to the end of a run from a state of the tail.

So it is at most the position's credits, the window term and its surplus at `x` below its maximum.

The credits are those of the whole tail from `x`, also for the rise that starts at `s`. -/
theorem upOf_le {checks : SignatureChecks} {g x s t : ForkedBeaconState preset}
    -- A run leads from a genesis state through `x` and `s` to `t`.
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (pre : Run config checks x s) (rest : Run config checks s t)
    -- The state `x` is from PQ, and the increment fits the upward band.
    (pq : .pq ≤ x.fork) (bands : preset.IncrementWithinUpwardBand)
    -- The position is in the registry of `x`.
    {i : Nat} (insideX : i < x.state.validators.data.size)
    -- The replay covers the epoch of `t`.
    {high : Nat} (cover : (getCurrentEpoch t.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    (replayed : (pre.append rest).balanceEvents high = .ok events) :
    -- Then the rises of the two hops add up to at most these charges.
    (effectiveAt s i - effectiveAt x i) + (effectiveAt t i - effectiveAt s i) ≤
      StakeFall.credits i events + StakeFall.windowTerm preset + belowCapSurplusAt x i := by
  have insideS : i < s.state.validators.data.size :=
    Nat.lt_of_lt_of_le insideX (registryGrows_of_chainSteps pre.chainSteps)
  -- From `x` to the end.
  have whole := position_rise_of_belowCap genesis history .nil (pre.append rest) pq bands
    insideX cover (by rw [Run.nil_append]; exact replayed)
  -- From `s` to the end.
  have last := position_rise_of_belowCap genesis history pre rest pq bands insideS cover replayed
  -- From `x` to `s`, inside the tail's replay.
  have coverS : (getCurrentEpoch s.state).toNat ≤ high + 1 :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)) cover
  obtain ⟨inner, innerOk, -⟩ := history.balanceEvents_bounded pre genesis high
  have first := position_rise_of_belowCap genesis history .nil pre pq bands insideX coverS
    (by rw [Run.nil_append]; exact innerOk)
  have credits := credits_middle_le genesis history .nil pre rest
    (by rw [Run.nil_append]; exact replayed) innerOk i
  omega

/-- The entry condition of `position_fall_between` for position `i` on runs from `x` to `t`. -/
def FallEntry {checks : SignatureChecks} (x t : ForkedBeaconState preset) (i : Nat) : Prop :=
  ∀ {R : ForkedBeaconState preset}, Run config checks x R → Run config checks R t →
    getCurrentEpoch R.state = getCurrentEpoch t.state →
    i < R.state.validators.data.size ∧ (∀ w, R.state.validators.data[i]? = some w →
      getCurrentEpoch R.state < w.withdrawableEpoch ∧
        (w.slashed = true → getCurrentEpoch R.state < w.exitEpoch)) ∧
      R.state.RegistryWithinLimit

/-- **From PQ, a position's fall over the first hop, inside a tail's replay.**

The fall from `x` to `s` is at most its penalties and partials in the tail's replay.

It adds the window term, and its opening deficit at `x`. -/
theorem fallFirst_le {checks : SignatureChecks} {g x s t : ForkedBeaconState preset}
    -- A run leads from a genesis state through `x` and `s` to `t`.
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (pre : Run config checks x s) (rest : Run config checks s t)
    -- The state `x` is from PQ, the caps are in order, and the increment fits the upward band.
    (pq : .pq ≤ x.fork) (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    -- The position is in the registry of `x`.
    {i : Nat} (insideX : i < x.state.validators.data.size)
    -- The replay covers the epoch of `t`.
    {high : Nat} (cover : (getCurrentEpoch t.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    (replayed : (pre.append rest).balanceEvents high = .ok events)
    -- The position meets the entry condition at `s`.
    (entryS : FallEntry (config := config) (checks := checks) x s i) :
    -- Then the fall over the first hop is at most these charges.
    effectiveAt x i - effectiveAt s i ≤ StakeFall.penalties i events +
      StakeFall.partials i events + StakeFall.windowTerm preset + openingDeficitAt x i := by
  have coverS : (getCurrentEpoch s.state).toNat ≤ high + 1 :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)) cover
  obtain ⟨inner, innerOk, -⟩ := history.balanceEvents_bounded pre genesis high
  have first := position_fall_between genesis history .nil pre pq caps bands insideX coverS
    (by rw [Run.nil_append]; exact innerOk) (fun one two same => entryS one two same)
  obtain ⟨pen, par⟩ := charged_middle_le genesis history .nil pre rest
    (by rw [Run.nil_append]; exact replayed) innerOk i
  omega

/-- **From PQ, a position's fall over two hops of a tail costs one window term.**

The hops run from `x` to `s` to the tail's end `t`.

Each part of the fall is a fall from a state of the tail to the end of a run.

So it is at most the position's penalties, partials and the window term.

It adds the position's deficit at `x`.

The penalties and partials are those of the whole tail from `x`, also for the second hop. -/
theorem downOf_le {checks : SignatureChecks} {g x s t : ForkedBeaconState preset}
    -- A run leads from a genesis state through `x` and `s` to `t`.
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (pre : Run config checks x s) (rest : Run config checks s t)
    -- The state `x` is from PQ, the caps are in order, and the increment fits the upward band.
    (pq : .pq ≤ x.fork) (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    -- The position is in the registry of `x`.
    {i : Nat} (insideX : i < x.state.validators.data.size)
    -- The replay covers the epoch of `t`.
    {high : Nat} (cover : (getCurrentEpoch t.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    (replayed : (pre.append rest).balanceEvents high = .ok events)
    -- The position meets the entry condition at `s` and at `t`.
    (entryS : FallEntry (config := config) (checks := checks) x s i)
    (entryT : FallEntry (config := config) (checks := checks) x t i) :
    -- Then the falls over both hops are together at most these charges.
    (effectiveAt x i - effectiveAt s i) + (effectiveAt s i - effectiveAt t i) ≤
      StakeFall.penalties i events + StakeFall.partials i events + StakeFall.windowTerm preset +
        openingDeficitAt x i := by
  have firstHop := fallFirst_le genesis history pre rest pq caps bands insideX cover replayed entryS
  -- From `x` to the end.
  have whole := position_fall_between genesis history .nil (pre.append rest) pq caps bands insideX
    cover (by rw [Run.nil_append]; exact replayed) (fun one two same => entryT one two same)
  -- From `s` to the end.
  have last := position_fall_between genesis history pre rest pq caps bands insideX cover replayed
    (fun one two same => entryT one two same)
  omega

/-! ## The charges of a set of members, summed over one tail -/

/-- A member's rise charges besides the window term.

They are its credits and its surplus at `x` below its maximum. -/
def riseCharge (x : ForkedBeaconState preset) (events : List (BalanceEvent preset))
    (v : ValidatorIndex) : Nat :=
  StakeFall.credits v.toNat events + belowCapSurplusAt x v.toNat

/-- A member's fall charges besides the window term.

They are its penalties and partials, and its deficit at `x`. -/
def fallCharge (x : ForkedBeaconState preset) (events : List (BalanceEvent preset))
    (v : ValidatorIndex) : Nat :=
  StakeFall.penalties v.toNat events + StakeFall.partials v.toNat events +
    openingDeficitAt x v.toNat

/-- From PQ, the rises over two hops of members of `x`'s registry: a window term each, and more.

The rest is each member's `riseCharge` on the tail. -/
theorem stake_upOf_le {checks : SignatureChecks} {g : ForkedBeaconState preset}
    -- A run leads from a genesis state through `x` and `s` to `t`.
    (genesis : Genesis (config := config) (checks := checks) g) {x s t : BeaconState preset .pq}
    (history : Run config checks g ⟨.pq, x⟩) (pre : Run config checks ⟨.pq, x⟩ ⟨.pq, s⟩)
    (rest : Run config checks ⟨.pq, s⟩ ⟨.pq, t⟩)
    -- The increment is at most the upward band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The replay covers the epoch of `t`.
    {high : Nat} (cover : (getCurrentEpoch t).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    -- These are its events.
    (replayed : (pre.append rest).balanceEvents high = .ok events)
    -- The members are in the registry of `x`.
    {S : Finset ValidatorIndex} (inside : ∀ v ∈ S, v.toNat < x.validators.data.size) :
    -- Then their rises over the two hops are at most a window term each and their charges.
    stake (upOf (weightAt x) (weightAt s) (weightAt t)) S ≤
      S.card * StakeFall.windowTerm preset + ∑ v ∈ S, riseCharge ⟨.pq, x⟩ events v := by
  unfold stake
  calc ∑ v ∈ S, upOf (weightAt x) (weightAt s) (weightAt t) v
      ≤ ∑ v ∈ S, (StakeFall.windowTerm preset + riseCharge ⟨.pq, x⟩ events v) :=
        Finset.sum_le_sum fun v member => by
          have one := upOf_le genesis history pre rest (Nat.le_refl _) bands (inside v member)
            cover replayed
          show (effectiveAt (⟨.pq, s⟩ : ForkedBeaconState preset) v.toNat -
              effectiveAt (⟨.pq, x⟩ : ForkedBeaconState preset) v.toNat) +
            (effectiveAt (⟨.pq, t⟩ : ForkedBeaconState preset) v.toNat -
              effectiveAt (⟨.pq, s⟩ : ForkedBeaconState preset) v.toNat) ≤
            StakeFall.windowTerm preset + (StakeFall.credits v.toNat events +
              belowCapSurplusAt (⟨.pq, x⟩ : ForkedBeaconState preset) v.toNat)
          omega
    _ = S.card * StakeFall.windowTerm preset + ∑ v ∈ S, riseCharge ⟨.pq, x⟩ events v := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]

/-- From PQ, the rise charges of at most `K` members of `x`'s registry, over a tail by `x + 2`.

They are at most the credits `Cred` and `x`'s surplus below the maximum. -/
theorem sum_riseCharge_le {checks : SignatureChecks} {x t : BeaconState preset .pq}
    -- A run leads from `x` to `t`.
    (tail : Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩)
    -- It ends at most two epochs after `x`.
    (within : (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2)
    {events : List (BalanceEvent preset)}
    -- Its replay covers the two epochs.
    (replayed : tail.balanceEvents ((getCurrentEpoch x).toNat + 1) = .ok events)
    -- These are the honest validators.
    {K Cred : Nat} {honest : Finset ValidatorIndex}
    -- No honest validator is slashed in the last state.
    (clean : HonestUnslashed honest t)
    -- The credits of any `K` validators that exit in the last epoch or later are at most `Cred`.
    (credits : CoreCreditsWithin config checks x honest K Cred)
    -- The set has at most `K` members.
    {S : Finset ValidatorIndex} (card : S.card ≤ K)
    -- They are in the registry of `x`.
    (inside : ∀ v ∈ S, v.toNat < x.validators.data.size)
    -- They exit in the last epoch or later.
    (late : ∀ v ∈ S, ∃ w, t.validators.data[v.toNat]? = some w ∧
      (getCurrentEpoch t).toNat ≤ w.exitEpoch.toNat) :
    -- Their rises are at most the credits and the surplus below the maximum.
    ∑ v ∈ S, riseCharge ⟨.pq, x⟩ events v ≤
      Cred + belowCapSurplus (⟨.pq, x⟩ : ForkedBeaconState preset) := by
  have creditSum := credits tail replayed within clean S card late
  have surplus : ∑ v ∈ S, belowCapSurplusAt (⟨.pq, x⟩ : ForkedBeaconState preset) v.toNat ≤
      belowCapSurplus (⟨.pq, x⟩ : ForkedBeaconState preset) :=
    sum_toNat_le_range _ inside
  unfold riseCharge
  rw [Finset.sum_add_distrib]
  omega

/-- From PQ, the falls of honest members that `charge_le_dir` charges: a window term each, and more.

A member in `W` falls over both hops, one outside it over the first.

The rest is each member's `fallCharge`. -/
theorem stake_honestDownOf_le {checks : SignatureChecks} {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) {x s t : BeaconState preset .pq}
    (history : Run config checks g ⟨.pq, x⟩) (pre : Run config checks ⟨.pq, x⟩ ⟨.pq, s⟩)
    (rest : Run config checks ⟨.pq, s⟩ ⟨.pq, t⟩) (caps : CapOrder preset)
    (bands : preset.IncrementWithinUpwardBand) {high : Nat}
    (cover : (getCurrentEpoch t).toNat ≤ high + 1) {events : List (BalanceEvent preset)}
    (replayed : (pre.append rest).balanceEvents high = .ok events) (W : Finset ValidatorIndex)
    {H : Finset ValidatorIndex} (inside : ∀ v ∈ H, v.toNat < x.validators.data.size)
    (entryS : ∀ v ∈ H, FallEntry (config := config) (checks := checks) ⟨.pq, x⟩ ⟨.pq, s⟩ v.toNat)
    (entryT : ∀ v ∈ H, v ∈ W →
      FallEntry (config := config) (checks := checks) ⟨.pq, x⟩ ⟨.pq, t⟩ v.toNat) :
    stake (honestDownOf W (weightAt x) (weightAt s) (weightAt t)) H ≤
      H.card * StakeFall.windowTerm preset + ∑ v ∈ H, fallCharge ⟨.pq, x⟩ events v := by
  unfold stake
  calc ∑ v ∈ H, honestDownOf W (weightAt x) (weightAt s) (weightAt t) v
      ≤ ∑ v ∈ H, (StakeFall.windowTerm preset + fallCharge ⟨.pq, x⟩ events v) :=
        Finset.sum_le_sum fun v member => by
          have first := fallFirst_le genesis history pre rest (Nat.le_refl _) caps bands
            (inside v member) cover replayed (entryS v member)
          unfold honestDownOf
          split
          · rename_i inW
            have both := downOf_le genesis history pre rest (Nat.le_refl _) caps bands
              (inside v member) cover replayed (entryS v member) (entryT v member inW)
            show (effectiveAt (⟨.pq, x⟩ : ForkedBeaconState preset) v.toNat -
                effectiveAt (⟨.pq, s⟩ : ForkedBeaconState preset) v.toNat) +
              (effectiveAt (⟨.pq, s⟩ : ForkedBeaconState preset) v.toNat -
                effectiveAt (⟨.pq, t⟩ : ForkedBeaconState preset) v.toNat) ≤
              StakeFall.windowTerm preset + (StakeFall.penalties v.toNat events +
                StakeFall.partials v.toNat events +
                openingDeficitAt (⟨.pq, x⟩ : ForkedBeaconState preset) v.toNat)
            omega
          · show effectiveAt (⟨.pq, x⟩ : ForkedBeaconState preset) v.toNat -
                effectiveAt (⟨.pq, s⟩ : ForkedBeaconState preset) v.toNat ≤
              StakeFall.windowTerm preset + (StakeFall.penalties v.toNat events +
                StakeFall.partials v.toNat events +
                openingDeficitAt (⟨.pq, x⟩ : ForkedBeaconState preset) v.toNat)
            omega
    _ = H.card * StakeFall.windowTerm preset + ∑ v ∈ H, fallCharge ⟨.pq, x⟩ events v := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]

/-- From PQ, the fall charges of at most `K` unslashed members of `x`'s registry.

They are at most the penalties `Pen`, the partials `Par`, and the deficits of `x`. -/
theorem sum_fallCharge_le {checks : SignatureChecks} {x t : BeaconState preset .pq}
    -- A run leads from `x` to `t`.
    (tail : Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩)
    -- It ends at most two epochs after `x`.
    (within : (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2) {high : Nat}
    -- The events are those of its replay.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- Any `K` unslashed validators pay at most `Pen` in penalties.
    {K Pen Par : Nat} (penalties : PenaltiesWithin config checks x K Pen)
    -- Any `K` validators withdraw at most `Par` in part.
    (partials : PartialsWithin config checks x K Par) {S : Finset ValidatorIndex}
    -- The set has at most `K` members, all in the registry of `x`.
    (card : S.card ≤ K) (inside : ∀ v ∈ S, v.toNat < x.validators.data.size)
    -- None of them is slashed at `t`.
    (unslashed : ∀ v ∈ S, ∀ w, t.validators.data[v.toNat]? = some w → w.slashed = false) :
    -- Then their fall charges are at most this sum.
    ∑ v ∈ S, fallCharge ⟨.pq, x⟩ events v ≤
      Pen + Par + positionsDeficit (⟨.pq, x⟩ : ForkedBeaconState preset) := by
  have penaltySum := penalties tail replayed within S card inside unslashed
  have partialSum := partials tail replayed within S card
  have deficit : ∑ v ∈ S, openingDeficitAt (⟨.pq, x⟩ : ForkedBeaconState preset) v.toNat ≤
      positionsDeficit (⟨.pq, x⟩ : ForkedBeaconState preset) :=
    sum_toNat_le_range _ inside
  unfold fallCharge
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  omega

/-- One hop's rise of a set is its rise over two hops whose second hop stays. -/
theorem riseOf_le_upOf (a c : ValidatorIndex → Nat) (S : Finset ValidatorIndex) :
    riseOf a c S ≤ stake (upOf a c c) S := by
  unfold riseOf stake upOf
  exact Finset.sum_le_sum fun v _ => by omega

/-- One hop's fall of a set is at most its charged fall over two hops whose second hop stays. -/
theorem fallOf_le_honestDownOf (W : Finset ValidatorIndex) (a c : ValidatorIndex → Nat)
    (S : Finset ValidatorIndex) : fallOf a c S ≤ stake (honestDownOf W a c c) S := by
  unfold fallOf stake honestDownOf downOf
  exact Finset.sum_le_sum fun v _ => by split <;> omega

/-- With two slots an epoch, the epoch two past `x`'s does not wrap. -/
theorem epoch_add_two_toNat (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (x : BeaconState preset .pq) :
    (getCurrentEpoch x + 2).toNat = (getCurrentEpoch x).toNat + 2 := by
  rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl,
    Nat.mod_eq_of_lt (by
      have succ := getCurrentEpoch_succ_lt_farFuture twoSlots x
      have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      omega)]

/-- From PQ, at a state `s` of epoch `e + 1`, the members of `x`'s core of `e + 1`.

`s` reads that core, so each member is in `x`'s registry and meets `FallEntry` at `s`.

The core has at most `CORE_SIZE` members. -/
theorem heldCore_next_facts {checks : SignatureChecks} (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    (three : preset.ATTESTING_SET_EPOCHS = 3) (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) {x s : BeaconState preset .pq}
    (history : Run config checks g ⟨.pq, x⟩)
    (room : AnchorRegistryRoom preset x (getCurrentEpoch x + 2))
    (pre : Run config checks ⟨.pq, x⟩ ⟨.pq, s⟩)
    (nextS : (getCurrentEpoch s).toNat = (getCurrentEpoch x).toNat + 1) :
    (∀ v ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1),
      v.toNat < x.validators.data.size ∧
        FallEntry (config := config) (checks := checks) ⟨.pq, x⟩ ⟨.pq, s⟩ v.toNat) ∧
      (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)).card ≤
        config.CORE_SIZE.toNat := by
  classical
  have order := lookahead_order lookahead seedLookahead
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  have reach := history.append pre
  have epochS : getCurrentEpoch x + 1 = getCurrentEpoch s := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, UInt64.toNat_one,
      Nat.mod_eq_of_lt (nextS ▸ (getCurrentEpoch s).toNat_lt)]
    omega)
  have same := Models.Network.Run.getAttestingSet_next (e := getCurrentEpoch s) lookahead three
    pre (Nat.le_refl _) (Nat.le_refl _) nextS (by simp only; omega)
  rw [epochS]
  cases readS : getAttestingSet s (by decide) (getCurrentEpoch s) with
  | error _ =>
    have empty : Models.Network.heldCore (by decide) x (getCurrentEpoch s) = ∅ := by
      unfold Models.Network.heldCore
      have readX := same.symm.trans readS
      simp only at readX
      rw [readX]
    rw [empty]
    simp
  | ok attestingSet =>
    have held : Models.Network.heldCore (by decide) x (getCurrentEpoch s) =
        attestingSet.core.data.toList.toFinset := by
      have readX := same.symm.trans readS
      simp only at readX
      exact Models.Network.heldCore_of_ok readX
    rw [held]
    have sets : AttestingSetsWellFormed s := reach.attestingSetsWellFormed order (.of_lt early _)
    have sizedS : AttestingSetsSized config s := reach.attestingSetsSized_of_lt early
    have inHorizon : (getCurrentEpoch s).toNat ≤ (getCurrentEpoch x + 2).toNat := by
      rw [epoch_add_two_toNat twoSlots x]
      omega
    refine ⟨fun v member => ?_, card_le_coreSize sizedS readS (fun _ h => h)⟩
    have inCore : v ∈ attestingSet.core.data := by simpa using member
    exact ⟨pre.core_lt_size seedLookahead sets (by omega) readS inCore,
      fun first second sameR => core_entry genesis history seedLookahead sets room inHorizon readS
        inCore first second sameR⟩

/-- **A member of the core that `x` holds for the next epoch has not exited two epochs on.**

`x` shows it active at `e + 1`, and a run from PQ keeps the activity of that epoch. -/
theorem heldCore_exit_late {checks : SignatureChecks}
    -- An exit takes effect at least two epochs later.
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {x t : BeaconState preset .pq}
    -- The attesting sets of `x` are well formed, as a run from genesis keeps them.
    (setsX : AttestingSetsWellFormed x) (run : Run config checks ⟨.pq, x⟩ ⟨.pq, t⟩)
    -- The run from `x` ends at most two epochs later.
    (within : (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2) {v : ValidatorIndex}
    -- The validator is in the core that `x` holds for the next epoch.
    (member : v ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) :
    -- At the end of the run it has not exited before the current epoch.
    ∃ w, t.validators.data[v.toNat]? = some w ∧
      (getCurrentEpoch t).toNat ≤ w.exitEpoch.toNat := by
  unfold Models.Network.heldCore at member
  split at member
  · rename_i attestingSet read
    have listed : v ∈ attestingSet.members := by
      unfold AttestingSet.members
      exact Base.mem_mergeSort.mpr (List.mem_append_left _ (by simpa using member))
    have found := Array.getElem?_eq_getElem (setsX.inRange (by decide) _ attestingSet read v listed)
    have activeX : isActiveAt x (getCurrentEpoch x + 1) v.toNat = true :=
      isActiveAt_eq_true_iff.mpr
        ⟨_, found, setsX.active (by decide) _ attestingSet read v listed _ found⟩
    have next : (getCurrentEpoch x + 1).toNat = (getCurrentEpoch x).toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by
        have succ := getCurrentEpoch_succ_lt_farFuture twoSlots x
        have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
        omega)]
    have fixed : getCurrentEpoch x + 1 ≤ activityFixedEpoch x := by
      rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
      have := (getCurrentEpoch x + 1).toNat_lt
      omega
    have activeT : isActiveAt t (getCurrentEpoch x + 1) v.toNat = true := by
      have kept := activeKept_of_chainSteps_of_pq run.chainSteps
        (show Fork.izar ≤ Fork.pq by decide) _ fixed v.toNat
      exact kept.trans activeX
    obtain ⟨w, foundT, active⟩ := isActiveAt_eq_true_iff.mp activeT
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
    have exits := UInt64.lt_iff_toNat_lt.mp active.2
    exact ⟨w, foundT, by omega⟩
  · simp at member

/-- **The band form of the honest core quorum, from the credits of its core members only.**

This is `quorum_of_genesis_band_sums` with `CoreCreditsWithin` in place of `CreditsWithin`.

`coreCreditsWithin_card` and `coreCreditsWithin_of_reserves` give it on a run from genesis.

The deposit churn does not limit deposits to a validator that can withdraw.

`CreditsWithin` must cover those deposits, and `CoreCreditsWithin` need not.

The other terms and premises are those of `quorum_of_genesis_band_sums`. -/
theorem quorum_of_genesis_band_sums_of_coreCredits (caps : CapOrder preset)
    -- Balances at `x` are within Izar's maximum only if that is at least Electra's.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- Seeds are fixed one epoch ahead, and the ring of attesting sets holds three epochs.
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    -- An exit takes effect at least two epochs later.
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The increment is at most the upward band, and an epoch has at least two slots.
    (bands : preset.IncrementWithinUpwardBand) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config .bls g)
    {x : BeaconState preset .pq} (shared : Run config .bls g ⟨.pq, x⟩)
    -- These are the honest validators.
    (honest : Finset ValidatorIndex)
    -- The registry of `x` has room for the deposits of the next two epochs.
    (room : AnchorRegistryRoom preset x (getCurrentEpoch x + 2))
    {Cred Pen Par : Nat}
    -- Two cores' size of validators that exit in the last epoch or later gain at most `Cred`.
    (credits : CoreCreditsWithin config .bls x honest (2 * config.CORE_SIZE.toNat) Cred)
    -- A core's size of unslashed validators pays at most `Pen` in penalties.
    (penalties : PenaltiesWithin config .bls x config.CORE_SIZE.toNat Pen)
    -- A core's size of validators withdraws at most `Par` in part.
    (partials : PartialsWithin config .bls x config.CORE_SIZE.toNat Par)
    -- By the exits booked at `x`, the honest core members are active two epochs later.
    (active : ∀ v ∈ honest.filter
      (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)),
      isActiveAt x (getCurrentEpoch x + 2) v.toNat = true)
    -- At `x` they hold two thirds of the core and a margin for what changes in the two epochs.
    (margin : 2 * stake (weightAt x)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) +
        2 * ((x.coreEntryBalance (by decide)).toNat +
          Models.Network.coreEntryChurnCap config preset) +
        3 * topStake (weightAt x) (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))
          ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
            (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat) +
        (StakeFall.windowTerm preset *
            (2 * ((Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1) \
                honest.filter (· ∈ Models.Network.heldCore (by decide) x
                  (getCurrentEpoch x + 1))).card + config.CORE_SIZE.toNat) +
              (honest.filter (· ∈ Models.Network.heldCore (by decide) x
                (getCurrentEpoch x + 1))).card +
              3 * ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
                (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat)) +
          3 * (Cred + belowCapSurplus (⟨.pq, x⟩ : ForkedBeaconState preset)) +
          (Pen + Par + positionsDeficit (⟨.pq, x⟩ : ForkedBeaconState preset))) ≤
      3 * stake (weightAt x)
        (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)))) :
    -- Then take a run from `x` to one of the two next epochs that slashes none of them.
    --
    -- The honest members outside the last committees hold two thirds of the core there.
    ∀ (t : BeaconState preset .pq) (_ : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      (getCurrentEpoch x).toNat < (getCurrentEpoch t).toNat →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      -- No honest validator is slashed in the state that reads the core.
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
  intro t run after within unslashed attestingSet read committees committeesOk
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  have order := lookahead_order lookahead seedLookahead
  have sized : AttestingSetsSized config x := shared.attestingSetsSized_of_lt early
  have count := count_of_run sized t ⟨run⟩ committees committeesOk
  have reach := shared.append run
  have setsT : AttestingSetsWellFormed t := reach.attestingSetsWellFormed order (.of_lt early _)
  have sizedT : AttestingSetsSized config t := reach.attestingSetsSized_of_lt early
  have setsX : AttestingSetsWellFormed x := shared.attestingSetsWellFormed order (.of_lt early _)
  have horizonT : (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x + 2).toNat := by
    rw [epoch_add_two_toNat twoSlots x]
    exact within
  set N := (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
    (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat
  set C₁ := Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)
  set W := attestingSet.core.data.toList.toFinset
  set T := (committees.flatMap Array.toList).toFinset
  set H := honest.filter (· ∈ C₁) with hH
  set w := StakeFall.windowTerm preset
  set Xr := Cred + belowCapSurplus (⟨.pq, x⟩ : ForkedBeaconState preset)
  set Xf := Pen + Par + positionsDeficit (⟨.pq, x⟩ : ForkedBeaconState preset)
  have hSub : H ⊆ C₁ := fun _ h => (Finset.mem_filter.mp h).2
  -- The members of the core `t` reads.
  have inW : ∀ v ∈ W, v ∈ attestingSet.core.data := fun v member => by simpa [W] using member
  have insideW : ∀ v ∈ W, v.toNat < x.validators.data.size := fun v member =>
    run.core_lt_size seedLookahead setsT within read (inW v member)
  have entryW : ∀ v ∈ W, FallEntry (config := config) (checks := .bls) ⟨.pq, x⟩ ⟨.pq, t⟩ v.toNat :=
    fun v member {_} first second sameR => core_entry genesis shared seedLookahead setsT room
      horizonT read (inW v member) first second sameR
  have cardW : W.card ≤ config.CORE_SIZE.toNat := card_le_coreSize sizedT read (fun _ h => h)
  have cardHT : (H ∩ T).card ≤ N := (Finset.card_le_card Finset.inter_subset_right).trans count
  have unslashedH : ∀ v ∈ H, ∀ w', t.validators.data[v.toNat]? = some w' → w'.slashed = false :=
    fun v member => unslashed v (Finset.mem_filter.mp member).1
  have disjointUp : ∀ S : Finset ValidatorIndex, (∀ v ∈ S, v ∉ H) → Disjoint S (H ∩ T) :=
    fun S out => Finset.disjoint_left.mpr fun v inS both => out v inS (Finset.mem_inter.mp both).1
  by_cases next : (getCurrentEpoch t).toNat = (getCurrentEpoch x).toNat + 1
  · -- The `e + 1` case: one hop, read on the run itself.
    have epochT : getCurrentEpoch x + 1 = getCurrentEpoch t := UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_add, UInt64.toNat_one,
        Nat.mod_eq_of_lt (next ▸ (getCurrentEpoch t).toNat_lt)]
      omega)
    have held : C₁ = W := by
      have same := Models.Network.Run.getAttestingSet_next (e := getCurrentEpoch t) lookahead
        three run (Nat.le_refl _) (Nat.le_refl _) next (by simp only; omega)
      simp only at same
      show Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1) = W
      rw [epochT]
      exact Models.Network.heldCore_of_ok (same.symm.trans read)
    obtain ⟨events, replayed, -⟩ :=
      shared.balanceEvents_bounded (run.append .nil) genesis ((getCurrentEpoch x).toNat + 1)
    have cover : (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 1 + 1 := by omega
    have insideC : ∀ v ∈ C₁, v.toNat < x.validators.data.size := fun v member =>
      insideW v (held ▸ member)
    have upA := stake_upOf_le genesis shared run .nil bands cover replayed
      (S := C₁ \ H) fun v member => insideC v (Finset.mem_sdiff.mp member).1
    have upB := stake_upOf_le genesis shared run .nil bands cover replayed
      (S := H ∩ T) fun v member => insideC v (hSub (Finset.mem_inter.mp member).1)
    have down := stake_honestDownOf_le genesis shared run .nil caps bands cover replayed C₁
      (H := H) (fun v member => insideC v (hSub member))
      (fun v member => entryW v (held ▸ hSub member))
      (fun v member _ => entryW v (held ▸ hSub member))
    have union := Finset.sum_union
      (disjointUp (C₁ \ H) fun v member => (Finset.mem_sdiff.mp member).2)
      (f := riseCharge ⟨.pq, x⟩ events)
    have riseSum := sum_riseCharge_le (run.append .nil) within replayed unslashed credits
      (S := (C₁ \ H) ∪ (H ∩ T))
      ((Finset.card_le_card (Finset.union_subset Finset.sdiff_subset
        (Finset.inter_subset_left.trans hSub))).trans
        (by rw [held]; omega))
      (fun v member => by
        rcases Finset.mem_union.mp member with one | two
        · exact insideC v (Finset.mem_sdiff.mp one).1
        · exact insideC v (hSub (Finset.mem_inter.mp two).1))
      fun v member => heldCore_exit_late seedLookahead twoSlots setsX run within (by
        rcases Finset.mem_union.mp member with one | two
        · exact (Finset.mem_sdiff.mp one).1
        · exact hSub (Finset.mem_inter.mp two).1)
    have fallSum := sum_fallCharge_le (run.append .nil) within replayed penalties partials (S := H)
      ((Finset.card_le_card hSub).trans (by rw [held]; exact cardW))
      (fun v member => insideC v (hSub member)) unslashedH
    have ew : StakeFall.windowTerm preset = w := rfl
    have eXr : Cred + belowCapSurplus (⟨.pq, x⟩ : ForkedBeaconState preset) = Xr := rfl
    have eXf : Pen + Par + positionsDeficit (⟨.pq, x⟩ : ForkedBeaconState preset) = Xf := rfl
    rw [ew] at upA upB down
    rw [eXr] at riseSum
    rw [eXf] at fallSum
    have r1 := riseOf_le_upOf (weightAt x) (weightAt t) (C₁ \ H)
    have r2 := riseOf_le_upOf (weightAt x) (weightAt t) (H ∩ T)
    have f1 := (fallOf_le_honestDownOf C₁ (weightAt x) (weightAt t) (H \ T)).trans
      (stake_mono (w := honestDownOf C₁ (weightAt x) (weightAt t) (weightAt t))
        Finset.sdiff_subset)
    have bandEq : w * (2 * ((C₁ \ H).card + config.CORE_SIZE.toNat) + H.card + 3 * N) =
        2 * ((C₁ \ H).card * w) + 2 * (config.CORE_SIZE.toNat * w) + H.card * w +
          3 * (N * w) := by ring
    have bandHT : (H ∩ T).card * w ≤ N * w := Nat.mul_le_mul_right _ cardHT
    have chargedNext : 2 * riseOf (weightAt x) (weightAt t) (C₁ \ H) +
        2 * riseOf (weightAt x) (weightAt t) (H ∩ T) + fallOf (weightAt x) (weightAt t) (H \ T) ≤
        w * (2 * ((C₁ \ H).card + config.CORE_SIZE.toNat) + H.card + 3 * N) + 3 * Xr + Xf := by
      omega
    exact quorum_next_epoch_charged lookahead three run next read honest count chargedNext
      (by show 2 * stake (weightAt x) C₁ + 3 * topStake (weightAt x) C₁ N + _ ≤
            3 * stake (weightAt x) H
          omega)
  · -- The `e + 2` case: two hops, split at the update.
    have two : (getCurrentEpoch t).toNat = (getCurrentEpoch x).toNat + 2 := by omega
    have cardC₁W : C₁.card ≤ config.CORE_SIZE.toNat := by
      obtain ⟨mid, update, aft, input, -, -, -, -, moved, ⟨toAfter⟩, -, -⟩ :=
        Run.core_two_epochs lookahead three (Nat.le_refl _) run sized
          (shared.attestingSetsNodup_of_lt early) two
      exact (heldCore_next_facts lookahead three seedLookahead twoSlots genesis shared room toAfter
        moved).2
    refine quorum_two_epochs_charged lookahead three seedLookahead run sized
      (shared.attestingSetsNodup_of_lt early) two read honest
      (M := w * (2 * ((C₁ \ H).card + config.CORE_SIZE.toNat) + H.card + 3 * N) + 3 * Xr + Xf)
      ?_ count
      (fun mid update input updateEpoch limit computed =>
        Models.Network.runCoreChurnWithin_of_run caps (Nat.le_refl _) genesis (fun _ => raised)
          shared update (input.within (Nat.le_refl _) updateEpoch) limit computed)
      active margin
    intro s ⟨pre⟩ ⟨rest⟩ nextS
    obtain ⟨factsC, -⟩ := heldCore_next_facts lookahead three seedLookahead twoSlots genesis shared
      room pre nextS
    obtain ⟨events, replayed, -⟩ :=
      shared.balanceEvents_bounded (pre.append rest) genesis ((getCurrentEpoch x).toNat + 1)
    have cover : (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 1 + 1 := by omega
    have insideU : ∀ v ∈ C₁ ∪ W, v.toNat < x.validators.data.size := fun v member => by
      rcases Finset.mem_union.mp member with one | two
      · exact (factsC v one).1
      · exact insideW v two
    have dir := charge_le_dir (wx := weightAt x) (wa := weightAt s) (wt := weightAt t) (W := W)
      (T := T) hSub
    have upA := stake_upOf_le genesis shared pre rest bands cover replayed
      (S := (C₁ ∪ W) \ H) fun v member => insideU v (Finset.mem_sdiff.mp member).1
    have upB := stake_upOf_le genesis shared pre rest bands cover replayed
      (S := H ∩ T) fun v member => insideU v (Finset.mem_union_left _ (hSub
        (Finset.mem_inter.mp member).1))
    have down := stake_honestDownOf_le genesis shared pre rest caps bands cover replayed W (H := H)
      (fun v member => (factsC v (hSub member)).1) (fun v member => (factsC v (hSub member)).2)
      (fun v _ inW' => entryW v inW')
    have union := Finset.sum_union
      (disjointUp ((C₁ ∪ W) \ H) fun v member => (Finset.mem_sdiff.mp member).2)
      (f := riseCharge ⟨.pq, x⟩ events)
    have cardU : (C₁ ∪ W).card ≤ 2 * config.CORE_SIZE.toNat :=
      (Finset.card_union_le _ _).trans (by omega)
    have riseSum := sum_riseCharge_le (pre.append rest) within replayed
      unslashed credits (S := ((C₁ ∪ W) \ H) ∪ (H ∩ T))
      ((Finset.card_le_card (Finset.union_subset Finset.sdiff_subset
        (Finset.inter_subset_left.trans (hSub.trans Finset.subset_union_left)))).trans cardU)
      (fun v member => by
        rcases Finset.mem_union.mp member with one | two
        · exact insideU v (Finset.mem_sdiff.mp one).1
        · exact insideU v (Finset.mem_union_left _ (hSub (Finset.mem_inter.mp two).1)))
      fun v member => by
        have inU : v ∈ C₁ ∪ W := by
          rcases Finset.mem_union.mp member with one | two
          · exact (Finset.mem_sdiff.mp one).1
          · exact Finset.mem_union_left _ (hSub (Finset.mem_inter.mp two).1)
        rcases Finset.mem_union.mp inU with one | two
        · exact heldCore_exit_late seedLookahead twoSlots setsX (pre.append rest) within one
        · exact core_exit_late setsT read (inW v two)
    have fallSum := sum_fallCharge_le (pre.append rest) within replayed penalties partials (S := H)
      ((Finset.card_le_card hSub).trans cardC₁W) (fun v member => (factsC v (hSub member)).1)
      unslashedH
    have ew : StakeFall.windowTerm preset = w := rfl
    have eXr : Cred + belowCapSurplus (⟨.pq, x⟩ : ForkedBeaconState preset) = Xr := rfl
    have eXf : Pen + Par + positionsDeficit (⟨.pq, x⟩ : ForkedBeaconState preset) = Xf := rfl
    rw [ew] at upA upB down
    rw [eXr] at riseSum
    rw [eXf] at fallSum
    -- The outsiders are the old core's and the members the update admits.
    have cardA : ((C₁ ∪ W) \ H).card ≤ (C₁ \ H).card + config.CORE_SIZE.toNat := by
      have cover' : (C₁ ∪ W) \ H ⊆ (C₁ \ H) ∪ W := by
        intro v member
        simp only [Finset.mem_sdiff, Finset.mem_union] at member ⊢
        tauto
      exact (Finset.card_le_card cover').trans ((Finset.card_union_le _ _).trans (by omega))
    have bandA : ((C₁ ∪ W) \ H).card * w ≤ ((C₁ \ H).card + config.CORE_SIZE.toNat) * w :=
      Nat.mul_le_mul_right _ cardA
    have bandHT : (H ∩ T).card * w ≤ N * w := Nat.mul_le_mul_right _ cardHT
    have bandEq : w * (2 * ((C₁ \ H).card + config.CORE_SIZE.toNat) + H.card + 3 * N) =
        2 * (((C₁ \ H).card + config.CORE_SIZE.toNat) * w) + H.card * w + 3 * (N * w) := by ring
    exact dir.trans (by omega)

/-- **The band form of the honest core quorum, from the first state of an epoch.**

This is `quorum_of_genesis_band_sums_of_coreCredits` for the state `x` right after a slot step.

That step enters the epoch of `x`, and no block of the slot is applied yet.

The step has just updated each effective balance, so it lies within its hysteresis bands.

So no validator below its maximum has a surplus, and none has a deficit.

The margin has no term for either, whatever the balances of validators at their maximum. -/
theorem quorum_of_genesis_band_sums_of_coreCredits_of_epochStart (caps : CapOrder preset)
    -- Balances at `x` are within Izar's maximum only if that is at least Electra's.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- Seeds are fixed one epoch ahead, and the ring of attesting sets holds three epochs.
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    -- An exit takes effect at least two epochs later.
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The increment is at most the upward band, and an epoch has at least two slots.
    (bands : preset.IncrementWithinUpwardBand) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config .bls g)
    -- A run from it reaches `x`, and its last step is the slot step into the epoch of `x`.
    {m : ForkedBeaconState preset} (before : Run config .bls g m) {x : BeaconState preset .pq}
    -- That step takes `m` to `x`.
    (entry : advanceSlotAcross config .bls m = .ok ⟨.pq, x⟩)
    -- The slot of `x` is the first of its epoch.
    (first : x.slot % preset.SLOTS_PER_EPOCH = 0)
    -- The activation balance is within the maximum before Electra, for an upgrade in that step.
    (activation : ActivationWithinMaxEffective preset)
    -- These are the honest validators.
    (honest : Finset ValidatorIndex)
    -- The registry of `x` has room for the deposits of the next two epochs.
    (room : AnchorRegistryRoom preset x (getCurrentEpoch x + 2))
    {Cred Pen Par : Nat}
    -- Two cores' size of validators that exit in the last epoch or later gain at most `Cred`.
    (credits : CoreCreditsWithin config .bls x honest (2 * config.CORE_SIZE.toNat) Cred)
    -- A core's size of unslashed validators pays at most `Pen` in penalties.
    (penalties : PenaltiesWithin config .bls x config.CORE_SIZE.toNat Pen)
    -- A core's size of validators withdraws at most `Par` in part.
    (partials : PartialsWithin config .bls x config.CORE_SIZE.toNat Par)
    -- By the exits booked at `x`, the honest core members are active two epochs later.
    (active : ∀ v ∈ honest.filter
      (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)),
      isActiveAt x (getCurrentEpoch x + 2) v.toNat = true)
    -- At `x` they hold two thirds of the core and a margin for what changes in the two epochs.
    (margin : 2 * stake (weightAt x)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) +
        2 * ((x.coreEntryBalance (by decide)).toNat +
          Models.Network.coreEntryChurnCap config preset) +
        3 * topStake (weightAt x) (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))
          ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
            (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat) +
        (StakeFall.windowTerm preset *
            (2 * ((Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1) \
                honest.filter (· ∈ Models.Network.heldCore (by decide) x
                  (getCurrentEpoch x + 1))).card + config.CORE_SIZE.toNat) +
              (honest.filter (· ∈ Models.Network.heldCore (by decide) x
                (getCurrentEpoch x + 1))).card +
              3 * ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
                (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat)) +
          3 * Cred + (Pen + Par)) ≤
      3 * stake (weightAt x)
        (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)))) :
    -- Then take a run from `x` to one of the two next epochs that slashes none of them.
    --
    -- The honest members outside the last committees hold two thirds of the core there.
    ∀ (t : BeaconState preset .pq) (_ : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      (getCurrentEpoch x).toNat < (getCurrentEpoch t).toNat →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      -- No honest validator is slashed in the state that reads the core.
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
  have shared := before.snoc (.slot entry)
  have held : Hysteresis x :=
    hysteresis_of_run_slot genesis bands caps activation before entry first
  have matched : BalancesMatch x := (shared.invariant genesis.invariant).balancesMatch
  refine quorum_of_genesis_band_sums_of_coreCredits caps raised lookahead three seedLookahead bands
    twoSlots genesis shared honest room credits penalties partials active ?_
  -- The two opening terms are zero.
  rw [belowCapSurplus_eq_zero_of_hysteresis (x := ⟨.pq, x⟩) held matched,
    positionsDeficit_eq_zero_of_hysteresis (x := ⟨.pq, x⟩) held matched, Nat.add_zero,
    Nat.add_zero]
  exact margin

/-- **The honest core quorum of `plausible_liveness_pq`, band form, from the window sums.**

This is `quorum_of_genesis_band` with its movement read along the run, by direction.

Each member's movement is charged once, at its coefficient in the quorum, with one window term.

The members outside the honest set `H` pay twice their rise, those of `H` once their fall.

Those of `H` in the last slot's committees pay three times their rise besides.

The window term is charged `2·(|C₁ \ H| + CORE_SIZE) + |H| + 3·N` times.

Terms that tasks 459 and 457 bound only over a tail are charged once per tail, not per member.

So `Cred + belowCapSurplus x` is charged three times.

`Pen + Par + positionsDeficit x` is charged once.

The coefficient 3 is the rise of an honest member in the committees.

`Cred` and `Par` are premises, not produced by task 494.

The honest members are unslashed at the state that reads the core.

`x` has the registry room to `e + 2`.

The honest members of `C₁` are active at `e + 2` (`active`).

`quorum_of_genesis_band` and `quorum_of_genesis_top` stay as they are. -/
theorem quorum_of_genesis_band_sums (caps : CapOrder preset)
    -- Balances at `x` are within Izar's maximum only if that is at least Electra's.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- Seeds are fixed one epoch ahead, and the ring of attesting sets holds three epochs.
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    -- An exit takes effect at least two epochs later.
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The increment is at most the upward band, and an epoch has at least two slots.
    (bands : preset.IncrementWithinUpwardBand) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    {g : ForkedBeaconState preset} (genesis : Genesis config .bls g)
    {x : BeaconState preset .pq} (shared : Run config .bls g ⟨.pq, x⟩)
    -- These are the honest validators.
    (honest : Finset ValidatorIndex)
    -- The registry of `x` has room for the deposits of the next two epochs.
    (room : AnchorRegistryRoom preset x (getCurrentEpoch x + 2))
    {Cred Pen Par : Nat}
    -- Any two cores' size of validators gain at most `Cred`.
    (credits : CreditsWithin config .bls x honest (2 * config.CORE_SIZE.toNat) Cred)
    -- A core's size of unslashed validators pays at most `Pen` in penalties.
    (penalties : PenaltiesWithin config .bls x config.CORE_SIZE.toNat Pen)
    -- A core's size of validators withdraws at most `Par` in part.
    (partials : PartialsWithin config .bls x config.CORE_SIZE.toNat Par)
    -- By the exits booked at `x`, the honest core members are active two epochs later.
    (active : ∀ v ∈ honest.filter
      (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)),
      isActiveAt x (getCurrentEpoch x + 2) v.toNat = true)
    -- At `x` they hold two thirds of the core and a margin for what changes in the two epochs.
    (margin : 2 * stake (weightAt x)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) +
        2 * ((x.coreEntryBalance (by decide)).toNat +
          Models.Network.coreEntryChurnCap config preset) +
        3 * topStake (weightAt x) (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))
          ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
            (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat) +
        (StakeFall.windowTerm preset *
            (2 * ((Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1) \
                honest.filter (· ∈ Models.Network.heldCore (by decide) x
                  (getCurrentEpoch x + 1))).card + config.CORE_SIZE.toNat) +
              (honest.filter (· ∈ Models.Network.heldCore (by decide) x
                (getCurrentEpoch x + 1))).card +
              3 * ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
                (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat)) +
          3 * (Cred + belowCapSurplus (⟨.pq, x⟩ : ForkedBeaconState preset)) +
          (Pen + Par + positionsDeficit (⟨.pq, x⟩ : ForkedBeaconState preset))) ≤
      3 * stake (weightAt x)
        (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)))) :
    -- Then take a run from `x` to one of the two next epochs that slashes none of them.
    --
    -- The honest members outside the last committees hold two thirds of the core there.
    ∀ (t : BeaconState preset .pq) (_ : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩),
      (getCurrentEpoch x).toNat < (getCurrentEpoch t).toNat →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      -- No honest validator is slashed in the state that reads the core.
      HonestUnslashed honest t →
      ∀ (attestingSet : AttestingSet preset),
        getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet →
      ∀ committees : List (Array ValidatorIndex), (List.range
          (getCommitteeCountPerSlot t (getCurrentEpoch t)).toNat).mapM
        (fun position => getBeaconCommittee t t.slot position.toUInt64) = .ok committees →
      2 * stake (fun index => balanceAt t index.toNat) attestingSet.core.data.toList.toFinset ≤
        3 * stake (fun index => balanceAt t index.toNat)
          (honest.filter (· ∈ attestingSet.core.data) \
            (committees.flatMap Array.toList).toFinset) :=
  quorum_of_genesis_band_sums_of_coreCredits caps raised lookahead three seedLookahead bands
    twoSlots genesis shared honest room credits.core penalties partials active margin

end EthLib.Consensus
