module

public import EthLib.Consensus.Proofs.HonestCoreQuorumBand
public import EthLib.Consensus.Proofs.HonestCoreQuorumRiseFall

/-!
# The band form of the honest core quorum, read along the run

This is pq-orbit-swarm task 497.

`quorum_of_genesis_band` bounds each member's movement by `d v`, fixed before the run.

So `d v` must cover each member's worst run, and the margin adds those worst cases.

A term bounded only over a whole tail is then charged in full to every member.

These are the proposer credits, the whistleblower shares, the orbit uplift and the credits.

Its `natDist` also charges the falls of the members outside `H`, which the quorum does not need.

This module charges the quorum's movement along the run itself, by direction.

A member outside `H` pays twice its rise, a member of `H` once its fall.

A member of `H` in the last slot's committees pays at most three times its rise besides.

- `upOf`, `downOf`: a member's rise and fall over two hops.
- `charge_le_dir`: the six charges of the `e + 2` margin, in `upOf` and `downOf`.
- `quorum_next_epoch_charged`, `quorum_two_epochs_charged`: the two cases with the charge bounded.
- `upOf_le`, `fallFirst_le`, `downOf_le`: a member's rise and fall over the two hops of a tail.
  Each costs one window term, read from task 381's ledgers through task 457's position bounds.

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
          (Models.Network.heldCore (by decide) x (getCurrentEpoch t) \
            honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch t))) +
        2 * riseOf (weightAt x) (weightAt t)
          (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch t)) ∩
            (committees.flatMap Array.toList).toFinset) +
        fallOf (weightAt x) (weightAt t)
          (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch t)) \
            (committees.flatMap Array.toList).toFinset) ≤ M)
    (margin : 2 * stake (weightAt x) (Models.Network.heldCore (by decide) x (getCurrentEpoch t)) +
        3 * topStake (weightAt x) (Models.Network.heldCore (by decide) x (getCurrentEpoch t)) N +
        M ≤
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

So it is at most the position's credits, the window term, its surplus at `x` and its excess. -/
theorem upOf_le {checks : SignatureChecks} {g x s t : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (pre : Run config checks x s) (rest : Run config checks s t)
    (pq : .pq ≤ x.fork) (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    {i : Nat} (insideX : i < x.state.validators.data.size)
    {high : Nat} (cover : (getCurrentEpoch t.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    (replayed : (pre.append rest).balanceEvents high = .ok events) :
    (effectiveAt s i - effectiveAt x i) + (effectiveAt t i - effectiveAt s i) ≤
      StakeFall.credits i events + StakeFall.windowTerm preset + openingSurplusAt x i +
        conversionExcess i (pre.append rest) := by
  have insideS : i < s.state.validators.data.size :=
    Nat.lt_of_lt_of_le insideX (registryGrows_of_chainSteps pre.chainSteps)
  -- From `x` to the end.
  have whole := position_rise_converted genesis history .nil (pre.append rest) pq caps bands
    insideX cover (by rw [Run.nil_append]; exact replayed)
  rw [Run.nil_append] at whole
  -- From `s` to the end.
  have last := position_rise_converted genesis history pre rest pq caps bands insideS cover replayed
  -- From `x` to `s`, inside the tail's replay.
  have coverS : (getCurrentEpoch s.state).toNat ≤ high + 1 :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)) cover
  obtain ⟨inner, innerOk, -⟩ := history.balanceEvents_bounded pre genesis high
  have first := position_rise_converted genesis history .nil pre pq caps bands insideX coverS
    (by rw [Run.nil_append]; exact innerOk)
  rw [Run.nil_append] at first
  have credits := credits_middle_le genesis history .nil pre rest
    (by rw [Run.nil_append]; exact replayed) innerOk i
  have excess := conversionExcess_append i pre rest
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

It adds the window term and its opening deficit at `x`. -/
theorem fallFirst_le {checks : SignatureChecks} {g x s t : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (pre : Run config checks x s) (rest : Run config checks s t)
    (pq : .pq ≤ x.fork) (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    {i : Nat} (insideX : i < x.state.validators.data.size)
    {high : Nat} (cover : (getCurrentEpoch t.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    (replayed : (pre.append rest).balanceEvents high = .ok events)
    (entryS : FallEntry (config := config) (checks := checks) x s i) :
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

So it is at most the position's penalties, partials, the window term and its deficit at `x`. -/
theorem downOf_le {checks : SignatureChecks} {g x s t : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g x) (pre : Run config checks x s) (rest : Run config checks s t)
    (pq : .pq ≤ x.fork) (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    {i : Nat} (insideX : i < x.state.validators.data.size)
    {high : Nat} (cover : (getCurrentEpoch t.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    (replayed : (pre.append rest).balanceEvents high = .ok events)
    (entryS : FallEntry (config := config) (checks := checks) x s i)
    (entryT : FallEntry (config := config) (checks := checks) x t i) :
    (effectiveAt x i - effectiveAt s i) + (effectiveAt s i - effectiveAt t i) ≤
      StakeFall.penalties i events + StakeFall.partials i events + StakeFall.windowTerm preset +
        openingDeficitAt x i := by
  have insideS : i < s.state.validators.data.size :=
    Nat.lt_of_lt_of_le insideX (registryGrows_of_chainSteps pre.chainSteps)
  have firstHop := fallFirst_le genesis history pre rest pq caps bands insideX cover replayed entryS
  -- From `x` to the end.
  have whole := position_fall_between genesis history .nil (pre.append rest) pq caps bands insideX
    cover (by rw [Run.nil_append]; exact replayed) (fun one two same => entryT one two same)
  -- From `s` to the end.
  have last := position_fall_between genesis history pre rest pq caps bands insideS cover replayed
    (fun one two same => entryT one two same)
  omega

end EthLib.Consensus
