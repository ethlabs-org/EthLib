module

public import EthLib.Consensus.Proofs.CoreRankedUpdate

/-!
# Proofs: the order of a ranked core update

`compute_core_indices_and_update_churn` (pq-orbit 5f07d0fe8) ranks the retained core.

It ranks the non-exiting candidates with it, and its target is the first `CORE_SIZE` of them.

In a ranked update, no target incumbent is displaced.

Every admitted entrant ranks before every displaced member.

So the new core weighs at least the retained core, in the update's input state.

When every entrant is admitted, the new core is the target.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- The retained core of `compute_core_indices_and_update_churn`.

It is the previous core's members that are active at the epoch, without repeats. -/
def coreRetained (state : BeaconState preset fork) (pq : .pq ≤ fork) (epoch : Epoch) :
    Except AccessorError (List ValidatorIndex) := do
  let previous := (← getAttestingSet state pq (← liftArith (subChecked epoch 1))).core
  let active ← previous.data.toList.filterMapM fun index => do
    return if isActiveValidator (← getValidator state index) epoch then some index else none
  return active.eraseDups

/-- The target of `compute_core_indices_and_update_churn`.

It is the first `CORE_SIZE`, by rank, of the retained core and the non-exiting candidates. -/
def coreTarget (config : Config) (state : BeaconState preset fork) (pq : .pq ≤ fork)
    (epoch : Epoch) (candidates : List ValidatorIndex) :
    Except AccessorError (List ValidatorIndex) := do
  let core ← coreRetained state pq epoch
  let nonExiting ← candidates.filterMapM fun index => do
    return if (← getValidator state index).exitEpoch == FAR_FUTURE_EPOCH then some index else none
  let eligible := core ++ nonExiting.filter (!core.contains ·)
  return (← sortByCoreRank state epoch eligible).take config.CORE_SIZE.toNat

/-- A ranked update unfolded: the retained core and the target, with the walk between them. -/
private theorem ranked_view {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {candidates core retained target : List ValidatorIndex}
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates)
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core))
    (retainedOk : coreRetained state pq epoch = .ok retained)
    (targetOk : coreTarget config state pq epoch candidates = .ok target)
    (ranked : inInactivityLeak state = .ok false ∨ retained = []) :
    ∃ (sorted staying staying' displaced admitted : List ValidatorIndex),
      retained.Nodup ∧ sorted.Nodup ∧
      sorted.Pairwise (RankLt (readRank state epoch)) ∧
      (∀ x ∈ sorted, getCoreRank state epoch x = .ok (readRank state epoch x)) ∧
      (∀ x ∈ retained, x ∈ sorted) ∧
      (∀ x ∈ sorted, x ∈ retained ∨ x ∈ candidates ∧ ∃ validator,
        state.validators.data[x.toNat]? = some validator ∧
          validator.exitEpoch = FAR_FUTURE_EPOCH) ∧
      target = sorted.take config.CORE_SIZE.toNat ∧
      staying.Perm retained ∧ staying.Pairwise (RankLt (readRank state epoch)) ∧
      staying = staying' ++ displaced ∧
      admitted <+: target.filter (!retained.contains ·) ∧
      displaced.length ≤ admitted.length ∧
      staying'.length + admitted.length ≤ max config.CORE_SIZE.toNat staying.length ∧
      (∀ d ∈ staying, d ∉ staying' → d ∉ target) ∧
      core.Perm (staying' ++ admitted) := by
  obtain ⟨candidatesNodup, -⟩ := getAttestingCandidates_spec candidatesOk
  unfold computeCoreIndicesFrom at computed
  obtain ⟨previousEpoch, previousEpochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨previousSet, previousOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨active, activeOk, computed⟩ := bind_ok_iff.mp computed
  -- The retained core is the update's.
  have retainedEq : retained = active.eraseDups := by
    have own : coreRetained state pq epoch = .ok active.eraseDups := by
      unfold coreRetained
      rw [previousEpochOk, ok_bind, previousOk, ok_bind]
      dsimp only
      rw [activeOk, ok_bind]
      rfl
    exact Except.ok.inj (retainedOk.symm.trans own)
  subst retainedEq
  set kept := active.eraseDups with keptEq
  obtain ⟨leak, leakOk, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · rename_i bank
    exfalso
    have reason : leak = true ∧ kept ≠ [] := by simpa [List.isEmpty_iff] using bank
    rcases ranked with notLeak | empty
    · rw [notLeak] at leakOk
      exact absurd (Except.ok.inj leakOk) (by rw [reason.1]; decide)
    · exact reason.2 empty
  obtain ⟨churn, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨budget, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨nonExiting, nonExitingOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨sorted, sortedOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨staying, stayingOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨staying', admitted, left⟩, walkOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ranked', rankedOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
  obtain ⟨-, rfl⟩ := computed
  -- The target is the update's.
  have targetEq : target = sorted.take config.CORE_SIZE.toNat := by
    have own : coreTarget config state pq epoch candidates =
        .ok (sorted.take config.CORE_SIZE.toNat) := by
      unfold coreTarget
      rw [retainedOk, ok_bind, nonExitingOk, ok_bind]
      dsimp only
      rw [sortedOk, ok_bind]
      rfl
    exact Except.ok.inj (targetOk.symm.trans own)
  subst targetEq
  have nonExitingSub := nonExiting_sublist nonExitingOk
  set eligible := kept ++ nonExiting.filter (!kept.contains ·) with eligibleEq
  have eligibleNodup : eligible.Nodup := by
    refine List.nodup_append.mpr ⟨nodup_eraseDups _,
      (candidatesNodup.sublist nonExitingSub).filter _, ?_⟩
    intro a inKept' b inRest same
    subst same
    have := (List.mem_filter.mp inRest).2
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
    simp [inKept'] at this
  have sortedPerm := sortByCoreRank_perm sortedOk
  have sortedOrder := sortByCoreRank_pairwise eligibleNodup sortedOk
  have stayingPerm := sortByCoreRank_perm stayingOk
  have stayingOrder := sortByCoreRank_pairwise (nodup_eraseDups _) stayingOk
  have keptInSorted : ∀ x ∈ kept, x ∈ sorted := fun x member =>
    sortedPerm.mem_iff.mpr (List.mem_append_left _ member)
  set target := sorted.take config.CORE_SIZE.toNat with targetDef
  set entrants := target.filter (!kept.contains ·) with entrantsEq
  -- The staying validators in the target come first.
  have topFirst : staying.Pairwise (fun a b => b ∈ target → a ∈ target) :=
    stayingOrder.imp_of_mem fun {a b} aMember _ before inTarget =>
      mem_take_of_rankLt sortedOrder inTarget (keptInSorted a (stayingPerm.mem_iff.mp aMember))
        before
  have sortedNodup : sorted.Nodup := sortedPerm.nodup_iff.mpr eligibleNodup
  have fits : staying.countP (fun x => decide (x ∈ target)) + ([] : List ValidatorIndex).length +
      entrants.length ≤ config.CORE_SIZE.toNat := by
    have stayingNodup : staying.Nodup := stayingPerm.nodup_iff.mpr (nodup_eraseDups _)
    have targetNodup : target.Nodup := sortedNodup.sublist (List.take_sublist _ _)
    have inStaying : staying.countP (fun x => decide (x ∈ target)) =
        (target.filter (kept.contains ·)).length := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (stayingNodup.filter _),
        ← List.toFinset_card_of_nodup (targetNodup.filter _)]
      congr 1
      ext x
      simp only [List.toFinset_filter, Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq,
        List.contains_iff_mem, stayingPerm.mem_iff]
      tauto
    rw [inStaying, List.length_nil, Nat.add_zero, entrantsEq]
    have split : target.length = (target.filter (kept.contains ·)).length +
        (target.filter (!kept.contains ·)).length :=
      List.length_eq_length_filter_add _
    have short : target.length ≤ config.CORE_SIZE.toNat := List.length_take_le _ _
    omega
  obtain ⟨entered, displaced, prefixOk, admittedEq, stayingEq, seats, -, -, pops⟩ :=
    walkCoreEntrants_spec walkOk
  simp only [List.nil_append] at admittedEq
  subst admittedEq
  simp only [List.length_nil, Nat.add_zero] at seats
  refine ⟨sorted, staying, staying', displaced, admitted, nodup_eraseDups _, sortedNodup,
    sortedOrder, fun x member => ranks_of_sortByCoreRank sortedOk x (sortedPerm.mem_iff.mp member),
    keptInSorted, fun x member => ?_, rfl, stayingPerm, stayingOrder, stayingEq, prefixOk, pops,
    seats, walkCoreEntrants_displaced_outside target walkOk topFirst fits,
    sortByCoreRank_perm rankedOk⟩
  rcases List.mem_append.mp (sortedPerm.mem_iff.mp member) with early | late
  · exact .inl early
  · exact .inr ⟨nonExitingSub.subset (List.mem_filter.mp late).1,
      mem_nonExiting nonExitingOk (List.mem_filter.mp late).1⟩

section Ranked

variable {state after : BeaconState preset fork} {pq : .pq ≤ fork} {epoch : Epoch}
  {candidates core retained target : List ValidatorIndex}

/-- A member of the new core outside the retained core is one of the walk's admitted entrants. -/
private theorem admitted_of_new
    {staying staying' displaced admitted : List ValidatorIndex}
    (stayingPerm : staying.Perm retained) (stayingEq : staying = staying' ++ displaced)
    (corePerm : core.Perm (staying' ++ admitted)) {e : ValidatorIndex} (inCore : e ∈ core)
    (outside : e ∉ retained) : e ∈ admitted := by
  rcases List.mem_append.mp (corePerm.mem_iff.mp inCore) with early | late
  · exact absurd (stayingPerm.mem_iff.mp (stayingEq ▸ List.mem_append_left _ early)) outside
  · exact late

/-- **No target incumbent is displaced.**

A retained member that leaves the core is outside the target. -/
theorem coreUpdate_displaced_not_mem_target
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates)
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core))
    (retainedOk : coreRetained state pq epoch = .ok retained)
    (targetOk : coreTarget config state pq epoch candidates = .ok target)
    (ranked : inInactivityLeak state = .ok false ∨ retained = [])
    {v : ValidatorIndex} (inRetained : v ∈ retained) (gone : v ∉ core) : v ∉ target := by
  obtain ⟨_sorted, staying, staying', _displaced, _admitted, _rN, _sN, _order, _reads, _inSorted,
    _fromSorted, _targetEq, stayingPerm, _stayingOrder, _stayingEq, _prefixOk, _pops, _seats,
    outside, corePerm⟩ := ranked_view candidatesOk computed retainedOk targetOk ranked
  refine outside v (stayingPerm.mem_iff.mpr inRetained) fun stays => gone ?_
  exact corePerm.mem_iff.mpr (List.mem_append_left _ stays)

/-- **Rank order.** Each admitted entrant ranks before each displaced member at the epoch.

So it weighs at least as much in the update's input state. -/
theorem coreUpdate_admitted_rankLt
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates)
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core))
    (retainedOk : coreRetained state pq epoch = .ok retained)
    (targetOk : coreTarget config state pq epoch candidates = .ok target)
    (ranked : inInactivityLeak state = .ok false ∨ retained = [])
    {e v : ValidatorIndex} (eCore : e ∈ core) (eNew : e ∉ retained)
    (vRetained : v ∈ retained) (vGone : v ∉ core) :
    RankLt (readRank state epoch) e v ∧
      effectiveBalanceNat state v ≤ effectiveBalanceNat state e := by
  have vOut := coreUpdate_displaced_not_mem_target candidatesOk computed retainedOk targetOk ranked
    vRetained vGone
  obtain ⟨sorted, staying, staying', displaced, admitted, -, -, sortedOrder, reads, inSorted, -,
    targetEq, stayingPerm, -, stayingEq, prefixOk, -, -, -, corePerm⟩ :=
    ranked_view candidatesOk computed retainedOk targetOk ranked
  have eAdmitted := admitted_of_new stayingPerm stayingEq corePerm eCore eNew
  have eTarget : e ∈ target := (List.mem_filter.mp (prefixOk.subset eAdmitted)).1
  rw [targetEq] at eTarget vOut
  have before := pairwise_of_mem_take sortedOrder eTarget (inSorted v vRetained) vOut
  exact ⟨before, effectiveBalanceNat_le_of_rankLt (reads e (List.mem_of_mem_take eTarget))
    (reads v (inSorted v vRetained)) before⟩

/-- **Entrants.** Each admitted entrant is active at the epoch, not slashed and not exiting.

All three are read in the update's input state. -/
theorem coreUpdate_admitted_facts
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates)
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core))
    (retainedOk : coreRetained state pq epoch = .ok retained)
    (targetOk : coreTarget config state pq epoch candidates = .ok target)
    (ranked : inInactivityLeak state = .ok false ∨ retained = [])
    {e : ValidatorIndex} (eCore : e ∈ core) (eNew : e ∉ retained) :
    ∃ validator, state.validators.data[e.toNat]? = some validator ∧
      isActiveValidator validator epoch = true ∧ validator.slashed = false ∧
      validator.exitEpoch = FAR_FUTURE_EPOCH := by
  obtain ⟨sorted, staying, staying', displaced, admitted, -, -, -, -, -, fromSorted, targetEq,
    stayingPerm, -, stayingEq, prefixOk, -, -, -, corePerm⟩ :=
    ranked_view candidatesOk computed retainedOk targetOk ranked
  have eAdmitted := admitted_of_new stayingPerm stayingEq corePerm eCore eNew
  have eTarget : e ∈ target := (List.mem_filter.mp (prefixOk.subset eAdmitted)).1
  rw [targetEq] at eTarget
  rcases fromSorted e (List.mem_of_mem_take eTarget) with kept | ⟨candidate, w, found, far⟩
  · exact absurd kept eNew
  obtain ⟨-, facts⟩ := getAttestingCandidates_spec candidatesOk
  obtain ⟨w', found', active, unslashed⟩ := facts e candidate
  rw [found] at found'
  cases found'
  exact ⟨w, found, active, unslashed, far⟩

/-- **The new core lies between the target's incumbents and the retained core with the target.**

It holds every retained member in the target.

Each of its members is retained or in the target. -/
theorem coreUpdate_core_between
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates)
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core))
    (retainedOk : coreRetained state pq epoch = .ok retained)
    (targetOk : coreTarget config state pq epoch candidates = .ok target)
    (ranked : inInactivityLeak state = .ok false ∨ retained = []) :
    (∀ v ∈ target, v ∈ retained → v ∈ core) ∧ (∀ v ∈ core, v ∈ retained ∨ v ∈ target) := by
  refine ⟨fun v inTarget inRetained => ?_, fun v inCore => ?_⟩
  · by_contra gone
    exact coreUpdate_displaced_not_mem_target candidatesOk computed retainedOk targetOk ranked
      inRetained gone inTarget
  · by_cases kept : v ∈ retained
    · exact .inl kept
    obtain ⟨-, staying, staying', displaced, admitted, -, -, -, -, -, -, -, stayingPerm, -,
      stayingEq, prefixOk, -, -, -, corePerm⟩ :=
      ranked_view candidatesOk computed retainedOk targetOk ranked
    exact .inr (List.mem_filter.mp
      (prefixOk.subset (admitted_of_new stayingPerm stayingEq corePerm inCore kept))).1

/-- **A short target holds every retained member.** -/
theorem coreUpdate_retained_mem_target_of_short
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates)
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core))
    (retainedOk : coreRetained state pq epoch = .ok retained)
    (targetOk : coreTarget config state pq epoch candidates = .ok target)
    (ranked : inInactivityLeak state = .ok false ∨ retained = [])
    (short : target.length < config.CORE_SIZE.toNat) : ∀ v ∈ retained, v ∈ target := by
  obtain ⟨sorted, -, -, -, -, -, -, -, -, inSorted, -, targetEq, -⟩ :=
    ranked_view candidatesOk computed retainedOk targetOk ranked
  intro v member
  subst targetEq
  rw [List.length_take] at short
  rw [List.take_of_length_le (by omega)]
  exact inSorted v member

/-- A list's sum is at most another's when it is no longer.

Each of its values must be at most each of the other's. -/
private theorem sum_le_of_each_le (f : ValidatorIndex → ℕ) :
    ∀ (low high : List ValidatorIndex), low.length ≤ high.length →
      (∀ d ∈ low, ∀ a ∈ high, f d ≤ f a) → (low.map f).sum ≤ (high.map f).sum
  | [], _, _, _ => by simp
  | _ :: _, [], short, _ => by simp at short
  | d :: low, a :: high, short, each => by
    simp only [List.map_cons, List.sum_cons]
    have head := each d List.mem_cons_self a List.mem_cons_self
    have tail := sum_le_of_each_le f low high (by simpa using short)
      fun d' inLow a' inHigh =>
        each d' (List.mem_cons_of_mem _ inLow) a' (List.mem_cons_of_mem _ inHigh)
    omega

/-- **Stake in the selection state.** The new core weighs at least the retained core.

Both are read at the effective balances of the update's input state.

Exits and balance changes can still lower core stake across epochs. -/
theorem coreUpdate_stake_retained_le
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates)
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core))
    (retainedOk : coreRetained state pq epoch = .ok retained)
    (targetOk : coreTarget config state pq epoch candidates = .ok target)
    (ranked : inInactivityLeak state = .ok false ∨ retained = []) :
    stake (effectiveBalanceNat state) retained.toFinset ≤
      stake (effectiveBalanceNat state) core.toFinset := by
  obtain ⟨sorted, staying, staying', displaced, admitted, retainedNodup, sortedNodup, -, -, -, -,
    targetEq, stayingPerm, -, stayingEq, prefixOk, pops, -, -, corePerm⟩ :=
    ranked_view candidatesOk computed retainedOk targetOk ranked
  have stayingNodup : (staying' ++ displaced).Nodup :=
    stayingEq ▸ stayingPerm.nodup_iff.mpr retainedNodup
  have targetNodup : target.Nodup := targetEq ▸ sortedNodup.sublist (List.take_sublist _ _)
  have admittedNodup : admitted.Nodup := (targetNodup.filter _).sublist prefixOk.sublist
  have admittedNew : ∀ a ∈ admitted, a ∉ retained := fun a member inRetained => by
    have := (List.mem_filter.mp (prefixOk.subset member)).2
    simp [inRetained] at this
  have coreNodup : (staying' ++ admitted).Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_append.mp stayingNodup).1, admittedNodup, ?_⟩
    intro x inStaying y inAdmitted same
    subst same
    exact admittedNew x inAdmitted
      (stayingPerm.mem_iff.mp (stayingEq ▸ List.mem_append_left _ inStaying))
  have each : ∀ d ∈ displaced, ∀ a ∈ admitted,
      effectiveBalanceNat state d ≤ effectiveBalanceNat state a := by
    intro d inDisplaced a inAdmitted
    have dRetained : d ∈ retained :=
      stayingPerm.mem_iff.mp (stayingEq ▸ List.mem_append_right _ inDisplaced)
    have dGone : d ∉ core := fun inCore => by
      rcases List.mem_append.mp (corePerm.mem_iff.mp inCore) with early | late
      · exact (List.nodup_append.mp stayingNodup).2.2 d early d inDisplaced rfl
      · exact admittedNew d late dRetained
    exact (coreUpdate_admitted_rankLt candidatesOk computed retainedOk targetOk ranked
      (corePerm.mem_iff.mpr (List.mem_append_right _ inAdmitted)) (admittedNew a inAdmitted)
      dRetained dGone).2
  have low := sum_le_of_each_le (effectiveBalanceNat state) displaced admitted pops each
  unfold stake
  rw [List.sum_toFinset _ retainedNodup, List.sum_toFinset _ (corePerm.nodup_iff.mpr coreNodup),
    stayingPerm.symm.map _ |>.sum_eq, corePerm.map _ |>.sum_eq, stayingEq]
  simp only [List.map_append, List.sum_append]
  change (displaced.map (effectiveBalanceNat state)).sum ≤
    (admitted.map (effectiveBalanceNat state)).sum at low
  have eta : (fun v => effectiveBalanceNat state v) = effectiveBalanceNat state := rfl
  rw [eta]
  omega

/-- **Fixpoint.** When every entrant is admitted, the new core is the target, as a set.

It reads that the retained core has at most `CORE_SIZE` members.

On a run from before PQ, `Run.attestingSetsSized_of_lt` gives that bound for the previous core.

The retained core is a part of it. -/
theorem coreUpdate_core_eq_target
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates)
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core))
    (retainedOk : coreRetained state pq epoch = .ok retained)
    (targetOk : coreTarget config state pq epoch candidates = .ok target)
    (ranked : inInactivityLeak state = .ok false ∨ retained = [])
    (sized : retained.length ≤ config.CORE_SIZE.toNat)
    (all : ∀ v ∈ target, v ∉ retained → v ∈ core) : ∀ v, v ∈ core ↔ v ∈ target := by
  classical
  obtain ⟨between, within⟩ :=
    coreUpdate_core_between candidatesOk computed retainedOk targetOk ranked
  obtain ⟨sorted, staying, staying', displaced, admitted, retainedNodup, sortedNodup, -, -,
    inSorted, -, targetEq, stayingPerm, -, stayingEq, prefixOk, -, seats, -, corePerm⟩ :=
    ranked_view candidatesOk computed retainedOk targetOk ranked
  intro v
  refine ⟨fun inCore => ?_, fun inTarget => ?_⟩
  swap
  · by_cases kept : v ∈ retained
    · exact between v inTarget kept
    · exact all v inTarget kept
  rcases within v inCore with kept | inTarget
  swap
  · exact inTarget
  by_contra vOut
  have stayingLength : staying.length = retained.length := stayingPerm.length_eq
  have stayingNodup : (staying' ++ displaced).Nodup :=
    stayingEq ▸ stayingPerm.nodup_iff.mpr retainedNodup
  have staying'Nodup : staying'.Nodup := (List.nodup_append.mp stayingNodup).1
  have targetNodup : target.Nodup := targetEq ▸ sortedNodup.sublist (List.take_sublist _ _)
  have admittedNew : ∀ a ∈ admitted, a ∉ retained := fun a member inRetained => by
    have := (List.mem_filter.mp (prefixOk.subset member)).2
    simp [inRetained] at this
  have staying'Retained : ∀ x ∈ staying', x ∈ retained := fun x member =>
    stayingPerm.mem_iff.mp (stayingEq ▸ List.mem_append_left _ member)
  -- A target that is short holds every retained member.
  by_cases short : sorted.length ≤ config.CORE_SIZE.toNat
  · rw [targetEq, List.take_of_length_le short] at vOut
    exact vOut (inSorted v kept)
  have full : target.length = config.CORE_SIZE.toNat := by
    rw [targetEq, List.length_take]; omega
  -- The target's retained members and `v` stay, and every entrant is admitted.
  set I := target.filter (retained.contains ·)
  set E := target.filter (!retained.contains ·)
  have splitT : target.length = I.length + E.length := List.length_eq_length_filter_add _
  have inStaying' : ∀ x ∈ core, x ∈ retained → x ∈ staying' := fun x inCore' inRetained => by
    rcases List.mem_append.mp (corePerm.mem_iff.mp inCore') with early | late
    · exact early
    · exact absurd inRetained (admittedNew x late)
  have IStay : insert v I.toFinset ⊆ staying'.toFinset := by
    intro x member
    rcases Finset.mem_insert.mp member with rfl | inI
    · exact List.mem_toFinset.mpr (inStaying' x inCore kept)
    · obtain ⟨xTarget, xRetained⟩ := List.mem_filter.mp (List.mem_toFinset.mp inI)
      have xRetained' : x ∈ retained := by simpa using xRetained
      exact List.mem_toFinset.mpr (inStaying' x (between x xTarget xRetained') xRetained')
  have EAdmit : E.toFinset ⊆ admitted.toFinset := by
    intro x member
    obtain ⟨xTarget, xNew⟩ := List.mem_filter.mp (List.mem_toFinset.mp member)
    have xNew' : x ∉ retained := by simpa using xNew
    rcases List.mem_append.mp (corePerm.mem_iff.mp (all x xTarget xNew')) with early | late
    · exact absurd (staying'Retained x early) xNew'
    · exact List.mem_toFinset.mpr late
  have vNotI : v ∉ I.toFinset := fun member =>
    vOut (List.mem_filter.mp (List.mem_toFinset.mp member)).1
  have cardI := Finset.card_le_card IStay
  have cardE := Finset.card_le_card EAdmit
  rw [Finset.card_insert_of_notMem vNotI, List.toFinset_card_of_nodup (targetNodup.filter _),
    List.toFinset_card_of_nodup staying'Nodup] at cardI
  rw [List.toFinset_card_of_nodup (targetNodup.filter _)] at cardE
  have admittedCard := List.toFinset_card_le admitted
  rw [Nat.max_eq_left (by omega)] at seats
  have sameI : (target.filter (retained.contains ·)).length = I.length := rfl
  have sameE : (target.filter (!retained.contains ·)).length = E.length := rfl
  omega

end Ranked

end EthLib.Consensus
