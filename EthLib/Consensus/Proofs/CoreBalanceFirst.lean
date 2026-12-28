module

public import EthLib.Consensus.Proofs.CoreDisplacementOrder

/-!
# Proofs: a core update that reads balances first

`compute_core_indices_and_update_churn` (izar/beacon-chain.md) ranks every eligible validator.

A client can instead find a balance that at least `CORE_SIZE` eligible validators reach.

It then hashes and sorts only those validators and the members that stay.

This file proves that both give the same core, in the same order, and the same carried budget.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-! ## The update -/

/-- The balance of eligible validator number `CORE_SIZE`, counted from the heaviest.

It is 0 when fewer validators are eligible, so then every one reaches it.

It is meant for a positive `CORE_SIZE`: with no seat it is the largest balance. -/
def coreSeatFloor (config : Config) (state : BeaconState preset fork)
    (eligible : List ValidatorIndex) : Nat :=
  ((eligible.map (effectiveBalanceNat state)).mergeSort fun a b => decide (b ≤ a)).getD
    (config.CORE_SIZE.toNat - 1) 0

/-- `compute_core_indices_and_update_churn`, ranking only the validators that reach a balance.

`floor` gives that balance from the eligible validators.

The members that stay are ranked whatever their balance, since a displacement reads their order.

Every other line is the one of `computeCoreIndicesFrom`. -/
def computeCoreIndicesAbove (floor : List ValidatorIndex → Nat) (config : Config)
    (state : BeaconState preset fork) (pq : .pq ≤ fork) (epoch : Epoch)
    (candidates : List ValidatorIndex) :
    Except AccessorError (BeaconState preset fork × List ValidatorIndex) := do
  let previous := (← getAttestingSet state pq (← liftArith (subChecked epoch 1))).core
  let active ← previous.data.toList.filterMapM fun index => do
    return if isActiveValidator (← getValidator state index) epoch then some index else none
  let core := active.eraseDups
  if (← inInactivityLeak state) && !core.isEmpty then
    return (state, previous.data.toList.filter (core.contains ·))
  let budget ← liftArith (addChecked (state.coreEntryBalance pq)
    (← getCoreEntryChurnLimit config state))
  let nonExiting ← candidates.filterMapM fun index => do
    return if (← getValidator state index).exitEpoch == FAR_FUTURE_EPOCH then some index else none
  let eligible := core ++ nonExiting.filter (!core.contains ·)
  -- Only here does the update differ: it drops the validators below the balance.
  let least := floor eligible
  let reached := eligible.filter fun index =>
    core.contains index || decide (least ≤ effectiveBalanceNat state index)
  let target := (← sortByCoreRank state epoch reached).take config.CORE_SIZE.toNat
  let entrants := target.filter (!core.contains ·)
  let staying ← sortByCoreRank state epoch core
  let (staying, admitted, left) ← walkCoreEntrants config state staying [] entrants budget
  let kept := if admitted.length < entrants.length then left else 0
  return ({ state with coreEntryBalance := fun _ => kept },
    ← sortByCoreRank state epoch (staying ++ admitted))

/-! ## Ranks from balances -/

section Ranks

variable {state : BeaconState preset fork} {epoch : Epoch}

/-- A strictly heavier validator ranks before a lighter one, whatever the seed. -/
theorem rankLt_of_effectiveBalanceNat_lt {a b : ValidatorIndex}
    (readA : getCoreRank state epoch a = .ok (readRank state epoch a))
    (readB : getCoreRank state epoch b = .ok (readRank state epoch b))
    (heavier : effectiveBalanceNat state b < effectiveBalanceNat state a) :
    RankLt (readRank state epoch) a b := by
  have deficitA := rank_deficit readA
  have deficitB := rank_deficit readB
  exact (coreRankBefore_iff _ _).mpr (.inl (by omega))

/-- A registered validator has a rank when one that weighs at least as much has a rank.

Both ranks read one seed, and a rank fails above the maximum effective balance. -/
private theorem getCoreRank_ok_of_le {a b : ValidatorIndex} {rank : Gwei × Nat × ValidatorIndex}
    {balance : Gwei} (read : getCoreRank state epoch b = .ok rank)
    (registered : effectiveBalanceAt state a = .ok balance)
    (lighter : effectiveBalanceNat state a ≤ effectiveBalanceNat state b) :
    ∃ rank, getCoreRank state epoch a = .ok rank := by
  have most := rank_deficit read
  rw [effectiveBalanceNat_of_ok registered] at lighter
  unfold getCoreRank at read ⊢
  obtain ⟨_, -, read⟩ := bind_ok_iff.mp read
  unfold coreRank at read ⊢
  obtain ⟨seed, seedOk, -⟩ := bind_ok_iff.mp read
  have fits : subChecked preset.MAX_EFFECTIVE_BALANCE_IZAR balance =
      .ok (preset.MAX_EFFECTIVE_BALANCE_IZAR - balance) := by
    unfold subChecked
    rw [ite_eq_left (UInt64.le_iff_toNat_le.mpr (by omega))]
  rw [registered, ok_bind, seedOk, ok_bind, fits]
  exact ⟨_, rfl⟩

/-- Sorting a part of a list by rank gives that part of the sorted list. -/
private theorem sortByCoreRank_filter {indices sorted : List ValidatorIndex}
    (distinct : indices.Nodup) (keep : ValidatorIndex → Bool)
    (sortedOk : sortByCoreRank state epoch indices = .ok sorted) :
    sortByCoreRank state epoch (indices.filter keep) = .ok (sorted.filter keep) := by
  have ranks := ranks_of_sortByCoreRank sortedOk
  obtain ⟨part, partOk, partOrder, partPerm⟩ :=
    sortByCoreRank_sorted (readRank_named state epoch) (indices := indices.filter keep)
      (fun index member => ranks index (List.mem_filter.mp member).1) (distinct.filter _)
  have order := (sortByCoreRank_pairwise distinct sortedOk).filter keep
  have perm : part.Perm (sorted.filter keep) :=
    partPerm.trans ((sortByCoreRank_perm sortedOk).symm.filter keep)
  rw [partOk, perm.eq_of_pairwise (fun a b _ _ one two => absurd two (rankLt_asymm one))
    partOrder order]

/-- Dropping validators that `seats` heavier ones outrank keeps the first `seats` by rank. -/
private theorem take_filter_of_heavier {indices sorted : List ValidatorIndex} {seats : Nat}
    (distinct : indices.Nodup) (keep : ValidatorIndex → Bool)
    (sortedOk : sortByCoreRank state epoch indices = .ok sorted)
    (heavier : ∀ index ∈ indices, keep index = false → seats ≤ (indices.filter fun other =>
      decide (effectiveBalanceNat state index < effectiveBalanceNat state other)).length) :
    (sorted.filter keep).take seats = sorted.take seats := by
  have ranks := ranks_of_sortByCoreRank sortedOk
  have perm := sortByCoreRank_perm sortedOk
  have order := sortByCoreRank_pairwise distinct sortedOk
  have sortedNodup : sorted.Nodup := perm.nodup_iff.mpr distinct
  -- The first `seats` validators are all kept.
  have kept : ∀ index ∈ sorted.take seats, keep index = true := by
    intro index first
    by_contra dropped
    have inside := perm.mem_iff.mp (List.mem_of_mem_take first)
    have many := heavier index inside (by simpa using dropped)
    set ahead := indices.filter fun other =>
      decide (effectiveBalanceNat state index < effectiveBalanceNat state other) with aheadEq
    -- Each heavier validator is among the first `seats` too, and is not `index`.
    have sub : index :: ahead ⊆ sorted.take seats := by
      intro other member
      rcases List.mem_cons.mp member with rfl | member
      · exact first
      · obtain ⟨listed, more⟩ := List.mem_filter.mp member
        exact mem_take_of_rankLt order first (perm.mem_iff.mpr listed)
          (rankLt_of_effectiveBalanceNat_lt (ranks other listed) (ranks index inside)
            (by simpa using more))
    have once : (index :: ahead).Nodup := by
      refine List.nodup_cons.mpr ⟨fun member => ?_, distinct.filter _⟩
      have := (List.mem_filter.mp member).2
      simp at this
    have short := (once.subperm sub).length_le
    rw [List.length_cons] at short
    have := List.length_take_le seats sorted
    omega
  conv_lhs => rw [← List.take_append_drop seats sorted]
  rw [List.filter_append, List.filter_eq_self.mpr kept]
  by_cases long : seats ≤ sorted.length
  · rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take,
      Nat.min_self]
  · rw [List.drop_eq_nil_of_le (by omega), List.filter_nil, List.append_nil, List.take_take,
      Nat.min_self]

end Ranks

/-! ## The equality -/

/-- Two computations that continue one result alike return the same values. -/
private theorem bind_ok_congr {ε α β : Type} {x : Except ε α} {f g : α → Except ε β} {r : β}
    (same : ∀ a, x = .ok a → (f a = .ok r ↔ g a = .ok r)) :
    (x >>= f) = .ok r ↔ (x >>= g) = .ok r := by
  simp only [bind_ok_iff]
  exact exists_congr fun a => and_congr_right (same a)

/-- A registered validator has an effective balance. -/
private theorem effectiveBalanceAt_of_registered {state : BeaconState preset fork}
    {index : ValidatorIndex} {validator : Validator}
    (found : state.validators.data[index.toNat]? = some validator) :
    effectiveBalanceAt state index = .ok validator.effectiveBalance := by
  have read : getValidator state index = .ok validator := by
    unfold getValidator
    simp [found]
  unfold effectiveBalanceAt
  rw [read, ok_bind]
  rfl

/-- **Ranking only the validators that reach a balance gives the same core update.**

Either update returns a state and a core exactly when the other returns the same.

So the core has the same members in the same order, and the state the same carried budget.

One update fails exactly when the other does, though perhaps with another error. -/
theorem computeCoreIndicesAbove_eq_ok_iff {floor : List ValidatorIndex → Nat}
    -- The state before the update and the state after it, and the epoch of the core.
    {state after : BeaconState preset fork} {pq : .pq ≤ fork} {epoch : Epoch}
    -- The candidates that the update reads, and the core that it returns.
    {candidates core : List ValidatorIndex}
    -- The core has a seat.
    (seats : 0 < config.CORE_SIZE.toNat)
    -- For every list, the balance drops nobody, or `CORE_SIZE` of its validators reach it.
    (reached : ∀ eligible : List ValidatorIndex, floor eligible = 0 ∨
      config.CORE_SIZE.toNat ≤ (eligible.filter fun index =>
        decide (floor eligible ≤ effectiveBalanceNat state index)).length)
    -- The candidates are the ones that the update reads.
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates) :
    -- The update that ranks only the validators that reach the balance returns this result.
    computeCoreIndicesAbove floor config state pq epoch candidates = .ok (after, core) ↔
      -- The update of the specification returns it too.
      computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core) := by
  obtain ⟨candidatesNodup, -⟩ := getAttestingCandidates_spec candidatesOk
  unfold computeCoreIndicesAbove computeCoreIndicesFrom
  refine bind_ok_congr fun previousEpoch _ => bind_ok_congr fun previousSet _ =>
    bind_ok_congr fun active activeOk => bind_ok_congr fun leak _ => ?_
  -- A leak with a core that keeps members returns early in both.
  split
  · exact Iff.rfl
  refine bind_ok_congr fun churn _ => bind_ok_congr fun budget _ =>
    bind_ok_congr fun nonExiting nonExitingOk => ?_
  dsimp only
  set stay := active.eraseDups
  set eligible := stay ++ nonExiting.filter (!stay.contains ·) with eligibleEq
  set keep : ValidatorIndex → Bool := fun index =>
    stay.contains index || decide (floor eligible ≤ effectiveBalanceNat state index) with keepEq
  have distinct : eligible.Nodup := by
    refine List.nodup_append.mpr ⟨nodup_eraseDups _,
      (candidatesNodup.sublist (nonExiting_sublist nonExitingOk)).filter _, ?_⟩
    intro a inStay b inRest equal
    subst equal
    simpa [inStay] using (List.mem_filter.mp inRest).2
  have registered : ∀ index ∈ eligible, ∃ balance,
      effectiveBalanceAt state index = .ok balance := by
    intro index member
    rcases List.mem_append.mp member with early | late
    · obtain ⟨-, validator, found, -⟩ :=
        ((activeKept_spec activeOk).2 index).mp (List.mem_eraseDups.mp early)
      exact ⟨_, effectiveBalanceAt_of_registered found⟩
    · obtain ⟨validator, found, -⟩ := mem_nonExiting nonExitingOk (List.mem_filter.mp late).1
      exact ⟨_, effectiveBalanceAt_of_registered found⟩
  -- A dropped validator is below the balance that `CORE_SIZE` eligible validators reach.
  have dropped : ∀ index ∈ eligible, keep index = false →
      effectiveBalanceNat state index < floor eligible ∧
        config.CORE_SIZE.toNat ≤ (eligible.filter fun other =>
          decide (floor eligible ≤ effectiveBalanceNat state other)).length := by
    intro index _ out
    have below : effectiveBalanceNat state index < floor eligible := by
      simp only [keepEq, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le] at out
      exact out.2
    exact ⟨below, (reached eligible).resolve_left (by omega)⟩
  have heavier : ∀ index ∈ eligible, keep index = false →
      config.CORE_SIZE.toNat ≤ (eligible.filter fun other =>
        decide (effectiveBalanceNat state index < effectiveBalanceNat state other)).length := by
    intro index member out
    obtain ⟨below, many⟩ := dropped index member out
    refine many.trans (List.Sublist.length_le (List.monotone_filter_right _ fun other more => ?_))
    simp only [decide_eq_true_eq] at more ⊢
    omega
  -- Both sorts give the same first `CORE_SIZE` validators, or both fail.
  constructor
  · intro made
    obtain ⟨part, partOk, made⟩ := bind_ok_iff.mp made
    have ranks := ranks_of_sortByCoreRank partOk
    obtain ⟨sorted, sortedOk, -⟩ := sortByCoreRank_sorted (readRank_named state epoch)
      (indices := eligible) (fun index member => by
        cases out : keep index
        · -- Some kept validator weighs more, so its rank and the seed were read.
          obtain ⟨below, many⟩ := dropped index member out
          obtain ⟨other, listed⟩ := List.exists_mem_of_length_pos (seats.trans_le many)
          obtain ⟨inside, more⟩ := List.mem_filter.mp listed
          simp only [decide_eq_true_eq] at more
          have read := ranks other (List.mem_filter.mpr ⟨inside, by simp [keepEq, more]⟩)
          obtain ⟨balance, balanceOk⟩ := registered index member
          obtain ⟨rank, rankOk⟩ := getCoreRank_ok_of_le read balanceOk (by omega)
          rw [rankOk]
          simp [readRank, rankOk]
        · exact ranks index (List.mem_filter.mpr ⟨member, out⟩)) distinct
    have same := sortByCoreRank_filter distinct keep sortedOk
    rw [partOk, Except.ok.injEq] at same
    subst same
    rw [take_filter_of_heavier distinct keep sortedOk heavier] at made
    exact bind_ok_iff.mpr ⟨sorted, sortedOk, made⟩
  · intro made
    obtain ⟨sorted, sortedOk, made⟩ := bind_ok_iff.mp made
    refine bind_ok_iff.mpr ⟨sorted.filter keep, sortByCoreRank_filter distinct keep sortedOk, ?_⟩
    rw [take_filter_of_heavier distinct keep sortedOk heavier]
    exact made

/-- Eligible validator number `CORE_SIZE` gives a balance that `CORE_SIZE` of them reach.

With fewer eligible validators the balance is 0. -/
theorem coreSeatFloor_reached (seats : 0 < config.CORE_SIZE.toNat)
    (state : BeaconState preset fork) (eligible : List ValidatorIndex) :
    coreSeatFloor config state eligible = 0 ∨
      config.CORE_SIZE.toNat ≤ (eligible.filter fun index =>
        decide (coreSeatFloor config state eligible ≤ effectiveBalanceNat state index)).length := by
  unfold coreSeatFloor
  set balances := eligible.map (effectiveBalanceNat state)
  set sorted := balances.mergeSort fun a b => decide (b ≤ a) with sortedEq
  have order : sorted.Pairwise fun a b => b ≤ a := by
    have := List.pairwise_mergeSort (le := fun a b : Nat => decide (b ≤ a))
      (fun a b c one two => by simp only [decide_eq_true_eq] at one two ⊢; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) balances
    simpa using this
  have perm : sorted.Perm balances := List.mergeSort_perm _ _
  by_cases long : config.CORE_SIZE.toNat - 1 < sorted.length
  · right
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem long, Option.getD_some]
    set least := sorted[config.CORE_SIZE.toNat - 1]
    -- The first `CORE_SIZE` balances are all at least the last of them.
    have first : ∀ balance ∈ sorted.take config.CORE_SIZE.toNat, least ≤ balance := by
      intro balance member
      obtain ⟨place, inside, rfl⟩ := List.getElem_of_mem member
      rw [List.length_take] at inside
      rw [List.getElem_take]
      rcases Nat.lt_or_eq_of_le (show place ≤ config.CORE_SIZE.toNat - 1 by omega) with
        before | last
      · exact List.pairwise_iff_getElem.mp order _ _ _ _ before
      · exact Nat.le_of_eq (by simp only [least, last])
    calc config.CORE_SIZE.toNat
        = (sorted.take config.CORE_SIZE.toNat).length := by rw [List.length_take]; omega
      _ = (sorted.take config.CORE_SIZE.toNat).countP (fun balance => decide (least ≤ balance)) :=
          (List.countP_eq_length.mpr fun balance member => by simpa using first balance member).symm
      _ ≤ sorted.countP (fun balance => decide (least ≤ balance)) :=
          (List.take_sublist _ _).countP_le
      _ = balances.countP (fun balance => decide (least ≤ balance)) := perm.countP_eq _
      _ = _ := by rw [List.countP_map, List.countP_eq_length_filter]; rfl
  · left
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]

/-- **Reading balances first gives the core update of the specification.**

The update ranks the members that stay and the validators that reach `coreSeatFloor`.

It returns the core of `compute_core_indices_and_update_churn` in the same order.

It writes the same `core_entry_balance`. -/
theorem computeCoreIndicesAbove_coreSeatFloor_eq_ok_iff
    {state after : BeaconState preset fork} {pq : .pq ≤ fork} {epoch : Epoch}
    {candidates core : List ValidatorIndex} (seats : 0 < config.CORE_SIZE.toNat)
    (candidatesOk : getAttestingCandidates state epoch = .ok candidates) :
    computeCoreIndicesAbove (coreSeatFloor config state) config state pq epoch candidates =
        .ok (after, core) ↔
      computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core) :=
  computeCoreIndicesAbove_eq_ok_iff seats (coreSeatFloor_reached seats state) candidatesOk

/-- **The balance-first update is `compute_core_indices_and_update_churn`.**

This states the equality for the function that the epoch transition calls.

It reads the candidates itself, so no premise on them is left. -/
theorem computeCoreIndicesAndUpdateChurn_eq_ok_iff_balanceFirst
    {state after : BeaconState preset fork} {pq : .pq ≤ fork} {epoch : Epoch}
    {core : List ValidatorIndex} (seats : 0 < config.CORE_SIZE.toNat) :
    (do computeCoreIndicesAbove (coreSeatFloor config state) config state pq epoch
          (← getAttestingCandidates state epoch)) = .ok (after, core) ↔
      computeCoreIndicesAndUpdateChurn config state pq epoch = .ok (after, core) :=
  bind_ok_congr fun _ candidatesOk =>
    computeCoreIndicesAbove_coreSeatFloor_eq_ok_iff seats candidatesOk

end EthLib.Consensus
