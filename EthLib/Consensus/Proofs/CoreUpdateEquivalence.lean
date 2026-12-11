module

public import EthLib.Consensus.Proofs.AttestingSetUpdate
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
import EthLib.Base.Proofs.MapM

/-!
# Proofs: the core update of spec 4f23e3e64 is the entry loop, for a core within `CORE_SIZE`

Spec 8dc82d0e2 rewrites `update_core` as a ranked cut and an entry walk.

Spec a92addfb4 renames it `compute_core_indices_and_update_churn` (`computeCoreIndicesFrom`).

`updateCore`, the entry loop before it, admits entrants one by one.

Each takes a free seat, or the place of the last-ranked validator.

`computeCoreIndicesFrom_eq_updateCore` shows that the two agree on `core_entry_balance`.

Their cores have the same members, in another order.

It needs a previous core of at most `CORE_SIZE` members, and a nonzero `CORE_SIZE`.

The proof reads each core as the top `CORE_SIZE` by rank of a set (`topSeats`):
- the target of the walk is the top of the core and the eligible candidates;
- its validators outside the core are a prefix of the loop's entrants, in rank order;
- after each admission the loop's core is the top of the core and the entrants admitted so far.

A larger previous core is cut to `CORE_SIZE` by the new update and kept by the loop.

`Run.attestingSetsSized` shows that no run from before PQ reaches one.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {epoch : Epoch}

/-! ## The rank order -/

/-- `coreRankBefore` compares the deficit, the tie and the index as natural numbers, in order. -/
theorem coreRankBefore_iff (x y : Gwei × Nat × ValidatorIndex) :
    coreRankBefore x y = true ↔ x.1.toNat < y.1.toNat ∨ (x.1.toNat = y.1.toNat ∧
      (x.2.1 < y.2.1 ∨ (x.2.1 = y.2.1 ∧ x.2.2.toNat < y.2.2.toNat))) := by
  obtain ⟨a, h, i⟩ := x
  obtain ⟨b, k, j⟩ := y
  simp only [coreRankBefore, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]

theorem coreRankBefore_irrefl (x : Gwei × Nat × ValidatorIndex) : coreRankBefore x x = false := by
  cases before : coreRankBefore x x
  · rfl
  · have := (coreRankBefore_iff x x).mp before
    omega

theorem coreRankBefore_trans {x y z : Gwei × Nat × ValidatorIndex}
    (first : coreRankBefore x y = true) (second : coreRankBefore y z = true) :
    coreRankBefore x z = true := by
  have := (coreRankBefore_iff x y).mp first
  have := (coreRankBefore_iff y z).mp second
  exact (coreRankBefore_iff x z).mpr (by omega)

theorem coreRankBefore_total {x y : Gwei × Nat × ValidatorIndex} (apart : x ≠ y) :
    coreRankBefore x y = true ∨ coreRankBefore y x = true := by
  obtain ⟨a, h, i⟩ := x
  obtain ⟨b, k, j⟩ := y
  rw [coreRankBefore_iff, coreRankBefore_iff]
  by_contra neither
  apply apart
  have ab : a.toNat = b.toNat := by dsimp only at neither; omega
  have hk : h = k := by dsimp only at neither; omega
  have ij : i.toNat = j.toNat := by dsimp only at neither; omega
  rw [UInt64.toNat_inj.mp ab, hk, UInt64.toNat_inj.mp ij]

/-! ## Ranks of indices

`rank` gives each index a rank that names it, as `getCoreRank` does. -/

section Ranked

variable (rank : ValidatorIndex → Gwei × Nat × ValidatorIndex)

/-- One index ranks before another. -/
def RankLt (a b : ValidatorIndex) : Prop := coreRankBefore (rank a) (rank b) = true

instance : DecidableRel (RankLt rank) := fun _ _ => by unfold RankLt; infer_instance

/-- The number of members of a set that rank before an index. -/
def ranksBelow (X : Finset ValidatorIndex) (x : ValidatorIndex) : Nat :=
  (X.filter (RankLt rank · x)).card

/-- The members of a set with fewer than `seats` members ranking before them: its top `seats`. -/
def topSeats (seats : Nat) (X : Finset ValidatorIndex) : Finset ValidatorIndex :=
  X.filter (ranksBelow rank X · < seats)

variable {rank}

theorem rankLt_irrefl (a : ValidatorIndex) : ¬ RankLt rank a a := by
  simp [RankLt, coreRankBefore_irrefl]

theorem rankLt_trans {a b c : ValidatorIndex} : RankLt rank a b → RankLt rank b c →
    RankLt rank a c := coreRankBefore_trans

theorem rankLt_asymm {a b : ValidatorIndex} (lt : RankLt rank a b) : ¬ RankLt rank b a :=
  fun back => rankLt_irrefl a (rankLt_trans lt back)

theorem rankLt_total (named : ∀ index, (rank index).2.2 = index) {a b : ValidatorIndex}
    (apart : a ≠ b) : RankLt rank a b ∨ RankLt rank b a :=
  coreRankBefore_total fun same => apart (by rw [← named a, ← named b, same])

/-- A member ranks before at most the other members. -/
theorem ranksBelow_lt_card {X : Finset ValidatorIndex} {x : ValidatorIndex} (member : x ∈ X) :
    ranksBelow rank X x < X.card :=
  Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨x, member, rankLt_irrefl x⟩)

/-- An index that ranks before another has at most as many members ranking before it. -/
theorem ranksBelow_mono {X : Finset ValidatorIndex} {a b : ValidatorIndex}
    (lt : RankLt rank a b) : ranksBelow rank X a ≤ ranksBelow rank X b :=
  Finset.card_le_card fun y member => by
    obtain ⟨inX, below⟩ := Finset.mem_filter.mp member
    exact Finset.mem_filter.mpr ⟨inX, rankLt_trans below lt⟩

/-- A member that ranks before another has fewer members ranking before it. -/
theorem ranksBelow_lt {X : Finset ValidatorIndex} {a b : ValidatorIndex} (inX : a ∈ X)
    (lt : RankLt rank a b) : ranksBelow rank X a < ranksBelow rank X b := by
  refine Finset.card_lt_card ⟨fun y member => ?_, fun sub => ?_⟩
  · obtain ⟨inX, below⟩ := Finset.mem_filter.mp member
    exact Finset.mem_filter.mpr ⟨inX, rankLt_trans below lt⟩
  · exact rankLt_irrefl a (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨inX, lt⟩))).2

/-- A set within the seats is its own top. -/
theorem topSeats_of_card_le {seats : Nat} {X : Finset ValidatorIndex} (fits : X.card ≤ seats) :
    topSeats rank seats X = X :=
  Finset.filter_true_of_mem fun _ member => Nat.lt_of_lt_of_le (ranksBelow_lt_card member) fits

/-! ## Sorted lists -/

/-- Lists sorted strictly by rank with the same members are equal. -/
theorem eq_of_pairwise_of_mem_iff {r : ValidatorIndex → ValidatorIndex → Prop}
    (asymm : ∀ a b, r a b → ¬ r b a) :
    ∀ {first second : List ValidatorIndex}, first.Pairwise r → second.Pairwise r →
      (∀ x, x ∈ first ↔ x ∈ second) → first = second
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, same => absurd ((same b).mpr List.mem_cons_self) List.not_mem_nil
  | a :: _, [], _, _, same => absurd ((same a).mp List.mem_cons_self) List.not_mem_nil
  | a :: first, b :: second, sortedFirst, sortedSecond, same => by
    rw [List.pairwise_cons] at sortedFirst sortedSecond
    have head : a = b := by
      by_contra apart
      rcases List.mem_cons.mp ((same a).mp List.mem_cons_self) with eq | inSecond
      · exact apart eq
      rcases List.mem_cons.mp ((same b).mpr List.mem_cons_self) with eq | inFirst
      · exact apart eq.symm
      exact asymm a b (sortedFirst.1 b inFirst) (sortedSecond.1 a inSecond)
    subst head
    congr 1
    refine eq_of_pairwise_of_mem_iff asymm sortedFirst.2 sortedSecond.2 fun x => ⟨fun member => ?_,
      fun member => ?_⟩
    · rcases List.mem_cons.mp ((same x).mp (List.mem_cons_of_mem _ member)) with rfl | found
      · exact absurd (sortedFirst.1 x member) (fun lt => asymm x x lt lt)
      · exact found
    · rcases List.mem_cons.mp ((same x).mpr (List.mem_cons_of_mem _ member)) with rfl | found
      · exact absurd (sortedSecond.1 x member) (fun lt => asymm x x lt lt)
      · exact found

/-- In a sorted list, the prefix that a downward-closed test keeps holds the members it passes.
-/
theorem mem_takeWhile_iff {r : ValidatorIndex → ValidatorIndex → Prop}
    {keep : ValidatorIndex → Bool} (closed : ∀ a b, r a b → keep b = true → keep a = true) :
    ∀ {list : List ValidatorIndex}, list.Pairwise r → ∀ x,
      x ∈ list.takeWhile keep ↔ x ∈ list ∧ keep x = true
  | [], _, x => by simp
  | a :: rest, sorted, x => by
    rw [List.pairwise_cons] at sorted
    rw [List.takeWhile_cons]
    split
    · rename_i kept
      rw [List.mem_cons, List.mem_cons, mem_takeWhile_iff closed sorted.2 x]
      constructor
      · rintro (rfl | ⟨inRest, keeps⟩)
        · exact ⟨.inl rfl, kept⟩
        · exact ⟨.inr inRest, keeps⟩
      · rintro ⟨rfl | inRest, keeps⟩
        · exact .inl rfl
        · exact .inr ⟨inRest, keeps⟩
    · rename_i dropped
      simp only [List.not_mem_nil, false_iff, not_and, List.mem_cons]
      rintro (rfl | inRest) keeps
      · exact dropped keeps
      · exact dropped (closed a x (sorted.1 x inRest) keeps)

/-- The members of the first `seats` of a list sorted strictly by rank are its top `seats`. -/
theorem mem_take_iff {seats : Nat} :
    ∀ {list : List ValidatorIndex}, list.Pairwise (RankLt rank) → ∀ x,
      x ∈ list.take seats ↔ x ∈ list ∧ (list.filter (RankLt rank · x)).length < seats
  | [], _, x => by simp
  | a :: rest, sorted, x => by
    rw [List.pairwise_cons] at sorted
    cases seats with
    | zero => simp
    | succ seats =>
      rw [List.take_succ_cons, List.mem_cons, List.mem_cons, mem_take_iff (seats := seats)
        sorted.2 x]
      by_cases head : x = a
      · subst head
        have none : (rest.filter (RankLt rank · x)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro y member below
          exact rankLt_asymm (sorted.1 y member) (by simpa using below)
        simp [rankLt_irrefl x, none]
      · simp only [head, false_or]
        constructor
        · rintro ⟨inRest, few⟩
          have lt : RankLt rank a x := sorted.1 x inRest
          refine ⟨inRest, ?_⟩
          rw [List.filter_cons_of_pos (by simpa using lt), List.length_cons]
          omega
        · rintro ⟨inRest, few⟩
          have lt : RankLt rank a x := sorted.1 x inRest
          rw [List.filter_cons_of_pos (by simpa using lt), List.length_cons] at few
          exact ⟨inRest, by omega⟩

/-- The first `seats` of a sorted list without repeats are the top `seats` of its set. -/
theorem mem_take_iff_topSeats {seats : Nat} {list : List ValidatorIndex}
    (sorted : list.Pairwise (RankLt rank)) (x : ValidatorIndex) :
    x ∈ list.take seats ↔ x ∈ topSeats rank seats list.toFinset := by
  have nodup : list.Nodup := sorted.imp fun {a b} lt => by rintro rfl; exact rankLt_irrefl a lt
  rw [mem_take_iff sorted, topSeats, Finset.mem_filter, List.mem_toFinset, ranksBelow,
    ← List.toFinset_card_of_nodup (nodup.filter _)]
  congr! 3
  ext y
  simp

/-- `sortByCoreRank` sorts strictly by rank, when it reads the ranks that `rank` gives. -/
theorem sortByCoreRank_sorted (named : ∀ index, (rank index).2.2 = index)
    {state : BeaconState preset fork} {indices : List ValidatorIndex}
    (ranks : ∀ index ∈ indices, getCoreRank state epoch index = .ok (rank index))
    (distinct : indices.Nodup) :
    ∃ sorted, sortByCoreRank state epoch indices = .ok sorted ∧
      sorted.Pairwise (RankLt rank) ∧ sorted.Perm indices := by
  have rankedOk := mapM_eq_ok_map ranks
  refine ⟨_, by unfold sortByCoreRank; rw [rankedOk]; rfl, ?_⟩
  set merged := (indices.map rank).mergeSort fun a b => !coreRankBefore b a
  have perm : merged.Perm (indices.map rank) := List.mergeSort_perm _ _
  have names : (indices.map rank).map (·.2.2) = indices := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id indices]
    exact List.map_congr_left fun index _ => named index
  have sortedPerm : (merged.map (·.2.2)).Perm indices := names ▸ perm.map _
  refine ⟨?_, sortedPerm⟩
  have ordered : merged.Pairwise fun a b => (!coreRankBefore b a) = true :=
    List.pairwise_mergeSort (fun a b c first second => by
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at first second ⊢
      cases third : coreRankBefore c a
      · rfl
      · rcases Decidable.em (b = c) with rfl | apart
        · rw [third] at first; cases first
        rcases coreRankBefore_total apart with lt | lt
        · rw [coreRankBefore_trans lt third] at first; cases first
        · rw [lt] at second; cases second)
      (fun a b => by
        cases ab : coreRankBefore b a <;> cases ba : coreRankBefore a b <;> simp_all
        exact absurd (coreRankBefore_trans ab ba) (by simp [coreRankBefore_irrefl]))
      _
  have each : ∀ r ∈ merged, rank r.2.2 = r := fun r member => by
    obtain ⟨index, -, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp member)
    rw [named]
  have mergedNodup : merged.Nodup := by
    have := sortedPerm.nodup_iff.mpr distinct
    exact List.Nodup.of_map _ this
  rw [List.pairwise_map]
  refine (ordered.and mergedNodup).imp_of_mem fun {r s} rMember sMember ⟨notBack, apart⟩ => ?_
  unfold RankLt
  rw [each r rMember, each s sMember]
  rcases coreRankBefore_total apart with lt | back
  · exact lt
  · simp [back] at notBack

/-! ## The reads of the entry loop -/

/-- The ranking fold of `getLowestBalanceCoreValidator` returns a rank it read.

Every other rank it read is before it. -/
theorem lowest_fold (rest : List (Gwei × Nat × ValidatorIndex)) :
    ∀ first, rest.foldl (fun a b => if coreRankBefore a b then b else a) first ∈ first :: rest ∧
      ∀ x ∈ first :: rest, x = rest.foldl (fun a b => if coreRankBefore a b then b else a) first ∨
        coreRankBefore x (rest.foldl (fun a b => if coreRankBefore a b then b else a) first) =
          true := by
  induction rest with
  | nil => intro first; simp
  | cons next rest ih =>
    intro first
    simp only [List.foldl_cons]
    split
    · rename_i before
      obtain ⟨mem, last⟩ := ih next
      refine ⟨List.mem_cons_of_mem _ mem, fun x member => ?_⟩
      rcases List.mem_cons.mp member with isFirst | member
      · subst isFirst
        rcases last next List.mem_cons_self with same | lt
        · exact .inr (same ▸ before)
        · exact .inr (coreRankBefore_trans before lt)
      · exact last x member
    · rename_i notBefore
      obtain ⟨mem, last⟩ := ih first
      refine ⟨?_, fun x member => ?_⟩
      · rcases List.mem_cons.mp mem with isFirst | inRest
        · exact List.mem_cons.mpr (.inl isFirst)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inRest)
      rcases List.mem_cons.mp member with isFirst | member
      · exact last x (List.mem_cons.mpr (.inl isFirst))
      rcases List.mem_cons.mp member with isNext | inRest
      · subst isNext
        rcases Decidable.em (x = first) with same | apart
        · exact last x (List.mem_cons.mpr (.inl same))
        rcases coreRankBefore_total apart with lt | back
        · rcases last first List.mem_cons_self with same | lt'
          · exact .inr (same ▸ lt)
          · exact .inr (coreRankBefore_trans lt lt')
        · exact absurd back (by simpa using notBefore)
      · exact last x (List.mem_cons_of_mem _ inRest)

/-- A nonempty core whose ranks are read has a last-ranked validator.

Every other validator of the core ranks before it. -/
theorem getLowestBalanceCoreValidator_last (named : ∀ index, (rank index).2.2 = index)
    {state : BeaconState preset fork} {core : List ValidatorIndex}
    (ranks : ∀ index ∈ core, getCoreRank state epoch index = .ok (rank index))
    (nonempty : core ≠ []) :
    ∃ lowest, getLowestBalanceCoreValidator state epoch core = .ok lowest ∧ lowest ∈ core ∧
      ∀ index ∈ core, index ≠ lowest → RankLt rank index lowest := by
  unfold getLowestBalanceCoreValidator
  rw [mapM_eq_ok_map ranks]
  cases core with
  | nil => exact absurd rfl nonempty
  | cons first rest =>
    obtain ⟨mem, last⟩ := lowest_fold (rest.map rank) (rank first)
    rw [← List.map_cons] at mem last
    obtain ⟨lowest, inCore, isLowest⟩ := List.mem_map.mp mem
    refine ⟨lowest, by simp only [List.map_cons, bind, Except.bind, pure, Except.pure]; rw [←
      isLowest, named], inCore, fun index member apart => ?_⟩
    rcases last (rank index) (List.mem_map_of_mem member) with same | lt
    · exact absurd (by rw [← named index, same, ← isLowest, named]) apart
    · unfold RankLt
      rw [← isLowest] at lt
      exact lt

/-- A core with a free seat lets any validator enter. -/
theorem canEnterCore_of_lt {state : BeaconState preset fork} {core : List ValidatorIndex}
    {index : ValidatorIndex} (free : core.length < config.CORE_SIZE.toNat) :
    canEnterCore config state epoch core index = .ok true := by
  simp [canEnterCore, free, pure, Except.pure]

/-- A full core lets a validator enter when it ranks before the last-ranked one. -/
theorem canEnterCore_of_le {state : BeaconState preset fork} {core : List ValidatorIndex}
    {index lowest : ValidatorIndex} (full : config.CORE_SIZE.toNat ≤ core.length)
    (lowestOk : getLowestBalanceCoreValidator state epoch core = .ok lowest)
    (indexRank : getCoreRank state epoch index = .ok (rank index))
    (lowestRank : getCoreRank state epoch lowest = .ok (rank lowest)) :
    canEnterCore config state epoch core index =
      .ok (coreRankBefore (rank index) (rank lowest)) := by
  simp [canEnterCore, Nat.not_lt.mpr full, lowestOk, indexRank, lowestRank, bind, Except.bind,
    pure, Except.pure]

/-- A core with a free seat takes the entrant. -/
theorem enterCore_of_lt {state : BeaconState preset fork} {core : List ValidatorIndex}
    {index : ValidatorIndex} (free : core.length < config.CORE_SIZE.toNat) :
    enterCore config state epoch core index = .ok (core.insert index) := by
  simp [enterCore, free, pure, Except.pure]

/-- A full core takes the entrant in place of its last-ranked validator. -/
theorem enterCore_of_le {state : BeaconState preset fork} {core : List ValidatorIndex}
    {index lowest : ValidatorIndex} (full : config.CORE_SIZE.toNat ≤ core.length)
    (lowestOk : getLowestBalanceCoreValidator state epoch core = .ok lowest) :
    enterCore config state epoch core index = .ok ((core.erase lowest).insert index) := by
  simp [enterCore, Nat.not_lt.mpr full, lowestOk, bind, Except.bind, pure, Except.pure]

/-! ## The core of the loop is the top of what it holds -/

/-- The core of the loop holds the top `seats` of a set, once each, and as many as fit. -/
def HoldsTop (rank : ValidatorIndex → Gwei × Nat × ValidatorIndex) (seats : Nat)
    (core : List ValidatorIndex) (X : Finset ValidatorIndex) : Prop :=
  core.Nodup ∧ core.toFinset = topSeats rank seats X ∧ core.length = min seats X.card

/-- Adding an index that ranks after none adds one to the count below each index it ranks before. -/
theorem ranksBelow_insert {X : Finset ValidatorIndex} {x : ValidatorIndex} (outside : x ∉ X)
    (y : ValidatorIndex) :
    ranksBelow rank (insert x X) y = ranksBelow rank X y + if RankLt rank x y then 1 else 0 := by
  unfold ranksBelow
  rw [Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem fun member => outside (Finset.mem_filter.mp member).1]
  · rfl

/-- Facts of a full core: its last-ranked validator has `seats - 1` members of the set before it.
-/
theorem HoldsTop.lowest_below {seats : Nat} {core : List ValidatorIndex}
    {X : Finset ValidatorIndex} {lowest : ValidatorIndex} (holds : HoldsTop rank seats core X)
    (full : seats ≤ core.length) (inCore : lowest ∈ core)
    (last : ∀ index ∈ core, index ≠ lowest → RankLt rank index lowest) :
    core.length = seats ∧ seats ≤ X.card ∧ ranksBelow rank X lowest = seats - 1 := by
  obtain ⟨nodup, top, length⟩ := holds
  have isSeats : core.length = seats := by have := Nat.min_le_left seats X.card; omega
  have inTop : lowest ∈ topSeats rank seats X := top ▸ List.mem_toFinset.mpr inCore
  have upper := (Finset.mem_filter.mp inTop).2
  have lower : seats - 1 ≤ ranksBelow rank X lowest := by
    have card : (core.toFinset.erase lowest).card = seats - 1 := by
      rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr inCore),
        List.toFinset_card_of_nodup nodup, isSeats]
    rw [← card]
    refine Finset.card_le_card fun y member => ?_
    obtain ⟨apart, inFinset⟩ := Finset.mem_erase.mp member
    have inX := (Finset.mem_filter.mp (top ▸ inFinset)).1
    exact Finset.mem_filter.mpr ⟨inX, last y (List.mem_toFinset.mp inFinset) apart⟩
  refine ⟨isSeats, ?_, by omega⟩
  have := Nat.min_le_right seats X.card
  omega

/-- An index outside a full core's set is in the top of the set with it when it outranks the core.

That is, it ranks before the last-ranked validator. -/
theorem HoldsTop.rankLt_lowest_iff (named : ∀ index, (rank index).2.2 = index) {seats : Nat}
    {core : List ValidatorIndex} {X : Finset ValidatorIndex} {lowest x : ValidatorIndex}
    (holds : HoldsTop rank seats core X) (full : seats ≤ core.length) (inCore : lowest ∈ core)
    (last : ∀ index ∈ core, index ≠ lowest → RankLt rank index lowest) (outside : x ∉ X) :
    RankLt rank x lowest ↔ ranksBelow rank X x < seats := by
  obtain ⟨isSeats, -, lowestBelow⟩ := holds.lowest_below full inCore last
  obtain ⟨nodup, top, -⟩ := holds
  have lowestInX : lowest ∈ X :=
    (Finset.mem_filter.mp (top ▸ List.mem_toFinset.mpr inCore : lowest ∈ topSeats rank seats X)).1
  constructor
  · intro lt
    have := ranksBelow_mono (X := X) lt
    have : 0 < seats := by
      have := List.length_pos_of_mem inCore
      omega
    omega
  · intro few
    by_contra notLt
    have apart : x ≠ lowest := fun same => outside (same ▸ lowestInX)
    have back : RankLt rank lowest x := (rankLt_total named apart).resolve_left notLt
    -- Every member of the core ranks before `x`, so `x` has `seats` members before it.
    have many : seats ≤ ranksBelow rank X x := by
      rw [← isSeats, ← List.toFinset_card_of_nodup nodup]
      refine Finset.card_le_card fun y member => ?_
      have inX := (Finset.mem_filter.mp (top ▸ member : y ∈ topSeats rank seats X)).1
      refine Finset.mem_filter.mpr ⟨inX, ?_⟩
      by_cases same : y = lowest
      · exact same ▸ back
      · exact rankLt_trans (last y (List.mem_toFinset.mp member) same) back
    omega

/-- A core with a free seat that takes an index holds the top of the set with it. -/
theorem HoldsTop.insert_of_lt {seats : Nat} {core : List ValidatorIndex}
    {X : Finset ValidatorIndex} {x : ValidatorIndex} (holds : HoldsTop rank seats core X)
    (free : core.length < seats) (outside : x ∉ X) :
    HoldsTop rank seats (core.insert x) (insert x X) := by
  obtain ⟨nodup, top, length⟩ := holds
  have small : X.card < seats := by have := Nat.min_le_left seats X.card; omega
  have isX : core.toFinset = X := by rw [top, topSeats_of_card_le (Nat.le_of_lt small)]
  have notIn : x ∉ core := fun member => outside (isX ▸ List.mem_toFinset.mpr member)
  have bigger : (insert x X).card = X.card + 1 := Finset.card_insert_of_notMem outside
  rw [List.insert_of_not_mem notIn]
  refine ⟨List.nodup_cons.mpr ⟨notIn, nodup⟩, ?_, ?_⟩
  · rw [topSeats_of_card_le (by omega), List.toFinset_cons, isX]
  · rw [List.length_cons, bigger]
    omega

/-- A full core that takes an index in place of its last-ranked validator holds the new top.
-/
theorem HoldsTop.insert_of_le (named : ∀ index, (rank index).2.2 = index) {seats : Nat}
    {core : List ValidatorIndex} {X : Finset ValidatorIndex} {lowest x : ValidatorIndex}
    (holds : HoldsTop rank seats core X) (full : seats ≤ core.length) (inCore : lowest ∈ core)
    (last : ∀ index ∈ core, index ≠ lowest → RankLt rank index lowest) (outside : x ∉ X)
    (enters : RankLt rank x lowest) :
    HoldsTop rank seats ((core.erase lowest).insert x) (insert x X) := by
  obtain ⟨isSeats, wide, lowestBelow⟩ := holds.lowest_below full inCore last
  have xBelow := (holds.rankLt_lowest_iff named full inCore last outside).mp enters
  obtain ⟨nodup, top, length⟩ := holds
  have inTop : ∀ y, y ∈ core ↔ y ∈ X ∧ ranksBelow rank X y < seats := fun y => by
    rw [← List.mem_toFinset, top, topSeats, Finset.mem_filter]
  have notIn : x ∉ core.erase lowest := fun member =>
    outside ((inTop x).mp (List.mem_of_mem_erase member)).1
  have erasedNodup := nodup.erase lowest
  have bigger : (insert x X).card = X.card + 1 := Finset.card_insert_of_notMem outside
  rw [List.insert_of_not_mem notIn]
  refine ⟨List.nodup_cons.mpr ⟨notIn, erasedNodup⟩, ?_, ?_⟩
  · ext y
    rw [List.mem_toFinset, List.mem_cons, nodup.mem_erase_iff, topSeats, Finset.mem_filter,
      Finset.mem_insert, ranksBelow_insert outside]
    by_cases isX : y = x
    · subst isX
      simp [rankLt_irrefl y, xBelow]
    by_cases isLowest : y = lowest
    · subst isLowest
      simp [enters, isX, lowestBelow]
      omega
    simp only [isX, isLowest, false_or, ne_eq, not_false_eq_true, true_and]
    rw [inTop y]
    constructor
    · rintro ⟨inX, few⟩
      refine ⟨inX, ?_⟩
      have lt : RankLt rank y lowest := last y ((inTop y).mpr ⟨inX, few⟩) isLowest
      have := ranksBelow_lt inX lt
      split <;> omega
    · rintro ⟨inX, few⟩
      exact ⟨inX, by split at few <;> omega⟩
  · rw [List.length_cons, List.length_erase_of_mem inCore, isSeats, bigger]
    omega

/-! ## The entry loop is the entry walk over the target -/

/-- The loop lets an index enter exactly when it is in the top of the core's set with it.
-/
theorem HoldsTop.canEnterCore_eq (named : ∀ index, (rank index).2.2 = index)
    {state : BeaconState preset fork} {core : List ValidatorIndex} {X : Finset ValidatorIndex}
    {x : ValidatorIndex} (seats : 0 < config.CORE_SIZE.toNat)
    (holds : HoldsTop rank config.CORE_SIZE.toNat core X) (outside : x ∉ X)
    (ranks : ∀ index ∈ insert x X, getCoreRank state epoch index = .ok (rank index)) :
    canEnterCore config state epoch core x =
      .ok (decide (ranksBelow rank X x < config.CORE_SIZE.toNat)) := by
  have inX : ∀ index ∈ core, index ∈ X := fun index member =>
    (Finset.mem_filter.mp (holds.2.1 ▸ List.mem_toFinset.mpr member :
      index ∈ topSeats rank _ X)).1
  by_cases free : core.length < config.CORE_SIZE.toNat
  · rw [canEnterCore_of_lt free]
    have small : X.card < config.CORE_SIZE.toNat := by
      have := holds.2.2
      have := Nat.min_le_left config.CORE_SIZE.toNat X.card
      omega
    have : ranksBelow rank X x ≤ X.card := Finset.card_filter_le _ _
    simp only [Except.ok.injEq]
    exact (decide_eq_true (by omega)).symm
  · have full := Nat.le_of_not_lt free
    obtain ⟨lowest, lowestOk, inCore, last⟩ := getLowestBalanceCoreValidator_last named
      (fun index member => ranks index (Finset.mem_insert_of_mem (inX index member)))
      (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le seats full))
    rw [canEnterCore_of_le full lowestOk (ranks x (Finset.mem_insert_self x X))
      (ranks lowest (Finset.mem_insert_of_mem (inX lowest inCore)))]
    have iff := holds.rankLt_lowest_iff named full inCore last outside
    unfold RankLt at iff
    simp only [Except.ok.injEq]
    by_cases enters : coreRankBefore (rank x) (rank lowest) = true
    · rw [enters]; exact (decide_eq_true (iff.mp enters)).symm
    · rw [Bool.not_eq_true] at enters
      rw [enters]
      exact (decide_eq_false fun few => by simp [iff.mpr few] at enters).symm

/-- Entering the loop's core keeps it the top of its set with the entrant. -/
theorem HoldsTop.enterCore (named : ∀ index, (rank index).2.2 = index)
    {state : BeaconState preset fork} {core : List ValidatorIndex} {X : Finset ValidatorIndex}
    {x : ValidatorIndex} (seats : 0 < config.CORE_SIZE.toNat)
    (holds : HoldsTop rank config.CORE_SIZE.toNat core X) (outside : x ∉ X)
    (ranks : ∀ index ∈ insert x X, getCoreRank state epoch index = .ok (rank index))
    (enters : ranksBelow rank X x < config.CORE_SIZE.toNat) :
    ∃ core', enterCore config state epoch core x = .ok core' ∧
      HoldsTop rank config.CORE_SIZE.toNat core' (insert x X) := by
  have inX : ∀ index ∈ core, index ∈ X := fun index member =>
    (Finset.mem_filter.mp (holds.2.1 ▸ List.mem_toFinset.mpr member :
      index ∈ topSeats rank _ X)).1
  by_cases free : core.length < config.CORE_SIZE.toNat
  · exact ⟨_, enterCore_of_lt free, holds.insert_of_lt free outside⟩
  · have full := Nat.le_of_not_lt free
    obtain ⟨lowest, lowestOk, inCore, last⟩ := getLowestBalanceCoreValidator_last named
      (fun index member => ranks index (Finset.mem_insert_of_mem (inX index member)))
      (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le seats full))
    exact ⟨_, enterCore_of_le full lowestOk, holds.insert_of_le named full inCore last outside
      ((holds.rankLt_lowest_iff named full inCore last outside).mpr enters)⟩

/-- A read rank reads the effective balance. -/
theorem effectiveBalanceAt_of_getCoreRank {state : BeaconState preset fork} {index : ValidatorIndex}
    {r : Gwei × Nat × ValidatorIndex} (read : getCoreRank state epoch index = .ok r) :
    ∃ balance, effectiveBalanceAt state index = .ok balance := by
  unfold getCoreRank at read
  obtain ⟨balance, balanceOk, -⟩ := bind_ok_iff.mp read
  exact ⟨balance, balanceOk⟩

/-- The entry loop over entrants sorted by rank is the entry walk over the target.

The target holds the entrants in the top `CORE_SIZE` of a set `T`.

The loop starts from a core that holds the top of a set `X`, and `T` is `X` with the entrants.

It returns the core that holds the top of `X` with the entrants the walk admits.

It keeps the budget left when an entrant of the target waits, and 0 otherwise. -/
theorem admitEntrants_of_fundCoreEntrants (named : ∀ index, (rank index).2.2 = index)
    {state : BeaconState preset fork} (seats : 0 < config.CORE_SIZE.toNat)
    {T : Finset ValidatorIndex}
    (ranks : ∀ index ∈ T, getCoreRank state epoch index = .ok (rank index)) :
    ∀ {entrants : List ValidatorIndex} {X : Finset ValidatorIndex} {core : List ValidatorIndex}
      {budget left : Gwei} {admitted : List ValidatorIndex},
      entrants.Pairwise (RankLt rank) → (∀ x ∈ entrants, x ∉ X) → X ∪ entrants.toFinset = T →
      HoldsTop rank config.CORE_SIZE.toNat core X →
      fundCoreEntrants state (entrants.takeWhile
        fun x => decide (ranksBelow rank T x < config.CORE_SIZE.toNat)) budget =
        .ok (admitted, left) →
      ∃ core', admitEntrants config state epoch core entrants budget =
        .ok (core', if admitted.length < (entrants.takeWhile
          fun x => decide (ranksBelow rank T x < config.CORE_SIZE.toNat)).length then left
          else 0) ∧
        HoldsTop rank config.CORE_SIZE.toNat core' (X ∪ admitted.toFinset)
  | [], X, core, budget, left, admitted, _, _, _, holds, funded => by
    simp only [List.takeWhile_nil, fundCoreEntrants, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at funded
    obtain ⟨rfl, rfl⟩ := funded
    exact ⟨core, by simp [admitEntrants, pure, Except.pure], by simpa using holds⟩
  | x :: rest, X, core, budget, left, admitted, sorted, outside, union, holds, funded => by
    rw [List.pairwise_cons] at sorted
    have xOut := outside x List.mem_cons_self
    have rankIn : ∀ index ∈ insert x X, getCoreRank state epoch index = .ok (rank index) :=
      fun index member => ranks index (union ▸ by
        rcases Finset.mem_insert.mp member with rfl | inX
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self)
        · exact Finset.mem_union_left _ inX)
    -- Of `T`, only members of `X` rank before `x`: the other entrants rank after it.
    have below : ranksBelow rank T x = ranksBelow rank X x := by
      unfold ranksBelow
      congr 1
      ext y
      rw [Finset.mem_filter, Finset.mem_filter, ← union, Finset.mem_union, List.mem_toFinset,
        List.mem_cons]
      constructor
      · rintro ⟨inX | rfl | inRest, lt⟩
        · exact ⟨inX, lt⟩
        · exact absurd lt (rankLt_irrefl y)
        · exact absurd lt (rankLt_asymm (sorted.1 y inRest))
      · rintro ⟨inX, lt⟩
        exact ⟨.inl inX, lt⟩
    have canOk := holds.canEnterCore_eq named seats xOut rankIn
    rw [← below] at canOk
    simp only [admitEntrants, bind, Except.bind, canOk]
    rw [List.takeWhile_cons] at funded ⊢
    by_cases enters : ranksBelow rank T x < config.CORE_SIZE.toNat
    case neg =>
      simp only [enters, decide_false, Bool.not_false, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at funded ⊢
      obtain ⟨rfl, rfl⟩ := funded
      exact ⟨core, by simp, by simpa using holds⟩
    simp only [enters, decide_true, Bool.not_true, ↓reduceIte] at funded ⊢
    obtain ⟨balance, balanceOk⟩ := effectiveBalanceAt_of_getCoreRank
      (rankIn x (Finset.mem_insert_self x X))
    simp only [fundCoreEntrants, balanceOk, bind, Except.bind] at funded
    simp only [balanceOk]
    by_cases waits : budget < balance
    · simp only [waits, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at funded ⊢
      obtain ⟨rfl, rfl⟩ := funded
      exact ⟨core, by simp, by simpa using holds⟩
    simp only [waits, ↓reduceIte] at funded ⊢
    split at funded
    · cases funded
    rename_i pair restOk
    obtain ⟨restAdmitted, restLeft⟩ := pair
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at funded
    obtain ⟨rfl, rfl⟩ := funded
    obtain ⟨entered, enteredOk, enteredHolds⟩ :=
      holds.enterCore named seats xOut rankIn (below ▸ enters)
    simp only [enteredOk]
    have restOut : ∀ y ∈ rest, y ∉ insert x X := fun y member inserted => by
      rcases Finset.mem_insert.mp inserted with rfl | inX
      · exact rankLt_irrefl y (sorted.1 y member)
      · exact outside y (List.mem_cons_of_mem _ member) inX
    have restUnion : insert x X ∪ rest.toFinset = T := by
      rw [← union]
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      tauto
    obtain ⟨final, finalOk, finalHolds⟩ :=
      admitEntrants_of_fundCoreEntrants named seats ranks sorted.2 restOut restUnion
        enteredHolds restOk
    refine ⟨final, ?_, ?_⟩
    · rw [finalOk]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_lt_add_iff_right]
    · convert finalHolds using 1
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      tauto

end Ranked

/-! ## The two core updates agree -/

/-- The rank that `getCoreRank` reads, or a rank naming the index where the read fails. -/
def readRank (state : BeaconState preset fork) (epoch : Epoch) (index : ValidatorIndex) :
    Gwei × Nat × ValidatorIndex :=
  match getCoreRank state epoch index with
  | .ok rank => rank
  | .error _ => (0, 0, index)

theorem readRank_named (state : BeaconState preset fork) (epoch : Epoch) (index : ValidatorIndex) :
    (readRank state epoch index).2.2 = index := by
  unfold readRank
  split
  · rename_i read; exact getCoreRank_index read
  · rfl

/-- A sort that succeeds read the rank of each index it sorted. -/
theorem ranks_of_sortByCoreRank {state : BeaconState preset fork}
    {indices sorted : List ValidatorIndex}
    (computed : sortByCoreRank state epoch indices = .ok sorted) :
    ∀ index ∈ indices, getCoreRank state epoch index = .ok (readRank state epoch index) := by
  unfold sortByCoreRank at computed
  obtain ⟨ranked, rankedOk, -⟩ := bind_ok_iff.mp computed
  intro index member
  obtain ⟨rank, read⟩ := mapM_ok_of_mem rankedOk index member
  rw [read]
  simp [readRank, read]

/-- A filter map whose steps keep an element or drop it is a filter. -/
theorem filterMap_eq_filter {g : ValidatorIndex → Option ValidatorIndex} :
    ∀ {list : List ValidatorIndex}, (∀ x ∈ list, g x = none ∨ g x = some x) →
      list.filterMap g = list.filter fun x => (g x).isSome
  | [], _ => rfl
  | x :: rest, each => by
    have tail := filterMap_eq_filter fun y member => each y (List.mem_cons_of_mem _ member)
    rcases each x List.mem_cons_self with none | some
    · simp [none, tail]
    · simp [some, tail]

/-- Whether the registry entry of an index has not started to exit. -/
def notExiting (state : BeaconState preset fork) (index : ValidatorIndex) : Bool :=
  match getValidator state index with
  | .ok validator => validator.exitEpoch == FAR_FUTURE_EPOCH
  | .error _ => false

/-- The candidates that are not exiting, as the core update reads them, are a filter.

Each candidate is in the registry. -/
theorem nonExiting_eq {state : BeaconState preset fork}
    {candidates nonExiting : List ValidatorIndex}
    (computed : candidates.filterMapM (fun index => do
      return if (← getValidator state index).exitEpoch == FAR_FUTURE_EPOCH then some index
        else none : ValidatorIndex → Except AccessorError (Option ValidatorIndex)) =
      .ok nonExiting) :
    nonExiting = candidates.filter (notExiting state) ∧
      ∀ index ∈ candidates, ∃ validator, getValidator state index = .ok validator := by
  obtain ⟨each, rfl⟩ := filterMapM_except_ok computed
  have step : ∀ x ∈ candidates, ∃ validator, getValidator state x = .ok validator ∧
      exceptValue (fun index => do
        return if (← getValidator state index).exitEpoch == FAR_FUTURE_EPOCH then some index
          else none : ValidatorIndex → Except AccessorError (Option ValidatorIndex)) x =
        if validator.exitEpoch == FAR_FUTURE_EPOCH then some x else none := by
    intro x member
    have read := each x member
    generalize exceptValue _ x = value at read ⊢
    simp only [bind, Except.bind] at read
    split at read
    · cases read
    rename_i validator found
    simp only [pure, Except.pure, Except.ok.injEq] at read
    exact ⟨validator, found, read.symm⟩
  refine ⟨?_, fun x member => (step x member).imp fun _ found => found.1⟩
  rw [filterMap_eq_filter fun x member => by
    obtain ⟨validator, -, value⟩ := step x member
    rw [value]; split <;> simp]
  refine List.filter_congr fun x member => ?_
  obtain ⟨validator, found, value⟩ := step x member
  rw [value, notExiting, found]
  split <;> simp_all

/-- A filter map in `Except` whose steps each return a value is the filter map of those values. -/
theorem filterMapM_eq_ok_filterMap {f : ValidatorIndex → Except AccessorError
    (Option (Gwei × Nat × ValidatorIndex))}
    {g : ValidatorIndex → Option (Gwei × Nat × ValidatorIndex)}
    {list : List ValidatorIndex} (each : ∀ x ∈ list, f x = .ok (g x)) :
    list.filterMapM f = .ok (list.filterMap g) := by
  obtain ⟨out, outOk⟩ := filterMapM_ok_of_forall fun x member => ⟨g x, each x member⟩
  rw [outOk, eq_filterMap_of_filterMapM_ok (fun x member y read => by
    rw [each x member] at read; exact Except.ok.inj read) outOk]

/-- A filter map of a test is the map of the filter. -/
theorem filterMap_ite_eq (keep : ValidatorIndex → Bool)
    (value : ValidatorIndex → Gwei × Nat × ValidatorIndex) :
    ∀ list : List ValidatorIndex,
      list.filterMap (fun x => if keep x = true then some (value x) else none) =
        (list.filter keep).map value
  | [] => rfl
  | x :: rest => by
    rw [List.filterMap_cons, List.filter_cons, filterMap_ite_eq keep value rest]
    by_cases kept : keep x = true <;> simp [kept]

/-- The loop's entrants are the sort of the candidates outside the core that are not exiting. -/
theorem getCoreEntrants_eq {state : BeaconState preset fork} {core candidates : List ValidatorIndex}
    (valid : ∀ index ∈ candidates, ∃ validator, getValidator state index = .ok validator)
    (ranks : ∀ index ∈ candidates.filter (fun x => !core.contains x && notExiting state x),
      getCoreRank state epoch index = .ok (readRank state epoch index)) :
    getCoreEntrants state epoch core candidates =
      sortByCoreRank state epoch (candidates.filter fun x => !core.contains x && notExiting state x)
    := by
  unfold getCoreEntrants sortByCoreRank
  rw [mapM_eq_ok_map ranks]
  rw [filterMapM_eq_ok_filterMap (g := fun x => if (!core.contains x && notExiting state x) = true
    then some (readRank state epoch x) else none)]
  · congr 3
    exact filterMap_ite_eq _ _ _
  intro x member
  by_cases inCore : x ∈ core
  · simp [inCore, pure, Except.pure]
  obtain ⟨validator, found⟩ := valid x member
  by_cases stays : validator.exitEpoch = FAR_FUTURE_EPOCH
  · have read := ranks x (List.mem_filter.mpr ⟨member, by simp [inCore, notExiting, found, stays]⟩)
    unfold getCoreRank effectiveBalanceAt at read
    simp only [found, bind, Except.bind, pure, Except.pure] at read
    simp [inCore, found, stays, notExiting, read, bind, Except.bind, pure, Except.pure]
  · simp [inCore, found, stays, notExiting, bind, Except.bind, pure, Except.pure]

/-- A list without repeats keeps all its members through `eraseDups`. -/
theorem eraseDups_of_nodup : ∀ {list : List ValidatorIndex}, list.Nodup → list.eraseDups = list
  | [], _ => rfl
  | a :: rest, nodup => by
    rw [List.nodup_cons] at nodup
    rw [List.eraseDups_cons, List.filter_eq_self.mpr fun b member => by
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
      exact fun same => nodup.1 (same ▸ member)]
    rw [eraseDups_of_nodup nodup.2]
termination_by list => list.length

/-- A filter of a list without repeats keeps all its members through `eraseDups`. -/
theorem filter_eraseDups_of_nodup {list : List ValidatorIndex} (nodup : list.Nodup)
    (keep : ValidatorIndex → Bool) : (list.filter keep).eraseDups = list.filter keep :=
  eraseDups_of_nodup (nodup.filter _)

/-- **The core update of spec 4f23e3e64 is the entry loop**, for a core within `CORE_SIZE`.

When `computeCoreIndicesFrom` succeeds, `updateCore` succeeds with the same state.

Its core has the same members.

Since spec 6a19d9df1 the new core is in rank order, and the loop's in index order.

During a leak the new core keeps the previous core's order.

It needs candidates that repeat no index, as `get_attesting_candidates` returns.

It needs stored sets that repeat none.

The spec sums `departed` over the list, and the loop once per index.

It needs a nonzero `CORE_SIZE`: with no seat, the loop raises on an entrant.

The walk admits no one there. -/
theorem computeCoreIndicesFrom_eq_updateCore {state after : BeaconState preset fork}
    {pq : .pq ≤ fork} {candidates core : List ValidatorIndex} (distinct : candidates.Nodup)
    (seats : 0 < config.CORE_SIZE.toNat)
    (small : ∀ previousEpoch previous, liftArith (subChecked epoch 1) = .ok previousEpoch →
      getAttestingSet state pq previousEpoch = .ok previous →
        previous.core.data.size ≤ config.CORE_SIZE.toNat)
    (stored : AttestingSetsNodup state)
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core)) :
    ∃ loopCore, updateCore config state pq epoch candidates = .ok (after, loopCore) ∧
      ∀ index, index ∈ loopCore ↔ index ∈ core := by
  unfold computeCoreIndicesFrom at computed
  unfold updateCore
  obtain ⟨previousEpoch, previousEpochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨previous, previousOk, computed⟩ := bind_ok_iff.mp computed
  have fits := small previousEpoch previous previousEpochOk previousOk
  rw [previousEpochOk, ok_bind, previousOk, ok_bind]
  dsimp only at computed ⊢
  -- The loop sums the departed balance once per index; the stored core repeats none.
  have previousNodup : previous.core.data.toList.Nodup :=
    ((List.mergeSort_perm _ _).nodup_iff.mp (stored pq previousEpoch previous previousOk)).sublist
      (List.sublist_append_left _ _)
  rw [filter_eraseDups_of_nodup previousNodup]
  obtain ⟨departed, departedOk, computed⟩ := bind_ok_iff.mp computed
  rw [departedOk, ok_bind]
  obtain ⟨leak, leakOk, computed⟩ := bind_ok_iff.mp computed
  rw [leakOk, ok_bind]
  split at computed
  · rename_i bank
    simp only [bank, ↓reduceIte]
    obtain ⟨banked, bankedOk, computed⟩ := bind_ok_iff.mp computed
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    refine ⟨_, by rw [bankedOk, ok_bind]; rfl, fun index => ?_⟩
    rw [(List.mergeSort_perm _ _).mem_iff, List.mem_filter, List.mem_eraseDups, List.mem_filter]
    simp only [List.contains_iff_mem, List.mem_eraseDups, List.mem_filter]
    tauto
  rename_i admits
  simp only [admits, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨churn, churnOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨withChurn, withChurnOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨budget, budgetOk, computed⟩ := bind_ok_iff.mp computed
  rw [churnOk, ok_bind, withChurnOk, ok_bind, budgetOk, ok_bind]
  obtain ⟨nonExiting, nonExitingOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨sorted, sortedOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨admitted, left⟩, admittedOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ranked, rankedOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
  obtain ⟨rfl, rfl⟩ := computed
  set kept := (previous.core.data.toList.filter (candidates.contains ·)).eraseDups with keptEq
  have keptNodup : kept.Nodup := nodup_eraseDups _
  have keptSmall : kept.length ≤ config.CORE_SIZE.toNat := by
    have := (keptNodup.subperm (l₂ := previous.core.data.toList) fun x member =>
      (List.mem_filter.mp (List.mem_eraseDups.mp member)).1).length_le
    simp only [Array.length_toList] at this
    omega
  have keptIn : ∀ x ∈ kept, x ∈ candidates := fun x member => by
    simpa using (List.mem_filter.mp (List.mem_eraseDups.mp member)).2
  set rank := readRank state epoch with rankEq
  have named := readRank_named state epoch
  obtain ⟨nonExitingEq, valid⟩ := nonExiting_eq nonExitingOk
  set eligible := kept ++ nonExiting.filter (!kept.contains ·) with eligibleEq
  have ranks := ranks_of_sortByCoreRank sortedOk
  set entrants := candidates.filter fun x => !kept.contains x && notExiting state x
  have memEntrants : ∀ x, x ∈ entrants ↔ x ∈ candidates ∧ x ∉ kept ∧ notExiting state x := by
    intro x
    simp [entrants, Bool.and_eq_true]
  have memEligible : ∀ x, x ∈ eligible ↔ x ∈ kept ∨ x ∈ entrants := by
    intro x
    rw [memEntrants, eligibleEq, List.mem_append, List.mem_filter, nonExitingEq, List.mem_filter]
    by_cases inKept : x ∈ kept <;> simp [inKept]
  have eligibleNodup : eligible.Nodup := by
    refine List.nodup_append.mpr ⟨keptNodup, ?_, ?_⟩
    · rw [nonExitingEq]; exact (distinct.filter _).filter _
    · intro a inKept b inRest same
      subst same
      have := (List.mem_filter.mp inRest).2
      simp [inKept] at this
  have entrantRanks : ∀ x ∈ entrants, getCoreRank state epoch x = .ok (rank x) :=
    fun x member => ranks x ((memEligible x).mpr (.inr member))
  obtain ⟨sortedEntrants, entrantsOk, entrantsSorted, entrantsPerm⟩ :=
    sortByCoreRank_sorted named entrantRanks (distinct.filter _)
  rw [getCoreEntrants_eq valid entrantRanks, entrantsOk, ok_bind]
  obtain ⟨sorted', sortedOk', sortedSorted, sortedPerm⟩ :=
    sortByCoreRank_sorted named ranks eligibleNodup
  obtain rfl : sorted = sorted' := Except.ok.inj (sortedOk.symm.trans sortedOk')
  set T := eligible.toFinset with TEq
  have sortedSet : sorted.toFinset = T := List.toFinset_eq_of_perm _ _ sortedPerm
  -- The target's validators outside the core are the loop's first entrants.
  have walked : (sorted.take config.CORE_SIZE.toNat).filter (!kept.contains ·) =
      sortedEntrants.takeWhile fun x => decide (ranksBelow rank T x < config.CORE_SIZE.toNat) := by
    refine eq_of_pairwise_of_mem_iff (r := RankLt rank) (fun _ _ => rankLt_asymm)
      (sortedSorted.sublist ((List.filter_sublist).trans (List.take_sublist _ _)))
      (entrantsSorted.sublist (List.takeWhile_prefix _).sublist) fun x => ?_
    rw [mem_takeWhile_iff (r := RankLt rank) (fun a b lt keeps => by
      simp only [decide_eq_true_eq] at keeps ⊢
      exact Nat.lt_of_le_of_lt (ranksBelow_mono lt) keeps) entrantsSorted,
      List.mem_filter, mem_take_iff_topSeats sortedSorted, sortedSet, topSeats,
      Finset.mem_filter, entrantsPerm.mem_iff, TEq, List.mem_toFinset, memEligible]
    by_cases inKept : x ∈ kept
    · have : x ∉ entrants := fun member => ((memEntrants x).mp member).2.1 inKept
      simp [inKept, this]
    · simp [inKept]
      exact fun _ => Iff.rfl
  rw [walked] at admittedOk
  have union : kept.toFinset ∪ sortedEntrants.toFinset = T := by
    ext x
    rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, entrantsPerm.mem_iff, TEq,
      List.mem_toFinset, memEligible]
  have outside : ∀ x ∈ sortedEntrants, x ∉ kept.toFinset := fun x member inKept =>
    ((memEntrants x).mp (entrantsPerm.mem_iff.mp member)).2.1 (List.mem_toFinset.mp inKept)
  have holds : HoldsTop rank config.CORE_SIZE.toNat kept kept.toFinset := by
    have card := List.toFinset_card_of_nodup keptNodup
    refine ⟨keptNodup, (topSeats_of_card_le (by omega)).symm, ?_⟩
    rw [card]
    omega
  obtain ⟨final, finalOk, finalHolds⟩ := admitEntrants_of_fundCoreEntrants named seats
    (T := T) (fun x member => ranks x (List.mem_toFinset.mp member)) entrantsSorted outside
    union holds admittedOk
  refine ⟨final.mergeSort, ?_, ?_⟩
  · rw [finalOk, ok_bind, walked]
    rfl
  -- The admitted entrants are entrants: apart from the core, and without repeats.
  have admittedPrefix := fundCoreEntrants_prefix admittedOk
  have admittedIn : ∀ x ∈ admitted, x ∈ sortedEntrants := fun x member =>
    (List.takeWhile_prefix _).subset (admittedPrefix.subset member)
  have joinedNodup : (kept ++ admitted).Nodup := by
    refine List.nodup_append.mpr ⟨keptNodup, ?_, fun a inKept b inAdmitted same =>
      outside b (admittedIn b inAdmitted) (same ▸ List.mem_toFinset.mpr inKept)⟩
    exact ((entrantsPerm.nodup_iff.mpr (distinct.filter _)).sublist
      (List.takeWhile_prefix _).sublist).sublist admittedPrefix.sublist
  obtain ⟨ranked', rankedOk', rankedSorted, rankedPerm⟩ := sortByCoreRank_sorted named
    (fun x member => by
      rcases List.mem_append.mp member with inKept | inAdmitted
      · exact ranks x ((memEligible x).mpr (.inl inKept))
      · exact entrantRanks x (entrantsPerm.mem_iff.mp (admittedIn x inAdmitted)))
    joinedNodup
  obtain rfl : ranked = ranked' := Except.ok.inj (rankedOk.symm.trans rankedOk')
  intro x
  rw [(List.mergeSort_perm _ _).mem_iff, mem_take_iff_topSeats rankedSorted,
    List.toFinset_eq_of_perm _ _ rankedPerm, List.toFinset_append, ← finalHolds.2.1,
    List.mem_toFinset]

/-- With no seat and an empty previous core, the core update keeps no budget.

No entrant is in the target, so none waits. -/
theorem computeCoreIndicesFrom_no_seats {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {candidates core : List ValidatorIndex} (noSeats : config.CORE_SIZE.toNat = 0)
    (small : ∀ previousEpoch previous, liftArith (subChecked epoch 1) = .ok previousEpoch →
      getAttestingSet state pq previousEpoch = .ok previous →
        previous.core.data.size ≤ config.CORE_SIZE.toNat)
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core)) :
    (after.coreEntryBalance pq).toNat = 0 := by
  unfold computeCoreIndicesFrom at computed
  obtain ⟨previousEpoch, previousEpochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨previous, previousOk, computed⟩ := bind_ok_iff.mp computed
  have empty : previous.core.data.toList = [] := by
    have := small previousEpoch previous previousEpochOk previousOk
    rw [noSeats] at this
    exact List.eq_nil_of_length_eq_zero (by simpa using this)
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · rename_i bank
    simp [empty] at bank
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨admitted, left⟩, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
  obtain ⟨rfl, -⟩ := computed
  show (if _ then left else 0 : Gwei).toNat = 0
  rw [ite_eq_right_iff.mpr (fun short => absurd short (by simp [noSeats]))]
  rfl

end EthLib.Consensus
