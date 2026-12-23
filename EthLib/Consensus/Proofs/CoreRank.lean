module

public import EthLib.Consensus.Proofs.AttestingSetUpdate
public import Mathlib.Data.Finset.Basic
import EthLib.Base.Proofs.MapM

/-!
# Proofs: the core rank order

`get_core_rank` orders by effective balance deficit, then a seeded tie, then index.

`coreRankBefore` compares two ranks.

`sortByCoreRank` sorts strictly by it.

In a list sorted strictly by rank, each of its first `n` members ranks before each later member.

The core update reads this through its target.

The target is the first `CORE_SIZE` of the sorted eligible validators.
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

section Ranked

variable (rank : ValidatorIndex → Gwei × Nat × ValidatorIndex)

/-- One index ranks before another. -/
def RankLt (a b : ValidatorIndex) : Prop := coreRankBefore (rank a) (rank b) = true

instance : DecidableRel (RankLt rank) := fun _ _ => by unfold RankLt; infer_instance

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


/-- `sortByCoreRank` sorts strictly by rank, when it reads the ranks that `rank` gives. -/
theorem sortByCoreRank_sorted (named : ∀ index, (rank index).2.2 = index)
    {state : BeaconState preset fork} {indices : List ValidatorIndex}
    (ranks : ∀ index ∈ indices, getCoreRank state epoch index = .ok (rank index))
    (distinct : indices.Nodup) :
    ∃ sorted, sortByCoreRank state epoch indices = .ok sorted ∧
      sorted.Pairwise (RankLt rank) ∧ sorted.Perm indices := by
  have rankedOk := mapM_eq_ok_map ranks
  refine ⟨_, by unfold sortByCoreRank; rw [rankedOk]; rfl, ?_⟩
  set merged := Base.mergeSort (indices.map rank) fun a b => !coreRankBefore b a
  have perm : merged.Perm (indices.map rank) := Base.mergeSort_perm _ _
  have names : (indices.map rank).map (·.2.2) = indices := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id indices]
    exact List.map_congr_left fun index _ => named index
  have sortedPerm : (merged.map (·.2.2)).Perm indices := names ▸ perm.map _
  refine ⟨?_, sortedPerm⟩
  have ordered : merged.Pairwise fun a b => (!coreRankBefore b a) = true :=
    Base.pairwise_mergeSort (fun a b c first second => by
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

end Ranked

/-- In a list sorted by a relation, each of its first `n` members is related to each later one.
-/
theorem pairwise_of_mem_take {r : ValidatorIndex → ValidatorIndex → Prop}
    {sorted : List ValidatorIndex} (ordered : sorted.Pairwise r) {n : Nat} {x y : ValidatorIndex}
    (first : x ∈ sorted.take n) (inList : y ∈ sorted) (later : y ∉ sorted.take n) : r x y := by
  rw [← List.take_append_drop n sorted] at ordered inList
  rcases List.mem_append.mp inList with early | late
  · exact absurd early later
  · exact (List.pairwise_append.mp ordered).2.2 x first y late

/-- In a list sorted strictly by rank, a member ranking before one of its first `n` is among them.
-/
theorem mem_take_of_rankLt {rank : ValidatorIndex → Gwei × Nat × ValidatorIndex}
    {sorted : List ValidatorIndex} (ordered : sorted.Pairwise (RankLt rank)) {n : Nat}
    {x y : ValidatorIndex} (first : y ∈ sorted.take n) (inList : x ∈ sorted)
    (before : RankLt rank x y) : x ∈ sorted.take n := by
  by_contra later
  exact rankLt_asymm before (pairwise_of_mem_take ordered first inList later)

/-- A sort that succeeds on indices without repeats sorts strictly by the ranks it read. -/
theorem sortByCoreRank_pairwise {state : BeaconState preset fork}
    {indices sorted : List ValidatorIndex} (distinct : indices.Nodup)
    (computed : sortByCoreRank state epoch indices = .ok sorted) :
    sorted.Pairwise (RankLt (readRank state epoch)) := by
  obtain ⟨sorted', sortedOk, ordered, -⟩ := sortByCoreRank_sorted (readRank_named state epoch)
    (ranks_of_sortByCoreRank computed) distinct
  rw [computed, Except.ok.injEq] at sortedOk
  exact sortedOk ▸ ordered

/-- A rank that `getCoreRank` reads is the balance deficit.

So a smaller deficit is a larger effective balance.
-/
theorem rank_deficit {state : BeaconState preset fork} {index : ValidatorIndex}
    {rank : Gwei × Nat × ValidatorIndex} (read : getCoreRank state epoch index = .ok rank) :
    rank.1.toNat + effectiveBalanceNat state index =
      preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
  unfold getCoreRank at read
  obtain ⟨balance, balanceOk, read⟩ := bind_ok_iff.mp read
  unfold coreRank at read
  obtain ⟨_, -, read⟩ := bind_ok_iff.mp read
  obtain ⟨deficit, diff, read⟩ := bind_ok_iff.mp read
  cases read
  simp only [liftArith, mapError_ok_iff, subChecked_ok_iff] at diff
  simp only [effectiveBalanceNat, balanceOk]
  -- The deficit is the Izar maximum less the effective balance, as in izar/beacon-chain.md:2159.
  --
  -- The checked subtraction succeeded, so the effective balance is at most that maximum.
  omega

/-- A validator that ranks before another, by the ranks both read, weighs at least as much. -/
theorem effectiveBalanceNat_le_of_rankLt {state : BeaconState preset fork} {a b : ValidatorIndex}
    (readA : getCoreRank state epoch a = .ok (readRank state epoch a))
    (readB : getCoreRank state epoch b = .ok (readRank state epoch b))
    (before : RankLt (readRank state epoch) a b) :
    effectiveBalanceNat state b ≤ effectiveBalanceNat state a := by
  have da := rank_deficit readA
  have db := rank_deficit readB
  have := (coreRankBefore_iff _ _).mp before
  omega

end EthLib.Consensus
