module

public import EthLib.Consensus.Proofs.Transition.PqDeposits
public import EthLib.Consensus.Proofs.Transition.AttesterRecordsWellFormed
import EthLib.Consensus.Proofs.Transition.AttesterRecords
import EthLib.Base.Proofs.MapM

/-!
# Proofs: a replaced seat holder weighs at most its replacer's booking

From PQ a handover moves a validator into the attesting set.

It ends the record of a seat holder at the epoch that the move books in the consolidation queue.

The move books the seat balance of the entering validator.

The seat updates of an epoch are the only path that replaces a holder.

There the replaced holder's effective balance is at most the booked seat balance.

Both are read in the state that runs the replacement.

The replaced holder is outside the top seat candidates, and the entering one is inside them.

The ranking orders by effective balance from the largest.

A holder that is not a candidate is below `MIN_ACTIVATION_BALANCE`, which every candidate reaches.

The seat balance is at least the effective balance.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config}

/-- The effective balance of a position, or `0` past the registry. -/
def effectiveAtIndex (state : BeaconState preset fork) (index : ValidatorIndex) : Gwei :=
  (state.validators.data[index.toNat]?.map (·.effectiveBalance)).getD 0

/-! ## The ranking of the seat candidates -/

/-- The comparison of the ranking.

It orders by effective balance from the largest, then holders first, then the lowest index first.
-/
private def rankLe {α : Type} (effective : α → Gwei) (holder : α → Bool)
    (index : α → ValidatorIndex) (i j : α) : Bool :=
  if effective i != effective j then effective j < effective i
  else if holder i != holder j then holder i
  else index i ≤ index j

private theorem rankLe_iff {α : Type} {effective : α → Gwei} {holder : α → Bool}
    {index : α → ValidatorIndex} {i j : α} :
    rankLe effective holder index i j = true ↔ ((effective j).toNat < (effective i).toNat ∨
      (effective i).toNat = (effective j).toNat ∧ (holder i = true ∧ holder j = false ∨
        holder i = holder j ∧ (index i).toNat ≤ (index j).toNat)) := by
  unfold rankLe
  by_cases e : (effective i).toNat = (effective j).toNat
  · have e' : effective i = effective j := UInt64.toNat_inj.mp e
    cases hi : holder i <;> cases hj : holder j <;> simp [e', UInt64.le_iff_toNat_le]
  · have e' : effective i ≠ effective j := fun h => e (congrArg _ h)
    simp [e', e, UInt64.lt_iff_toNat_lt]

private theorem rankLe_trans {α : Type} {effective : α → Gwei} {holder : α → Bool}
    {index : α → ValidatorIndex} (a b c : α) (one : rankLe effective holder index a b = true)
    (two : rankLe effective holder index b c = true) :
    rankLe effective holder index a c = true := by
  rw [rankLe_iff] at one two ⊢
  cases ha : holder a <;> cases hb : holder b <;> cases hc : holder c <;>
    simp only [ha, hb, hc, Bool.true_eq_false, Bool.false_eq_true, false_and, and_false,
      true_and, and_true, false_or, or_false] at one two ⊢ <;> omega

private theorem rankLe_total {α : Type} {effective : α → Gwei} {holder : α → Bool}
    {index : α → ValidatorIndex} (a b : α) :
    (rankLe effective holder index a b || rankLe effective holder index b a) = true := by
  rw [Bool.or_eq_true, rankLe_iff, rankLe_iff]
  cases ha : holder a <;> cases hb : holder b <;> simp <;> omega

/-- The top seat candidates are a prefix of the seat candidates in the order of `rankLe`.

Each candidate is a validator of the registry with its position. -/
private theorem getTopSeatCandidates_eq {pq : .pq ≤ fork} (state : BeaconState preset fork) :
    ∃ seats, getTopSeatCandidates config state pq =
      (((state.validators.data.toList.zipIdx.filter fun entry =>
        isSeatCandidate state pq entry.2.toUInt64).mergeSort
          (rankLe (·.1.effectiveBalance) ((getSeatHolders state pq).contains ·.2.toUInt64)
            (·.2.toUInt64))).take seats).map (·.2.toUInt64) :=
  ⟨_, rfl⟩

/-- A seat candidate outside the top set has at most the effective balance of each top member.

The registry has at most `2 ^ 64` validators, so each position is an index. -/
theorem effectiveAtIndex_le_of_top {pq : .pq ≤ fork} {state : BeaconState preset fork}
    {a b : ValidatorIndex} (indexable : state.validators.data.size ≤ 2 ^ 64)
    (top : a ∈ getTopSeatCandidates config state pq)
    (inside : b.toNat < state.validators.data.size)
    (candidate : isSeatCandidate state pq b = true)
    (outside : b ∉ getTopSeatCandidates config state pq) :
    effectiveAtIndex state b ≤ effectiveAtIndex state a := by
  obtain ⟨seats, eq⟩ := getTopSeatCandidates_eq (config := config) (pq := pq) state
  rw [eq] at top outside
  set ranked := (state.validators.data.toList.zipIdx.filter fun entry =>
        isSeatCandidate state pq entry.2.toUInt64).mergeSort
          (rankLe (·.1.effectiveBalance) ((getSeatHolders state pq).contains ·.2.toUInt64)
            (·.2.toUInt64))
  obtain ⟨⟨va, na⟩, takenA, sameA⟩ := List.mem_map.mp top
  -- The entry of `b` is a candidate that the top set leaves out.
  have bRead : state.validators.data[b.toNat]? = some state.validators.data[b.toNat] :=
    Array.getElem?_eq_getElem inside
  let entryB : Validator × Nat := (state.validators.data[b.toNat], b.toNat)
  have bIdx : b.toNat.toUInt64 = b := by simp
  have inRanked : entryB ∈ ranked := by
    refine (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_filter.mpr ⟨?_, ?_⟩)
    · rw [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList]
      exact bRead
    · simpa [entryB, bIdx] using candidate
  have dropped : entryB ∈ ranked.drop seats := by
    rw [← List.take_append_drop seats ranked] at inRanked
    refine (List.mem_append.mp inRanked).resolve_left fun taken => outside ?_
    exact List.mem_map.mpr ⟨entryB, taken, bIdx⟩
  have sorted := List.pairwise_mergeSort (le := rankLe (·.1.effectiveBalance)
    ((getSeatHolders state pq).contains ·.2.toUInt64) (·.2.toUInt64)) rankLe_trans rankLe_total
    (state.validators.data.toList.zipIdx.filter fun entry =>
      isSeatCandidate state pq entry.2.toUInt64)
  change List.Pairwise _ ranked at sorted
  rw [← List.take_append_drop seats ranked] at sorted
  have ordered := (List.pairwise_append.mp sorted).2.2 _ takenA _ dropped
  rw [rankLe_iff] at ordered
  -- Read both effective balances from the registry.
  have aMem := (List.mem_filter.mp (List.mem_mergeSort.mp (List.mem_of_mem_take takenA))).1
  rw [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] at aMem
  have aInside := (Array.getElem?_eq_some_iff.mp aMem).1
  have aNat : a.toNat = na := by
    rw [← sameA]
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have aEff : effectiveAtIndex state a = va.effectiveBalance := by
    simp only [effectiveAtIndex, aNat]
    simp only [aMem, Option.map_some, Option.getD_some]
  have bEff : effectiveAtIndex state b = state.validators.data[b.toNat].effectiveBalance := by
    simp only [effectiveAtIndex, bRead, Option.map_some, Option.getD_some]
  rw [aEff, bEff, UInt64.le_iff_toNat_le]
  simp only [entryB] at ordered
  omega

/-! ## Effective balances across the seat writes -/

/-- A move to the attesting set keeps every effective balance. -/
theorem effectiveAtIndex_moveToAttestingSet {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    {index : ValidatorIndex} {balance : Gwei} {epoch : Epoch}
    (moved : moveToAttestingSet config s pq index balance = .ok (t, epoch)) :
    effectiveAtIndex t = effectiveAtIndex s := by
  obtain ⟨v, found, written⟩ := moveToAttestingSet_validators moved
  funext i
  unfold effectiveAtIndex
  rw [written]
  split
  · rename_i at_
    rw [at_, found]
    split <;> rfl
  · rfl

/-- A replacement keeps every effective balance. -/
theorem effectiveAtIndex_replaceAttestingValidator {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} {replaced index : ValidatorIndex} {balance : Gwei}
    (replace : replaceAttestingValidator config s pq replaced index balance = .ok t) :
    effectiveAtIndex t = effectiveAtIndex s := by
  obtain ⟨m, b, recs, moved, rfl⟩ := replaceAttestingValidator_move replace
  exact (effectiveAtIndex_moveToAttestingSet moved : effectiveAtIndex m = _)

/-! ## The handovers of the seat updates -/

/-- A relation holds across the seat updates when it holds across each handover.

It must hold across each move to the attesting set.

It must also hold across each replacement whose replaced holder weighs at most the booked balance.
-/
theorem processSeatUpdates_of_booked
    (R : BeaconState preset fork → BeaconState preset fork → Prop)
    (refl : ∀ s, R s s) (trans : ∀ {s m t}, R s m → R m t → R s t)
    (move : ∀ {s t : BeaconState preset fork} {pq : .pq ≤ fork} {index : ValidatorIndex}
      {effectiveBalance : Gwei} {epoch : Epoch},
      moveToAttestingSet config s pq index effectiveBalance = .ok (t, epoch) → R s t)
    (replace : ∀ {s t : BeaconState preset fork} {pq : .pq ≤ fork}
      {replaced index : ValidatorIndex} {effectiveBalance : Gwei},
      effectiveAtIndex s replaced ≤ effectiveBalance →
      replaceAttestingValidator config s pq replaced index effectiveBalance = .ok t → R s t)
    {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    (indexable : state.validators.data.size ≤ 2 ^ 64)
    (computed : processSeatUpdates config state pq = .ok after) :
    R state after := by
  unfold processSeatUpdates at computed
  obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · cases computed
    exact refl _
  obtain ⟨outside, outsideOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨seated, seatedOk, replacedOk⟩ := bind_ok_iff.mp computed
  -- The invariant: the relation from the start, with the start's effective balances.
  let P := fun s : BeaconState preset fork =>
    R state s ∧ effectiveAtIndex s = effectiveAtIndex state
  have first : P seated := by
    refine foldlM_ok_invariant P (fun s _ t held step => ?_) ⟨refl _, rfl⟩ seatedOk
    obtain ⟨_, _, step⟩ := bind_ok_iff.mp step
    obtain ⟨⟨moved, _⟩, movedOk, done⟩ := bind_ok_iff.mp step
    cases done
    exact ⟨trans held.1 (move movedOk),
      (effectiveAtIndex_moveToAttestingSet movedOk).trans held.2⟩
  refine (foldlM_ok_invariant_of_mem P (fun s entry t member held step => ?_) first
    replacedOk).1
  obtain ⟨index, replaced⟩ := entry
  obtain ⟨seat, seatOk, step⟩ := bind_ok_iff.mp step
  refine ⟨trans held.1 (replace ?_ step),
    (effectiveAtIndex_replaceAttestingValidator step).trans held.2⟩
  -- The entering validator is a top candidate, and the replaced one a holder outside the top set.
  obtain ⟨inNew, inDisplaced⟩ := List.of_mem_zip member
  have top := (List.mem_filter.mp (List.mem_of_mem_drop inNew)).1
  obtain ⟨⟨b, r⟩, inSorted, rfl⟩ := List.mem_map.mp inDisplaced
  obtain ⟨x, inHolders, image⟩ :=
    mem_of_filterMapM_ok outsideOk _ ((List.mergeSort_perm _ _).mem_iff.mp inSorted)
  obtain ⟨heldIn, notTop⟩ := List.mem_filter.mp inHolders
  have notTop' : x ∉ getTopSeatCandidates config state pq := by
    intro h
    have := List.contains_iff_mem.mpr h
    simp_all
  obtain ⟨v, vOk, image⟩ := bind_ok_iff.mp image
  split at image
  · rename_i kept
    simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at image
    obtain ⟨rfl, rfl⟩ := image
    have found := getValidator_eq_ok_iff.mp vOk
    have far : v.exitEpoch = FAR_FUTURE_EPOCH := by simpa using (Bool.and_eq_true _ _).mp kept |>.1
    have seated : hasSeat state pq x = true := (List.mem_filter.mp heldIn).2
    obtain ⟨w, wOk, wLe⟩ := effectiveBalance_le_getSeatEffectiveBalance seatOk
    have wFound := getValidator_eq_ok_iff.mp wOk
    -- Read both effective balances at the start.
    have atS : effectiveAtIndex s x = effectiveAtIndex state x := congrFun held.2 x
    have atW : w.effectiveBalance = effectiveAtIndex state index := by
      rw [← congrFun held.2 index]; simp [effectiveAtIndex, wFound]
    have atX : effectiveAtIndex state x = v.effectiveBalance := by
      simp [effectiveAtIndex, found]
    rw [atS]
    refine UInt64.le_trans ?_ (atW ▸ wLe)
    have indexCandidate := isSeatCandidate_of_top top
    by_cases candidate : isSeatCandidate state pq x = true
    · exact effectiveAtIndex_le_of_top indexable top (Array.getElem?_eq_some_iff.mp found).1
        candidate notTop'
    · -- A holder that is not a candidate is below the activation balance, which the top reaches.
      have low : v.effectiveBalance < preset.MIN_ACTIVATION_BALANCE := by
        simp only [isSeatCandidate, found, far, beq_self_eq_true, seated, Bool.true_or,
          Bool.and_true, Bool.true_and, decide_eq_true_eq] at candidate
        exact UInt64.not_le.mp candidate
      have high : preset.MIN_ACTIVATION_BALANCE ≤ effectiveAtIndex state index := by
        unfold isSeatCandidate at indexCandidate
        split at indexCandidate
        · cases indexCandidate
        · rename_i u uFound
          simp only [Bool.and_eq_true, decide_eq_true_eq] at indexCandidate
          simpa [effectiveAtIndex, uFound] using indexCandidate.1.2
      rw [atX]
      exact UInt64.le_of_lt (UInt64.lt_of_lt_of_le low high)
  · cases image

end EthLib.Consensus
