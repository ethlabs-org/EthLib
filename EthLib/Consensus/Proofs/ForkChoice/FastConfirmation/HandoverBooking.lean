module

public import EthLib.Consensus.Proofs.Transition.PqDeposits
public import EthLib.Consensus.Proofs.Transition.AttesterRecordsWellFormed
import EthLib.Consensus.Proofs.Transition.AttesterRecords
import EthLib.Base.Proofs.MapM

/-!
# Proofs: a replaced seat holder weighs at most its replacer's booking

From PQ a handover moves a validator into the attesting set and ends the record of a seat holder
at the epoch that the move books in the consolidation queue. The move books the seat balance of
the entering validator.

In both paths that replace a holder, the replaced holder's effective balance, read in the state
that runs the replacement, is at most that booked seat balance:

- In the seat updates of an epoch, the replaced holder is outside the top seat candidates and
  the entering one is inside them. The ranking orders by effective balance from the largest, and
  a holder that is not a candidate is below `MIN_ACTIVATION_BALANCE`, which every candidate
  reaches. The seat balance is at least the effective balance.
- In a top-up, `replaceSmallestAttestingValidator` replaces only a holder whose effective balance
  is below the booked seat balance. Its `smallestBalance` is that holder's effective balance in the
  state after the top-up is credited, which equals the effective balance before the credit.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config}

/-- The effective balance of a position, or `0` past the registry. -/
def effectiveAtIndex (state : BeaconState preset fork) (index : ValidatorIndex) : Gwei :=
  (state.validators.data[index.toNat]?.map (·.effectiveBalance)).getD 0

/-! ## The ranking of the seat candidates -/

/-- The comparison of the ranking: by effective balance from the largest, then holders first, then
the lowest index first. -/
private def rankLe (effective : ValidatorIndex → Gwei) (holder : ValidatorIndex → Bool)
    (i j : ValidatorIndex) : Bool :=
  if effective i != effective j then effective j < effective i
  else if holder i != holder j then holder i
  else i ≤ j

private theorem rankLe_iff {effective : ValidatorIndex → Gwei} {holder : ValidatorIndex → Bool}
    {i j : ValidatorIndex} :
    rankLe effective holder i j = true ↔ ((effective j).toNat < (effective i).toNat ∨
      (effective i).toNat = (effective j).toNat ∧ (holder i = true ∧ holder j = false ∨
        holder i = holder j ∧ i.toNat ≤ j.toNat)) := by
  unfold rankLe
  by_cases e : (effective i).toNat = (effective j).toNat
  · have e' : effective i = effective j := UInt64.toNat_inj.mp e
    cases hi : holder i <;> cases hj : holder j <;> simp [e', UInt64.le_iff_toNat_le]
  · have e' : effective i ≠ effective j := fun h => e (congrArg _ h)
    simp [e', e, UInt64.lt_iff_toNat_lt]

private theorem rankLe_trans {effective : ValidatorIndex → Gwei} {holder : ValidatorIndex → Bool}
    (a b c : ValidatorIndex) (one : rankLe effective holder a b = true)
    (two : rankLe effective holder b c = true) : rankLe effective holder a c = true := by
  rw [rankLe_iff] at one two ⊢
  cases ha : holder a <;> cases hb : holder b <;> cases hc : holder c <;>
    simp only [ha, hb, hc, Bool.true_eq_false, Bool.false_eq_true, false_and, and_false,
      true_and, and_true, false_or, or_false] at one two ⊢ <;> omega

private theorem rankLe_total {effective : ValidatorIndex → Gwei} {holder : ValidatorIndex → Bool}
    (a b : ValidatorIndex) : (rankLe effective holder a b || rankLe effective holder b a) = true := by
  rw [Bool.or_eq_true, rankLe_iff, rankLe_iff]
  cases ha : holder a <;> cases hb : holder b <;> simp <;> omega

/-- The top seat candidates are a prefix of the seat candidates in the order of `rankLe`. -/
private theorem getTopSeatCandidates_eq {pq : .pq ≤ fork} (state : BeaconState preset fork) :
    ∃ seats, getTopSeatCandidates config state pq =
      ((((List.range state.validators.data.size).map (·.toUInt64)).filter
        (isSeatCandidate state pq)).mergeSort
          (rankLe (effectiveAtIndex state) (getSeatHolders state pq).contains)).take seats :=
  ⟨_, rfl⟩

/-- A seat candidate outside the top set has at most the effective balance of each member of the
top set. -/
theorem effectiveAtIndex_le_of_top {pq : .pq ≤ fork} {state : BeaconState preset fork}
    {a b : ValidatorIndex} (top : a ∈ getTopSeatCandidates config state pq)
    (inside : b.toNat < state.validators.data.size)
    (candidate : isSeatCandidate state pq b = true)
    (outside : b ∉ getTopSeatCandidates config state pq) :
    effectiveAtIndex state b ≤ effectiveAtIndex state a := by
  obtain ⟨seats, eq⟩ := getTopSeatCandidates_eq (config := config) (pq := pq) state
  rw [eq] at top outside
  set ranked := (((List.range state.validators.data.size).map (·.toUInt64)).filter
    (isSeatCandidate state pq)).mergeSort
      (rankLe (effectiveAtIndex state) (getSeatHolders state pq).contains)
  have inRanked : b ∈ ranked := by
    refine (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_filter.mpr ⟨?_, candidate⟩)
    exact List.mem_map.mpr ⟨b.toNat, List.mem_range.mpr inside, by simp⟩
  have dropped : b ∈ ranked.drop seats := by
    rw [← List.take_append_drop seats ranked] at inRanked
    exact (List.mem_append.mp inRanked).resolve_left outside
  have sorted := List.pairwise_mergeSort (le := rankLe (effectiveAtIndex state)
    (getSeatHolders state pq).contains) rankLe_trans rankLe_total
    (((List.range state.validators.data.size).map (·.toUInt64)).filter (isSeatCandidate state pq))
  change List.Pairwise _ ranked at sorted
  rw [← List.take_append_drop seats ranked] at sorted
  have ordered := (List.pairwise_append.mp sorted).2.2 a top b dropped
  rw [rankLe_iff] at ordered
  rw [UInt64.le_iff_toNat_le]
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

/-- A relation holds across the seat updates when it holds across each move to the attesting set
and each replacement whose replaced holder's effective balance is at most the booked seat
balance. -/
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
    · exact effectiveAtIndex_le_of_top top (Array.getElem?_eq_some_iff.mp found).1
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

/-! ## The handover of a top-up -/

/-- A top-up keeps the credited state, or replaces a holder whose effective balance is below the
booked seat balance.

The bound reads the replaced holder's effective balance in the credited state, which
`replaceSmallestAttestingValidator` compares as `smallestBalance`. The credit leaves the
effective balances of the state before it. -/
theorem applyTopUp_booked {pq : .pq ≤ fork} {state after : BeaconState preset fork}
    {index : ValidatorIndex} {amount : Gwei}
    (computed : applyTopUp config state pq index amount = .ok after) :
    ∃ credited, increaseBalance state index amount = .ok credited ∧
      effectiveAtIndex credited = effectiveAtIndex state ∧
      (after = credited ∨ ∃ replaced seat,
        effectiveAtIndex credited replaced < seat ∧
        replaceAttestingValidator config credited pq replaced index seat = .ok after) := by
  unfold applyTopUp at computed
  obtain ⟨credited, creditOk, computed⟩ := bind_ok_iff.mp computed
  have same : effectiveAtIndex credited = effectiveAtIndex state := by
    funext i
    simp [effectiveAtIndex, increaseBalance_validators creditOk]
  refine ⟨credited, creditOk, same, ?_⟩
  split at computed
  · obtain ⟨seat, _, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨⟨t, won⟩, replaceOk, done⟩ := bind_ok_iff.mp computed
    simp only [pure, Except.pure, Except.ok.injEq] at done
    subst done
    cases won
    · rcases replaceSmallestAttestingValidator_cases replaceOk with ⟨-, rfl⟩ | ⟨h, -⟩
      · exact .inl rfl
      · cases h
    · obtain ⟨-, replaced, v, -, -, -, vOk, lt, -, replacedOk⟩ :=
        replaceSmallestAttestingValidator_best replaceOk
      refine .inr ⟨replaced, seat, ?_, replacedOk⟩
      simpa [effectiveAtIndex, getValidator_eq_ok_iff.mp vOk] using lt
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    exact .inl computed.symm

end EthLib.Consensus
