module

public import EthLib.Consensus.Proofs.Transition.Totality.FlagsActive
import EthLib.Consensus.Proofs.Transition.Totality.Supply

/-!
# Proofs: the validators that leave the active set, and the weight of the flags

From Altair, the flags of the previous epoch weigh the validators active at that epoch.

The base reward that the weight reads falls as the root of the current active balance.

So the weight is small unless many validators were active at the previous epoch and not now.

Those validators leave the active set at the current epoch, at their exit epoch.

A validator leaves the active set at most once, so a chain can charge each one once.

This module counts them, and bounds the weight of the flags by that count.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork}

/-! ## The validators that leave the active set -/

/-- The number of positions of the registry active at the epoch before an epoch, and not at it.

At epoch zero the epoch before is zero too, so no position leaves.

From `2^64` the epochs wrap, so the statements keep the epoch below `2^64`. -/
def departingAt (state : BeaconState preset fork) (epoch : Nat) : Nat :=
  ((List.range state.validators.data.size).filter fun position =>
    isActiveAt state (UInt64.ofNat (epoch - 1)) position &&
      !isActiveAt state (UInt64.ofNat epoch) position).length

/-- The number of positions that left the active set from a first epoch, before the current one.
-/
def departedSince (state : BeaconState preset fork) (first : Nat) : Nat :=
  ((List.range' first ((getCurrentEpoch state).toNat - first)).map (departingAt state)).sum

/-- A position that leaves the active set at an epoch below `2^64` leaves at its exit epoch. -/
private theorem eq_exit_of_departs (state : BeaconState preset fork) {y p : Nat}
    (lt : y < 2 ^ 64)
    (departs : (isActiveAt state (UInt64.ofNat (y - 1)) p &&
      !isActiveAt state (UInt64.ofNat y) p) = true) :
    y = ((state.validators.data[p]?).map (·.exitEpoch.toNat)).getD 0 := by
  cases found : state.validators.data[p]? with
  | none => simp [isActiveAt, found] at departs
  | some v =>
    simp only [isActiveAt, found, Option.map_some, Option.getD_some, isActiveValidator,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_and, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
      Nat.not_le, Nat.not_lt] at departs ⊢
    rw [UInt64.toNat_ofNat_of_lt' (show y - 1 < 2 ^ 64 by omega),
      UInt64.toNat_ofNat_of_lt' lt] at departs
    omega

/-- For one position, the counts over the epochs add up to the epochs where it passes the test. -/
private theorem sum_length_filter_single (P : Nat → Nat → Bool) (n : Nat) :
    ∀ ys : List Nat, (ys.map fun y => ([n].filter (P y)).length).sum =
      (ys.filter (P · n)).length
  | [] => rfl
  | y :: ys => by
    rw [List.map_cons, List.sum_cons, sum_length_filter_single P n ys]
    cases h : P y n <;> simp [h, Nat.add_comm]

/-- When each position meets the test at most once, the counts add up to at most the positions. -/
private theorem sum_length_filter_range_le (P : Nat → Nat → Bool) (ys : List Nat) :
    ∀ n, (∀ p < n, (ys.filter (P · p)).length ≤ 1) →
      (ys.map fun y => ((List.range n).filter (P y)).length).sum ≤ n
  | 0, _ => by simp
  | n + 1, once => by
    simp only [List.range_succ, List.filter_append, List.length_append, List.sum_map_add]
    have rest := sum_length_filter_range_le P ys n (fun p lt => once p (by omega))
    rw [sum_length_filter_single]
    have last := once n (by omega)
    omega

/-- Over a window of epochs below `2^64`, at most the whole registry leaves the active set.

Each position is active over one interval of epochs, so it leaves at most once. -/
theorem sum_departingAt_le_size (state : BeaconState preset fork) {first count : Nat}
    (fits : first + count ≤ 2 ^ 64) :
    ((List.range' first count).map (departingAt state)).sum ≤ state.validators.data.size := by
  unfold departingAt
  apply sum_length_filter_range_le
  intro p _
  set leaving := (List.range' first count).filter fun y =>
    isActiveAt state (UInt64.ofNat (y - 1)) p && !isActiveAt state (UInt64.ofNat y) p
  have nodup : leaving.Nodup := (List.nodup_range' ..).filter _
  have same : leaving = List.replicate leaving.length
      (((state.validators.data[p]?).map (·.exitEpoch.toNat)).getD 0) := by
    rw [List.eq_replicate_iff]
    refine ⟨rfl, fun y member => ?_⟩
    rw [List.mem_filter, List.mem_range'_1] at member
    exact eq_exit_of_departs state (by omega) member.2
  rw [same, List.nodup_replicate] at nodup
  exact nodup

/-- The positions that left before the current epoch, and those that leave at it, fit the registry.
-/
theorem departedSince_add_departingAt_le_size (state : BeaconState preset fork) (first : Nat) :
    departedSince state first + departingAt state (getCurrentEpoch state).toNat ≤
      state.validators.data.size := by
  unfold departedSince
  have below := UInt64.toNat_lt (getCurrentEpoch state)
  by_cases le : first ≤ (getCurrentEpoch state).toNat
  · have total := sum_departingAt_le_size state (first := first)
      (count := (getCurrentEpoch state).toNat - first + 1) (by simp at below; omega)
    rw [List.range'_concat, List.map_append, List.sum_append] at total
    simpa [show first + ((getCurrentEpoch state).toNat - first) = (getCurrentEpoch state).toNat
      by omega] using total
  · rw [show (getCurrentEpoch state).toNat - first = 0 by omega]
    simpa [departingAt] using List.length_filter_le _ (List.range state.validators.data.size)

/-- If no position from some point on passes a test, a longer range filters to the same list. -/
private theorem filter_range_eq (P : Nat → Bool) {m : Nat} (out : ∀ p, m ≤ p → P p = false) :
    ∀ n, m ≤ n → (List.range n).filter P = (List.range m).filter P
  | 0, le => by rw [show m = 0 by omega]
  | n + 1, le => by
    by_cases eq : m = n + 1
    · rw [eq]
    · rw [List.range_succ, List.filter_append, filter_range_eq P out n (by omega)]
      simp [out n (by omega)]

/-- A position beyond the registry is not active. -/
private theorem isActiveAt_of_size_le (state : BeaconState preset fork) (epoch : Epoch)
    {p : Nat} (le : state.validators.data.size ≤ p) : isActiveAt state epoch p = false := by
  simp [isActiveAt, Array.getElem?_eq_none le]

/-- An epoch number up to a bound is read as an epoch up to it. -/
private theorem ofNat_le_of_le {bound : Epoch} {epoch : Nat} (le : epoch ≤ bound.toNat) :
    UInt64.ofNat epoch ≤ bound := by
  have := UInt64.toNat_lt bound
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' (show epoch < 2 ^ 64 by omega)]
  exact le

/-- A step that keeps activity up to a bound keeps who leaves at each epoch up to it. -/
theorem departingAt_of_activeKept {post : Fork} {bound : Epoch} {state : BeaconState preset fork}
    {after : BeaconState preset post} (kept : ActiveKept bound state after) {epoch : Nat}
    (le : epoch ≤ bound.toNat) :
    departingAt after epoch = departingAt state epoch := by
  unfold departingAt
  set n := max state.validators.data.size after.validators.data.size
  rw [← filter_range_eq _ (fun p le => by
      simp [isActiveAt_of_size_le after _ le]) n (Nat.le_max_right _ _),
    ← filter_range_eq _ (fun p le => by
      simp [isActiveAt_of_size_le state _ le]) n (Nat.le_max_left _ _)]
  congr 2
  funext p
  rw [kept _ (ofNat_le_of_le (by omega)), kept _ (ofNat_le_of_le le)]

/-- A step within an epoch that keeps activity up to it keeps who left before it. -/
theorem departedSince_of_activeKept {post : Fork} {bound : Epoch}
    {state : BeaconState preset fork} {after : BeaconState preset post}
    (kept : ActiveKept bound state after)
    (same : (getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat)
    (le : (getCurrentEpoch state).toNat ≤ bound.toNat) (first : Nat) :
    departedSince after first = departedSince state first := by
  unfold departedSince
  rw [same]
  congr 1
  refine List.map_congr_left fun y member => departingAt_of_activeKept kept ?_
  rw [List.mem_range'_1] at member
  omega

/-- A step into the next epoch adds those who leave at the epoch it ends.

The step must keep activity up to the epoch it ends, and the window must start by then. -/
theorem departedSince_of_next {post : Fork} {bound : Epoch}
    {state : BeaconState preset fork} {after : BeaconState preset post}
    (kept : ActiveKept bound state after)
    (next : (getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat + 1)
    (le : (getCurrentEpoch state).toNat ≤ bound.toNat) {first : Nat}
    (started : first ≤ (getCurrentEpoch state).toNat) :
    departedSince after first =
      departedSince state first + departingAt state (getCurrentEpoch state).toNat := by
  unfold departedSince
  rw [next, show (getCurrentEpoch state).toNat + 1 - first =
      (getCurrentEpoch state).toNat - first + 1 by omega]
  rw [List.map_congr_left fun y member => departingAt_of_activeKept kept (by
    rw [List.mem_range'_1] at member
    omega)]
  rw [List.range'_concat, List.map_append, List.sum_append]
  simp [show first + ((getCurrentEpoch state).toNat - first) = (getCurrentEpoch state).toNat
    by omega]

/-! ## The weight of the flags -/

/-- Counting the positions of a list that pass a test counts the entries that pass it. -/
private theorem length_filter_range_getElem? {α : Type} (t : α → Bool) :
    ∀ l : List α, ((List.range l.length).filter fun i => (l[i]?.map t).getD false).length =
      (l.filter t).length
  | [] => rfl
  | x :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    have rest := length_filter_range_getElem? t l
    cases h : t x <;> simp [h, Function.comp_def, rest]

/-- The positions that leave the active set are the validators active before and not after. -/
private theorem departingAt_eq_length (state : BeaconState preset fork) :
    departingAt state (getCurrentEpoch state).toNat =
      (state.validators.data.toList.filter fun v =>
        isActiveValidator v (getPreviousEpoch state) &&
          !isActiveValidator v (getCurrentEpoch state)).length := by
  have previous : UInt64.ofNat ((getCurrentEpoch state).toNat - 1) = getPreviousEpoch state := by
    apply UInt64.toNat_inj.mp
    have := UInt64.toNat_lt (getCurrentEpoch state)
    rw [getPreviousEpoch_toNat,
      UInt64.toNat_ofNat_of_lt' (show (getCurrentEpoch state).toNat - 1 < 2 ^ 64 by omega)]
  rw [← length_filter_range_getElem?, Array.length_toList]
  unfold departingAt
  rw [previous, UInt64.ofNat_toNat]
  congr 2
  funext p
  cases found : state.validators.data[p]? <;> simp [isActiveAt, found]

/-- Over a list, the sum before is at most the sum after plus a cap for each entry that leaves. -/
private theorem sum_filter_le {α : Type} (before after : α → Bool) (value : α → Nat) {cap : Nat} :
    ∀ l : List α, (∀ x ∈ l, value x ≤ cap) →
      ((l.filter before).map value).sum ≤ ((l.filter after).map value).sum +
        (l.filter fun x => before x && !after x).length * cap
  | [], _ => by simp
  | x :: l, capped => by
    have rest := sum_filter_le before after value l (fun y member => capped y (by simp [member]))
    have head := capped x (by simp)
    cases hb : before x <;> cases ha : after x <;>
      simp [hb, ha, Nat.add_mul] <;> omega

/-- The active balance at the previous epoch is at most the current one plus those who leave.

Each of them counts at the largest cap on an effective balance. -/
theorem activeBalanceAt_previous_le {state : BeaconState preset fork}
    (capped : EffectiveBalancesCapped state) :
    activeBalanceAt state (getPreviousEpoch state) ≤
      activeBalanceAt state (getCurrentEpoch state) +
        departingAt state (getCurrentEpoch state).toNat * preset.largestEffectiveBalance := by
  rw [departingAt_eq_length]
  unfold activeBalanceAt
  refine sum_filter_le _ _ _ _ fun v member => ?_
  -- The bound is the cap, or from PQ at most `MAX_EFFECTIVE_BALANCE_ELECTRA` above it.
  have cap := withdrawalMaxEffectiveBalance_le_largestEffectiveBalance preset fork v
  have electra : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ≤ preset.largestEffectiveBalance := by
    unfold Preset.largestEffectiveBalance
    omega
  have bound : (capBoundAt preset fork v).toNat ≤ preset.largestEffectiveBalance := by
    unfold capBoundAt
    split
    · simp only [max]
      split <;> assumption
    · exact cap
  exact (UInt64.le_iff_toNat_le.mp (capped v (Array.mem_toList_iff.mp member))).trans bound

/-- The weight of the flags for one validator that leaves the active set.

It counts the largest cap in whole increments, rounded up as a margin.

Each increment counts at the largest base reward of one.

The factor 54 is the sum of the weights of the three flags. -/
def Preset.departureWeight (preset : Preset) : Nat :=
  (preset.largestEffectiveBalance + preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1) /
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.largestPerIncrement * 54

/-- Before PQ, the plain active balance in the current epoch is at most the active total. -/
private theorem activeBalanceAt_le_total {state : BeaconState preset fork} {total : Gwei}
    (before : fork < .pq) (computed : getTotalActiveBalance state = .ok total) :
    activeBalanceAt state (getCurrentEpoch state) ≤ total.toNat := by
  obtain ⟨indices, checked, totalOk⟩ := bind_ok_iff.mp computed
  obtain ⟨-, fits, rfl⟩ := getTotalBalance_ok_iff.mp totalOk
  have marked : sumMarked state.validators.data
      (markIndices state.validators.data.size indices) ≤
      (max preset.EFFECTIVE_BALANCE_INCREMENT (sumMarked state.validators.data
        (markIndices state.validators.data.size indices)).toUInt64).toNat := by
    rw [UInt64.max_def]
    split <;> rename_i h <;>
      simp only [UInt64.le_iff_toNat_le, Nat.toUInt64_eq, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt fits] at h ⊢ <;> omega
  refine le_trans ?_ marked
  have split := sum_map_ite_eq_sum_filter
    (isActiveValidator · (getCurrentEpoch state) = true)
    (·.effectiveBalance.toNat) state.validators.data.toList
  simp only [Bool.decide_eq_true] at split
  rw [activeBalanceAt, ← split, ← sum_map_range_getElem?, Array.length_toList,
    sumMarked_eq_sum]
  refine sum_map_le_sum_map fun j _ => ?_
  rw [Array.getElem?_toList]
  cases found : state.validators.data[j]? with
  | none => simp
  | some v =>
    by_cases active : isActiveValidator v (getCurrentEpoch state) = true
    · have fits := lt_of_getActiveValidatorIndicesChecked_ok before checked found active
      have inside := (Array.getElem?_eq_some_iff.mp found).1
      have member : j.toUInt64 ∈ indices :=
        (mem_iff_of_getActiveValidatorIndicesChecked_ok checked).mpr ⟨v, by
          rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' fits]; exact found,
          by simp [isAttestingAtFork, active]; exact fun pq => absurd pq (Nat.not_le_of_lt before)⟩
      have mark : (markIndices state.validators.data.size indices)[j]? = some true := by
        rw [getElem?_markIndices]
        simp only [inside, ↓reduceIte, Option.some.injEq, List.any_eq_true, beq_iff_eq]
        exact ⟨_, member, by rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' fits]⟩
      simp [active, mark]
    · simp [active]

/-- A successful checked fold over registry positions reads the sum of their effective balances.
-/
private theorem foldlM_reserveSum_value {state : BeaconState preset fork} :
    ∀ (indices : List ValidatorIndex) (sum total : Gwei),
      indices.foldlM (fun sum index => do
          let some validator := state.validators.data[index.toNat]? |
            throw (AccessorError.indexOutOfRange index)
          liftArith (Base.Uint64.addChecked sum validator.effectiveBalance)) sum = .ok total →
      total.toNat = sum.toNat + ((indices.map fun index =>
          ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0).sum)
  | [], sum, total, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp
  | index :: rest, sum, total, computed => by
    rw [List.foldlM_cons] at computed
    obtain ⟨next, nextOk, restOk⟩ := bind_ok_iff.mp computed
    cases read : state.validators.data[index.toNat]? with
    | none => simp [read, throw, throwThe, MonadExceptOf.throw] at nextOk
    | some validator =>
      simp only [read, liftArith, mapError_ok_iff] at nextOk
      obtain ⟨-, value⟩ := Base.Uint64.addChecked_ok_iff.mp nextOk
      have tail := foldlM_reserveSum_value rest next total restOk
      simp only [List.map_cons, List.sum_cons, read, Option.map_some, Option.getD_some]
      omega

/-- From PQ, a validator active in an epoch is attesting there, or in the reserve. -/
theorem isAttestingValidator_or_isReserveValidator {state : BeaconState preset fork}
    (pq : .pq ≤ fork) {index : ValidatorIndex} {validator : Validator} {epoch : Epoch}
    (found : state.validators.data[index.toNat]? = some validator)
    (active : isActiveValidator validator epoch = true) :
    isAttestingValidator state pq index epoch = true ∨
      isReserveValidator state pq index epoch = true := by
  unfold isReserveValidator
  rw [found]
  cases isAttestingValidator state pq index epoch <;> simp [active]

/-- A sum over a list read by position is the sum over its positions. -/
private theorem sum_zipIdx_eq_range {α : Type} (xs : List α) (g : α → Nat → Nat) :
    (xs.zipIdx.map fun entry => g entry.1 entry.2).sum =
      ((List.range xs.length).map fun j => ((xs[j]?).map (g · j)).getD 0).sum := by
  have := sum_map_range_getElem? (fun entry : α × Nat => g entry.1 entry.2) xs.zipIdx
  rw [List.length_zipIdx] at this
  rw [← this]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [List.getElem?_zipIdx]
  cases xs[j]? <;> simp

/-- The positions that a filter keeps, each read back by its position, sum the kept values. -/
private theorem sum_kept_positions {c : Validator → Nat → Bool} {lookup : Nat → Nat} :
    ∀ l : List (Validator × Nat), (∀ entry ∈ l, lookup entry.2 = entry.1.effectiveBalance.toNat) →
      ((l.filterMap fun entry => if c entry.1 entry.2 then some entry.2 else none).map lookup).sum
        = (l.map fun entry =>
          if c entry.1 entry.2 then entry.1.effectiveBalance.toNat else 0).sum
  | [], _ => rfl
  | entry :: rest, reads => by
    have tail := sum_kept_positions (c := c) rest fun other member =>
      reads other (List.mem_cons_of_mem _ member)
    have head := reads entry List.mem_cons_self
    by_cases kept : c entry.1 entry.2 = true <;> simp [kept, head, tail]

/-- From PQ, the reserve total is the effective balance of the validators active at the current
epoch outside the attesting set, counted by position. -/
private theorem getTotalReserveBalance_value {state : BeaconState preset fork} {reserve : Gwei}
    (computed : getTotalReserveBalance state = .ok reserve) :
    reserve.toNat = ((List.range state.validators.data.size).map fun j =>
      ((state.validators.data[j]?).map fun validator =>
        if isActiveValidator validator (getCurrentEpoch state) &&
            !(markIndices state.validators.data.size
              (getActiveValidatorIndices state (getCurrentEpoch state))).getD j false
          then validator.effectiveBalance.toNat else 0).getD 0).sum := by
  obtain ⟨indices, indicesOk, folded⟩ := bind_ok_iff.mp computed
  have value := foldlM_reserveSum_value indices 0 reserve folded
  rw [UInt64.toNat_zero, Nat.zero_add] at value
  rw [value]
  unfold getReserveValidatorIndices liftArith Except.mapError at indicesOk
  dsimp only at indicesOk
  split at indicesOk
  · cases indicesOk
  · rename_i converted
    cases indicesOk
    obtain ⟨small, rfl⟩ := Base.Uint64.mapM_ofNatChecked_eq_ok_iff.mp converted
    let lookup (j : Nat) := ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0
    rw [List.map_map]
    have back : ∀ n ∈ (state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
        if isActiveValidator validator (getCurrentEpoch state) &&
            !(markIndices state.validators.data.size
              (getActiveValidatorIndices state (getCurrentEpoch state))).getD index false
          then some index else none),
        n.toUInt64.toNat = n := fun n member => by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (small n member)]
    rw [List.map_congr_left (g := lookup) fun n member => by
      simp only [Function.comp_apply, lookup, back n member]]
    rw [sum_kept_positions (c := fun validator index =>
        isActiveValidator validator (getCurrentEpoch state) &&
          !(markIndices state.validators.data.size
            (getActiveValidatorIndices state (getCurrentEpoch state))).getD index false)
      _ fun entry member => by
        have read := List.mem_zipIdx_iff_getElem?.mp member
        simp only [lookup]
        rw [show state.validators.data[entry.2]? = some entry.1 by simpa using read]
        rfl]
    rw [sum_zipIdx_eq_range (g := fun validator index =>
      if isActiveValidator validator (getCurrentEpoch state) &&
          !(markIndices state.validators.data.size
            (getActiveValidatorIndices state (getCurrentEpoch state))).getD index false
        then validator.effectiveBalance.toNat else 0), Array.length_toList]
    simp only [Array.getElem?_toList]

/-- The plain active balance in the current epoch is at most the total that the base reward curve
reads, when that read succeeds.

Before PQ that total is the active total. From PQ a validator active in an epoch is attesting,
marked in the active total, or in the reserve, which the reserve total counts. -/
theorem activeBalanceAt_le_baseRewardTotal {config : Config} {state : BeaconState preset fork}
    {total : Gwei} (computed : getBaseRewardTotal config state = .ok total) :
    activeBalanceAt state (getCurrentEpoch state) ≤ total.toNat := by
  by_cases pq : Fork.pq ≤ fork
  · unfold getBaseRewardTotal at computed
    obtain ⟨active, activeOk, rest⟩ := bind_ok_iff.mp computed
    simp only [pq, ↓reduceIte] at rest
    obtain ⟨reserve, reserveOk, sumOk⟩ := bind_ok_iff.mp rest
    simp only [liftArith, mapError_ok_iff] at sumOk
    obtain ⟨-, value⟩ := Base.Uint64.addChecked_ok_iff.mp sumOk
    have reserveValue := getTotalReserveBalance_value reserveOk
    obtain ⟨-, fits, rfl⟩ := getTotalBalance_ok_iff.mp (getTotalActiveBalance_ok activeOk)
    have marked : sumMarked state.validators.data (markIndices state.validators.data.size
          (getActiveValidatorIndices state (getCurrentEpoch state))) ≤
        (max preset.EFFECTIVE_BALANCE_INCREMENT (sumMarked state.validators.data
          (markIndices state.validators.data.size
            (getActiveValidatorIndices state (getCurrentEpoch state)))).toUInt64).toNat := by
      rw [UInt64.max_def]
      split <;> rename_i h <;>
        simp only [UInt64.le_iff_toNat_le, Nat.toUInt64_eq, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt fits] at h ⊢ <;> omega
    have markedSum := sumMarked_eq_sum state.validators.data (markIndices
      state.validators.data.size (getActiveValidatorIndices state (getCurrentEpoch state)))
    have split := sum_map_ite_eq_sum_filter
      (isActiveValidator · (getCurrentEpoch state) = true)
      (·.effectiveBalance.toNat) state.validators.data.toList
    simp only [Bool.decide_eq_true] at split
    have plain : activeBalanceAt state (getCurrentEpoch state) =
        ((List.range state.validators.data.size).map fun j =>
          ((state.validators.data[j]?).map fun validator =>
            if isActiveValidator validator (getCurrentEpoch state) = true
              then validator.effectiveBalance.toNat else 0).getD 0).sum := by
      rw [activeBalanceAt, ← split, ← sum_map_range_getElem?, Array.length_toList]
      simp only [Array.getElem?_toList]
    have pointwise : activeBalanceAt state (getCurrentEpoch state) ≤
        ((List.range state.validators.data.size).map fun j =>
          if ((markIndices state.validators.data.size
              (getActiveValidatorIndices state (getCurrentEpoch state)))[j]?).getD false then
            ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0 else 0).sum +
        ((List.range state.validators.data.size).map fun j =>
          ((state.validators.data[j]?).map fun validator =>
            if isActiveValidator validator (getCurrentEpoch state) &&
                !(markIndices state.validators.data.size
                  (getActiveValidatorIndices state (getCurrentEpoch state))).getD j false
              then validator.effectiveBalance.toNat else 0).getD 0).sum := by
      rw [plain, ← List.sum_map_add]
      refine sum_map_le_sum_map fun j _ => ?_
      cases state.validators.data[j]? with
      | none => simp
      | some v =>
        simp only [Option.map_some, Option.getD_some, Array.getD_eq_getD_getElem?]
        cases (markIndices state.validators.data.size
          (getActiveValidatorIndices state (getCurrentEpoch state)))[j]? with
        | none => by_cases active : isActiveValidator v (getCurrentEpoch state) = true <;>
            simp [active]
        | some mark => cases mark <;>
            by_cases active : isActiveValidator v (getCurrentEpoch state) = true <;>
              simp [active]
    omega
  · rw [getBaseRewardTotal_of_lt_pq (Nat.lt_of_not_le pq)] at computed
    exact activeBalanceAt_le_total (Nat.lt_of_not_le pq) computed

/-- The plain stake, in increments, times the base reward of one at a curve that contains it, grows
as the root of a budget that contains it.

The rate reads the curve, which can exceed the budget; the bound reads the stake instead. -/
private theorem div_mul_perIncrement_le {stake curve budget increment factor : Nat}
    (contained : stake ≤ curve) (budgeted : stake ≤ budget) :
    stake / increment * (increment * factor / Nat.sqrt curve) ≤
      factor * (Nat.sqrt budget + 2) := by
  rcases Nat.eq_zero_or_pos stake with zero | positive
  · simp [zero]
  · have rootLe : Nat.sqrt stake ≤ Nat.sqrt curve := Nat.sqrt_le_sqrt contained
    have rootPos : 0 < Nat.sqrt stake := Nat.sqrt_pos.mpr positive
    have rate : increment * factor / Nat.sqrt curve ≤ increment * factor / Nat.sqrt stake :=
      Nat.div_le_div_left rootLe rootPos
    exact (Nat.mul_le_mul_left _ rate).trans ((div_mul_div_sqrt_le positive _).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sqrt_le_sqrt budgeted) 2)))

/-- The plain stake now, in increments, times the base reward of one, grows as the root of the
budget.

The base reward reads the total of the curve, which from PQ adds the reserve. -/
private theorem div_mul_blockPerIncrement_le {config : Config} {state : BeaconState preset fork}
    {budget : Nat}
    (budgeted : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) ≤ budget) :
    activeBalanceAt state (getCurrentEpoch state) / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
        blockPerIncrement preset config state ≤
      preset.BASE_REWARD_FACTOR.toNat * (Nat.sqrt budget + 2) := by
  unfold blockPerIncrement
  by_cases altair : .altair ≤ fork
  · simp only [altair, ↓reduceIte]
    cases totalState : getBaseRewardTotal config state with
    | error => simp
    | ok total =>
      cases perState : getBaseRewardPerIncrement preset total with
      | error => simp [perState]
      | ok per =>
        simp only [perState]
        rw [toNat_getBaseRewardPerIncrement perState]
        have plain : activeBalanceAt state (getCurrentEpoch state) ≤ effectiveBalanceSum state :=
          sum_map_filter_le
        exact div_mul_perIncrement_le (activeBalanceAt_le_baseRewardTotal totalState)
          (plain.trans ((le_max_right _ _).trans budgeted))
  · simp [altair]

/-- A sum over a divisor is at most the sum of the quotients plus one. -/
private theorem add_div_le (a b c : Nat) : (a + b) / c ≤ a / c + b / c + 1 := by
  rcases Nat.eq_zero_or_pos c with zero | positive
  · simp [zero]
  · have ha := Nat.div_add_mod a c
    have hb := Nat.div_add_mod b c
    have ra := Nat.mod_lt a positive
    have rb := Nat.mod_lt b positive
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul positive).mpr ?_)
    show a + b < (a / c + b / c + 2) * c
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm (a / c), Nat.mul_comm (b / c)]
    omega

/-- The arithmetic of the weight bound: each departure counts its rounded-up increments. -/
private theorem weight_arith {W Ap Ac inc D L b P F : Nat}
    (weight : W ≤ (Ap / inc + Ac / inc) * b * 54) (previous : Ap ≤ Ac + D * L)
    (current : Ac / inc * b ≤ F) (perLe : b ≤ P) :
    W ≤ (2 * F + P) * 54 + D * ((L + inc - 1) / inc * P * 54) := by
  have capLe : D * L / inc ≤ D * ((L + inc - 1) / inc) := by
    rcases Nat.eq_zero_or_pos inc with zero | positive
    · simp [zero]
    · refine (Nat.div_le_iff_le_mul_add_pred positive).mpr ?_
      have split := Nat.div_add_mod (L + inc - 1) inc
      have rest := Nat.mod_lt (L + inc - 1) positive
      have le : L ≤ inc * ((L + inc - 1) / inc) := by omega
      have := Nat.mul_le_mul_left D le
      rw [Nat.mul_left_comm] at this
      omega
  have previousLe : Ap / inc ≤ Ac / inc + D * ((L + inc - 1) / inc) + 1 :=
    (Nat.div_le_div_right previous).trans ((add_div_le _ _ _).trans (by omega))
  generalize Ac / inc = x at *
  generalize (L + inc - 1) / inc = c at *
  generalize Ap / inc = y at *
  have h1 : (y + x) * b ≤ 2 * (x * b) + b + D * c * b := by
    have := Nat.mul_le_mul_right b (show y + x ≤ 2 * x + 1 + D * c by omega)
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2 x b] at this
    rw [Nat.add_mul]
    omega
  have h2 : D * c * b ≤ D * c * P := Nat.mul_le_mul_left _ perLe
  have h3 : D * (c * P * 54) = D * c * P * 54 := by
    simp only [Nat.mul_assoc]
  rw [h3]
  omega

/-- A bound on the weight of the flags of the validators active now, within a budget.

The increments of the active balance, times the base reward of one, are at most `F * (√A + 2)`.

Here `F` is the base reward factor and `A` the total active balance, which the budget bounds.

The factor 2 counts the previous and the current epoch.

The largest base reward of one increment is added as a margin.

The factor 54 is the sum of the weights of the three flags. -/
def attestationWeightBound (preset : Preset) (budget : Nat) : Nat :=
  (2 * (preset.BASE_REWARD_FACTOR.toNat * (Nat.sqrt budget + 2)) + preset.largestPerIncrement) * 54

/-- The weight of the flags is within the bound for the active validators, plus a share for others.

The others are the validators that leave the active set at the current epoch, one share each.

Flags must be set only at active validators, and the effective balances within their caps.

The budget covers one increment and the effective balances. -/
theorem flagRewardWeight_le_departing {config : Config} {state : BeaconState preset fork}
    {budget : Nat} (flags : FlagsActive state) (capped : EffectiveBalancesCapped state)
    (budgeted : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) ≤ budget) :
    flagRewardWeight preset (blockPerIncrement preset config state) state ≤
      attestationWeightBound preset budget +
        preset.departureWeight * departingAt state (getCurrentEpoch state).toNat := by
  have weight := FlagsWithinActive.of_flagsActive (config := config) flags
  unfold FlagsWithinActive at weight
  have previous := activeBalanceAt_previous_le capped
  have current := div_mul_blockPerIncrement_le (config := config) budgeted
  have perLe := blockPerIncrement_le (config := config) state
  unfold attestationWeightBound Preset.departureWeight
  rw [Nat.mul_comm _ (departingAt _ _)]
  exact weight_arith weight previous current perLe

end EthLib.Consensus
