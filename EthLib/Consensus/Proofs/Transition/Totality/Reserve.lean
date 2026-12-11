module

public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Reserve
import EthLib.Base.Proofs.Uint64
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Totality of the PQ reserve accessors

The reserve indices, the reserve total and the total that the base reward curve reads succeed in a
registry within its limit whose effective balances fit 64 bits.

From PQ the reserve is the active validators whose position the attesting set does not mark.

So the attesting set and the reserve together hold at most the sum of the effective balances.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {state : BeaconState preset fork}

/-- Whether an entry of the registry is in the reserve at an epoch.

The entry is a validator and its position.

The validator is active, and the attesting set does not mark the position. -/
def reserveEntry (state : BeaconState preset fork) (epoch : Epoch) (entry : Validator × Nat) :
    Bool :=
  isActiveValidator entry.1 epoch &&
    !(markIndices state.validators.data.size (getActiveValidatorIndices state epoch)).getD
      entry.2 false

/-- The reserve indices are the positions of the active validators that the marks leave out.

The marks have one flag per validator.

So the walk of the validators with their marks reads the mark at each position. -/
theorem getReserveValidatorIndices_eq (state : BeaconState preset fork) (epoch : Epoch) :
    getReserveValidatorIndices state epoch =
      liftArith ((state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
        if isActiveValidator validator epoch &&
            !(markIndices state.validators.data.size
              (getActiveValidatorIndices state epoch)).getD index false
          then some index else none).mapM Base.Uint64.ofNatChecked) := by
  unfold getReserveValidatorIndices
  dsimp only
  rw [zip_zipIdx_eq_map _ _ (size_markIndices _ _), List.filterMap_map]
  rfl

/-- Keeping the positions that pass a test is filtering the entries, then reading the positions. -/
private theorem filterMap_ite_eq_map_filter {β γ : Type} (p : β → Bool) (f : β → γ) :
    ∀ xs : List β, (xs.filterMap fun e => if p e then some (f e) else none) = (xs.filter p).map f
  | [] => rfl
  | a :: t => by
    have ih := filterMap_ite_eq_map_filter p f t
    by_cases h : p a <;> simp [h, ih]

/-- The reserve indices at an epoch succeed in a registry within its limit.

They are distinct positions of the registry, each in the reserve. -/
theorem getReserveValidatorIndices_exists_ok (within : state.RegistryWithinLimit) (epoch : Epoch) :
    ∃ indices, getReserveValidatorIndices state epoch = .ok indices ∧
      (indices.map UInt64.toNat).Nodup ∧
      ∀ index ∈ indices, index.toNat < state.validators.data.size ∧
        ∃ validator, state.validators.data[index.toNat]? = some validator ∧
          reserveEntry state epoch (validator, index.toNat) = true := by
  have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  have bound : state.validators.data.size ≤ _ := within
  -- Each position of the registry fits 64 bits.
  have fits : ∀ entry ∈ state.validators.data.toList.zipIdx, entry.2 < 2 ^ 64 := by
    intro entry member
    have inside : entry.2 < state.validators.data.size := by
      simpa using (List.mem_zipIdx' member).1
    omega
  let positions := state.validators.data.toList.zipIdx.filterMap fun entry =>
    if reserveEntry state epoch entry then some entry.2 else none
  have small : ∀ n ∈ positions, n < 2 ^ 64 := by
    intro n member
    obtain ⟨entry, inZip, chosen⟩ := List.mem_filterMap.mp member
    by_cases reserve : reserveEntry state epoch entry = true
    · simp only [reserve, ↓reduceIte, Option.some.injEq] at chosen
      exact chosen ▸ fits _ inZip
    · simp [reserve] at chosen
  have converted : positions.mapM ofNatChecked = .ok (positions.map Nat.toUInt64) :=
    mapM_ofNatChecked_eq_ok_iff.mpr ⟨small, rfl⟩
  refine ⟨positions.map Nat.toUInt64, ?_, ?_, ?_⟩
  · rw [getReserveValidatorIndices_eq]
    change liftArith (positions.mapM ofNatChecked) = _
    rw [converted]
    rfl
  · -- The positions are among those of the registry, which are distinct.
    have back : (positions.map Nat.toUInt64).map UInt64.toNat = positions := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id positions]
      exact List.map_congr_left fun n member => by
        simp only [Function.comp_apply, id, Nat.toUInt64_eq,
          UInt64.toNat_ofNat_of_lt' (small n member)]
    rw [back]
    have sub : positions.Sublist (state.validators.data.toList.zipIdx.map Prod.snd) := by
      simp only [positions, filterMap_ite_eq_map_filter]
      exact List.filter_sublist.map _
    refine sub.nodup ?_
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  · intro index member
    obtain ⟨n, inPositions, rfl⟩ := List.mem_map.mp member
    obtain ⟨⟨validator, position⟩, inZip, chosen⟩ := List.mem_filterMap.mp inPositions
    by_cases reserve : reserveEntry state epoch (validator, position) = true
    · simp only [reserve, ↓reduceIte, Option.some.injEq] at chosen
      subst chosen
      have inside : position < state.validators.data.size := by
        simpa using (List.mem_zipIdx' inZip).1
      have value : position.toUInt64.toNat = position := by
        rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (fits _ inZip)]
      rw [value]
      refine ⟨inside, validator, ?_, reserve⟩
      have read := List.mem_zipIdx_iff_getElem?.mp inZip
      simpa using read
    · simp [reserve] at chosen

/-- A checked sum over a list of distinct positions of the registry is at most the full sum.

It succeeds when the full sum of the effective balances fits 64 bits. -/
private theorem foldlM_reserveSum_ok {state : BeaconState preset fork}
    (summed : effectiveBalanceSum state < 2 ^ 64) :
    ∀ (indices : List ValidatorIndex) (sum : Gwei),
      (∀ index ∈ indices, index.toNat < state.validators.data.size) →
      sum.toNat + ((indices.map fun index =>
          ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0).sum) <
        2 ^ 64 →
      ∃ total, indices.foldlM (fun sum index => do
          let some validator := state.validators.data[index.toNat]? |
            throw (AccessorError.indexOutOfRange index)
          liftArith (Base.Uint64.addChecked sum validator.effectiveBalance)) sum = .ok total ∧
        total.toNat = sum.toNat + ((indices.map fun index =>
          ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0).sum)
  | [], sum, _, _ => ⟨sum, rfl, by simp⟩
  | index :: rest, sum, inside, fits => by
    have lt := inside index List.mem_cons_self
    have read : state.validators.data[index.toNat]? = some state.validators.data[index.toNat] :=
      Array.getElem?_eq_getElem lt
    simp only [List.map_cons, List.sum_cons, read, Option.map_some, Option.getD_some] at fits ⊢
    have step : sum.toNat + state.validators.data[index.toNat].effectiveBalance.toNat < 2 ^ 64 := by
      omega
    obtain ⟨total, folded, value⟩ := foldlM_reserveSum_ok summed rest
      (sum + state.validators.data[index.toNat].effectiveBalance)
      (fun other member => inside other (List.mem_cons_of_mem _ member))
      (by rw [toNat_add_of_lt step]; omega)
    refine ⟨total, ?_, ?_⟩
    · rw [List.foldlM_cons]
      simp only [read, liftArith, addChecked_of_lt step, Except.mapError, bind, Except.bind]
      exact folded
    · rw [value, toNat_add_of_lt step]
      omega

/-- The sum of the effective balances at distinct positions of the registry is at most their sum. -/
private theorem sum_distinct_le_effectiveBalanceSum {state : BeaconState preset fork}
    {indices : List ValidatorIndex} (distinct : (indices.map UInt64.toNat).Nodup)
    (inside : ∀ index ∈ indices, index.toNat < state.validators.data.size) :
    (indices.map fun index =>
        ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0).sum ≤
      effectiveBalanceSum state := by
  let value (j : Nat) := ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0
  have mapped : (indices.map fun index =>
      ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0) =
      (indices.map UInt64.toNat).map value := by
    simp [value, List.map_map, Function.comp_def]
  rw [mapped, effectiveBalanceSum_eq_sum_range, ← List.sum_toFinset value distinct,
    ← List.sum_toFinset value (List.nodup_range)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j member => ?_) fun _ _ _ => Nat.zero_le _
  simp only [List.mem_toFinset, List.mem_map] at member ⊢
  obtain ⟨index, member, rfl⟩ := member
  exact List.mem_range.mpr (inside index member)

/-- From PQ, the reserve total succeeds when the effective balances fit 64 bits.

It is at most their sum. -/
theorem getTotalReserveBalance_le (within : state.RegistryWithinLimit)
    (summed : effectiveBalanceSum state < 2 ^ 64) :
    ∃ total, getTotalReserveBalance state = .ok total ∧
      total.toNat ≤ effectiveBalanceSum state := by
  obtain ⟨indices, indicesOk, distinct, inside⟩ :=
    getReserveValidatorIndices_exists_ok within (getCurrentEpoch state)
  have bounded := sum_distinct_le_effectiveBalanceSum distinct fun index member =>
    (inside index member).1
  obtain ⟨total, folded, value⟩ := foldlM_reserveSum_ok summed indices 0
    (fun index member => (inside index member).1) (by simp only [UInt64.toNat_zero]; omega)
  refine ⟨total, ?_, by simp only [UInt64.toNat_zero] at value; omega⟩
  simp only [getTotalReserveBalance, indicesOk, bind, Except.bind]
  exact folded

/-- The total that the base reward curve reads succeeds, at least one increment.

From PQ it adds the reserve to the active total, so it is at most one increment or the sum of the
effective balances, plus that sum.

That bound must fit 64 bits. -/
theorem getBaseRewardTotal_le_sum {config : Config} (within : state.RegistryWithinLimit)
    (fits : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) +
      effectiveBalanceSum state < 2 ^ 64) :
    ∃ total, getBaseRewardTotal config state = .ok total ∧
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ total ∧
      total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) +
        effectiveBalanceSum state := by
  obtain ⟨active, activeOk, low, -⟩ := getTotalActiveBalance_exists_ok within (by omega)
  have activeLe := (getTotalActiveBalance_bounds activeOk).2
  by_cases pq : Fork.pq ≤ fork
  · obtain ⟨reserve, reserveOk, reserveLe⟩ :=
      getTotalReserveBalance_le within (by omega)
    have sum : active.toNat + reserve.toNat < 2 ^ 64 := by omega
    refine ⟨active + reserve, ?_, ?_, ?_⟩
    · simp only [getBaseRewardTotal, activeOk, pq, ↓reduceIte, reserveOk, liftArith,
        addChecked_of_lt sum, Except.mapError, bind, Except.bind]
    · rw [UInt64.le_iff_toNat_le, toNat_add_of_lt sum]
      exact Nat.le_trans (UInt64.le_iff_toNat_le.mp low) (Nat.le_add_right _ _)
    · rw [toNat_add_of_lt sum]
      omega
  · refine ⟨active, ?_, low, by omega⟩
    simp only [getBaseRewardTotal, activeOk, pq, ↓reduceIte, bind, Except.bind, pure, Except.pure]

/-- The total that the base reward curve reads succeeds, at least one increment.

From PQ it adds the reserve to the active total, so it is at most one increment or the budget, plus
the budget.

The sum of the effective balances must be at most the budget, and that bound must fit. -/
theorem getBaseRewardTotal_le {config : Config} {budget : Nat} (within : state.RegistryWithinLimit)
    (summed : effectiveBalanceSum state ≤ budget)
    (fits : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget + budget < 2 ^ 64) :
    ∃ total, getBaseRewardTotal config state = .ok total ∧
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ total ∧
      total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat budget + budget := by
  have wider := max_le_max_left preset.EFFECTIVE_BALANCE_INCREMENT.toNat summed
  obtain ⟨total, ok, low, high⟩ := getBaseRewardTotal_le_sum (config := config) within (by omega)
  exact ⟨total, ok, low, by omega⟩

/-- A filtered sum is the sum of the values that pass, with zero for the others. -/
private theorem sum_filter_eq_sum_ite {α : Type} (p : α → Bool) (f : α → Nat) :
    ∀ l : List α, ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum
  | [] => rfl
  | a :: rest => by
    have ih := sum_filter_eq_sum_ite p f rest
    by_cases pass : p a = true <;> simp [pass, ih]

/-- A sum over the entries of an array is the sum over its positions. -/
private theorem sum_zipIdx_eq_sum_range {α : Type} (a : Array α) (g : α × Nat → Nat) :
    (a.toList.zipIdx.map g).sum =
      ((List.range a.size).map fun j => ((a[j]?).map fun v => g (v, j)).getD 0).sum := by
  congr 1
  apply List.ext_getElem
  · simp
  · intro i first second
    simp [List.getElem_zipIdx, Array.getElem?_eq_getElem (by simpa using first)]

/-- The plain sum of the effective balances of the active set at an epoch.

It has no floor of one increment, unlike the total active balance.

From PQ the active set is the attesting set. -/
def activeEffectiveSum (state : BeaconState preset fork) (epoch : Epoch) : Nat :=
  sumMarked state.validators.data
    (markIndices state.validators.data.size (getActiveValidatorIndices state epoch))

/-- The plain sum of the effective balances of the reserve at an epoch. -/
def reserveEffectiveSum (state : BeaconState preset fork) (epoch : Epoch) : Nat :=
  ((state.validators.data.toList.zipIdx.filter (reserveEntry state epoch)).map
    (·.1.effectiveBalance.toNat)).sum

/-- The active set and the reserve at an epoch hold at most the sum of the effective balances.

These are the plain sums, without the floor of one increment that the total active balance adds.

The reserve leaves out each position that the active set marks. -/
theorem activeSum_add_reserveSum_le (epoch : Epoch) :
    activeEffectiveSum state epoch + reserveEffectiveSum state epoch ≤
      effectiveBalanceSum state := by
  rw [activeEffectiveSum, sumMarked_eq_sum, reserveEffectiveSum, sum_filter_eq_sum_ite,
    sum_zipIdx_eq_sum_range, effectiveBalanceSum_eq_sum_range, ← List.sum_map_add]
  refine sum_map_le_sum_map fun j member => ?_
  have lt := List.mem_range.mp member
  have read : state.validators.data[j]? = some state.validators.data[j] :=
    Array.getElem?_eq_getElem lt
  simp only [read, Option.map_some, Option.getD_some, reserveEntry, Array.getD_eq_getD_getElem?]
  split <;> split <;> simp_all

/-- The reserve that leaves the curve: the plain sum of the reserve of the previous epoch.

It counts only the validators that are not active at the current epoch. -/
def reserveDepartingSum (state : BeaconState preset fork) : Nat :=
  ((state.validators.data.toList.zipIdx.filter fun entry =>
    reserveEntry state (getPreviousEpoch state) entry &&
      !isActiveValidator entry.1 (getCurrentEpoch state)).map (·.1.effectiveBalance.toNat)).sum

/-- The reserve of the previous epoch is at most the active set and the reserve now.

It adds the reserve that leaves the curve. -/
theorem reserveEffectiveSum_previous_le :
    reserveEffectiveSum state (getPreviousEpoch state) ≤
      activeEffectiveSum state (getCurrentEpoch state) +
        reserveEffectiveSum state (getCurrentEpoch state) + reserveDepartingSum state := by
  rw [activeEffectiveSum, sumMarked_eq_sum, reserveEffectiveSum, reserveEffectiveSum,
    reserveDepartingSum, sum_filter_eq_sum_ite, sum_filter_eq_sum_ite, sum_filter_eq_sum_ite,
    sum_zipIdx_eq_sum_range, sum_zipIdx_eq_sum_range, sum_zipIdx_eq_sum_range,
    ← List.sum_map_add, ← List.sum_map_add]
  refine sum_map_le_sum_map fun j member => ?_
  have lt := List.mem_range.mp member
  have read : state.validators.data[j]? = some state.validators.data[j] :=
    Array.getElem?_eq_getElem lt
  simp only [read, Option.map_some, Option.getD_some, reserveEntry, Array.getD_eq_getD_getElem?]
  split <;> split <;> split <;> split <;> simp_all

/-- The total active balance is the active effective sum, floored at one increment. -/
theorem getTotalActiveBalance_eq_activeEffectiveSum {total : Gwei}
    (computed : getTotalActiveBalance state = .ok total) :
    total.toNat = max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      (activeEffectiveSum state (getCurrentEpoch state)) := by
  obtain ⟨-, fits, rfl⟩ := getTotalBalance_ok_iff.mp (getTotalActiveBalance_ok computed)
  rw [← activeEffectiveSum] at fits ⊢
  rw [UInt64.max_def]
  split
  · rename_i le
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]
    rw [UInt64.le_iff_toNat_le, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits] at le
    omega
  · rename_i lt
    rw [UInt64.le_iff_toNat_le, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits] at lt
    omega

/-- A sum over the positions that a test keeps reads each position's value from its entry. -/
private theorem sum_positions_eq {q : Validator × Nat → Bool} {lookup : Nat → Nat} :
    ∀ l : List (Validator × Nat), (∀ entry ∈ l, lookup entry.2 = entry.1.effectiveBalance.toNat) →
      ((l.filterMap fun entry => if q entry then some entry.2 else none).map lookup).sum =
        ((l.filter q).map fun entry => entry.1.effectiveBalance.toNat).sum
  | [], _ => rfl
  | entry :: rest, reads => by
    have ih := sum_positions_eq (q := q) rest fun other member =>
      reads other (List.mem_cons_of_mem _ member)
    have here := reads entry List.mem_cons_self
    by_cases pass : q entry = true <;> simp_all

/-- The reserve indices at an epoch read the reserve effective sum. -/
theorem sum_getReserveValidatorIndices {epoch : Epoch} {indices : List ValidatorIndex}
    (computed : getReserveValidatorIndices state epoch = .ok indices) :
    (indices.map fun index =>
        ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0).sum =
      reserveEffectiveSum state epoch := by
  let positions := state.validators.data.toList.zipIdx.filterMap fun entry =>
    if reserveEntry state epoch entry then some entry.2 else none
  rw [getReserveValidatorIndices_eq] at computed
  change liftArith (positions.mapM ofNatChecked) = _ at computed
  unfold liftArith Except.mapError at computed
  split at computed
  · cases computed
  · rename_i converted
    cases computed
    obtain ⟨small, rfl⟩ := mapM_ofNatChecked_eq_ok_iff.mp converted
    let lookup (j : Nat) := ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0
    have back : ∀ n ∈ positions, n.toUInt64.toNat = n := fun n member => by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (small n member)]
    rw [List.map_map]
    have same := List.map_congr_left (l := positions)
      (f := (fun index : ValidatorIndex =>
      ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0) ∘
        Nat.toUInt64) (g := lookup) fun n member => by
      simp only [Function.comp_apply, lookup, back n member]
    rw [same]
    refine sum_positions_eq (q := reserveEntry state epoch) (lookup := lookup) _
      fun entry member => ?_
    have read := List.mem_zipIdx_iff_getElem?.mp member
    simp only [lookup]
    rw [show state.validators.data[entry.2]? = some entry.1 by simpa using read]
    rfl

/-- Two states with one registry, attester records and epoch read the same base reward total.

That holds for errors too. -/
theorem getBaseRewardTotal_congr {config : Config} {other : BeaconState preset fork}
    (validators : other.validators = state.validators)
    (records : ∀ pq : .pq ≤ fork, other.attesterRecords pq = state.attesterRecords pq)
    (epoch : getCurrentEpoch other = getCurrentEpoch state) :
    getBaseRewardTotal config other = getBaseRewardTotal config state := by
  by_cases pq : Fork.pq ≤ fork
  · simp only [getBaseRewardTotal, getTotalReserveBalance, getReserveValidatorIndices,
      getTotalActiveBalance, getActiveValidatorIndicesChecked, getActiveValidatorIndices,
      getAttesterIndices, isAttestingValidator, getAttesterRecord?, getTotalBalance, pq,
      records pq, epoch, validators]
  · simp only [getBaseRewardTotal, getTotalActiveBalance, getActiveValidatorIndicesChecked,
      getTotalBalance, pq, ↓reduceIte, epoch, validators]

/-- From PQ, the reserve total is the reserve effective sum at the current epoch.

It succeeds when the effective balances fit 64 bits. -/
theorem getTotalReserveBalance_eq (within : state.RegistryWithinLimit)
    (summed : effectiveBalanceSum state < 2 ^ 64) :
    ∃ total, getTotalReserveBalance state = .ok total ∧
      total.toNat = reserveEffectiveSum state (getCurrentEpoch state) := by
  obtain ⟨indices, indicesOk, distinct, inside⟩ :=
    getReserveValidatorIndices_exists_ok within (getCurrentEpoch state)
  have bounded := sum_distinct_le_effectiveBalanceSum distinct fun index member =>
    (inside index member).1
  obtain ⟨total, folded, value⟩ := foldlM_reserveSum_ok summed indices 0
    (fun index member => (inside index member).1) (by simp only [UInt64.toNat_zero]; omega)
  refine ⟨total, ?_, ?_⟩
  · simp only [getTotalReserveBalance, indicesOk, bind, Except.bind]
    exact folded
  · rw [value, UInt64.toNat_zero, Nat.zero_add, sum_getReserveValidatorIndices indicesOk]

/-- From PQ, the total that the base reward curve reads succeeds within the sum of the effective
balances plus the floor deficit of the active total.

The active total is floored at one increment, so it adds at most that deficit to the plain active
sum. The active set and the reserve are disjoint, so their plain sums fit in the full sum. -/
theorem getBaseRewardTotal_le_deficit {config : Config} (pq : .pq ≤ fork)
    (within : state.RegistryWithinLimit)
    (guard : effectiveBalanceSum state + (preset.EFFECTIVE_BALANCE_INCREMENT.toNat -
      activeEffectiveSum state (getCurrentEpoch state)) < 2 ^ 64) :
    ∃ total, getBaseRewardTotal config state = .ok total ∧
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ total ∧
      total.toNat ≤ effectiveBalanceSum state + (preset.EFFECTIVE_BALANCE_INCREMENT.toNat -
        activeEffectiveSum state (getCurrentEpoch state)) := by
  obtain ⟨active, activeOk, low, -⟩ := getTotalActiveBalance_exists_ok within (by omega)
  have activeValue := getTotalActiveBalance_eq_activeEffectiveSum activeOk
  obtain ⟨reserve, reserveOk, reserveValue⟩ := getTotalReserveBalance_eq within (by omega)
  have apart := activeSum_add_reserveSum_le (state := state) (getCurrentEpoch state)
  have bound : active.toNat + reserve.toNat ≤ effectiveBalanceSum state +
      (preset.EFFECTIVE_BALANCE_INCREMENT.toNat -
        activeEffectiveSum state (getCurrentEpoch state)) := by
    rw [activeValue, reserveValue]
    omega
  have sum : active.toNat + reserve.toNat < 2 ^ 64 := by omega
  refine ⟨active + reserve, ?_, ?_, ?_⟩
  · simp only [getBaseRewardTotal, activeOk, pq, ↓reduceIte, reserveOk, liftArith,
      addChecked_of_lt sum, Except.mapError, bind, Except.bind]
  · rw [UInt64.le_iff_toNat_le, toNat_add_of_lt sum]
    exact Nat.le_trans (UInt64.le_iff_toNat_le.mp low) (Nat.le_add_right _ _)
  · rw [toNat_add_of_lt sum]
    exact bound

/-- Before PQ, the total that the base reward curve reads is the total active balance.

It succeeds when the effective balances fit 64 bits, at least one increment and at most one
increment or their sum. -/
theorem getBaseRewardTotal_le_of_lt_pq {config : Config} (before : fork < .pq)
    (within : state.RegistryWithinLimit) (summed : effectiveBalanceSum state < 2 ^ 64) :
    ∃ total, getBaseRewardTotal config state = .ok total ∧
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ total ∧
      total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) := by
  obtain ⟨active, activeOk, low, -⟩ := getTotalActiveBalance_exists_ok within summed
  have pq : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt before
  refine ⟨active, ?_, low, (getTotalActiveBalance_bounds activeOk).2⟩
  simp only [getBaseRewardTotal, activeOk, pq, ↓reduceIte, bind, Except.bind, pure, Except.pure]

/-- The stake that stops being active at the current epoch, as a plain sum of effective balances.

It counts the validators active at the previous epoch and not at the current one.

These are the validators whose exit epoch is the current epoch. -/
def exitingStake (state : BeaconState preset fork) : Nat :=
  ((state.validators.data.toList.zipIdx.filter fun entry =>
    isActiveValidator entry.1 (getPreviousEpoch state) &&
      !isActiveValidator entry.1 (getCurrentEpoch state)).map (·.1.effectiveBalance.toNat)).sum

/-- A marked sum of validators active at the previous epoch is bounded by the epoch now.

It is at most the active set and the reserve now, plus the stake that stops being active.

Each such validator is active now, in the active set or in the reserve, or else it leaves. -/
theorem sumMarked_le_of_previous (marks : Array Bool)
    (active : ∀ j (inside : j < state.validators.data.size), (marks[j]?).getD false = true →
      isActiveValidator state.validators.data[j] (getPreviousEpoch state) = true) :
    sumMarked state.validators.data marks ≤
      activeEffectiveSum state (getCurrentEpoch state) +
        reserveEffectiveSum state (getCurrentEpoch state) + exitingStake state := by
  rw [sumMarked_eq_sum, activeEffectiveSum, sumMarked_eq_sum, reserveEffectiveSum, exitingStake,
    sum_filter_eq_sum_ite, sum_filter_eq_sum_ite, sum_zipIdx_eq_sum_range,
    sum_zipIdx_eq_sum_range, ← List.sum_map_add, ← List.sum_map_add]
  refine sum_map_le_sum_map fun j member => ?_
  have lt := List.mem_range.mp member
  have before := active j lt
  have read : state.validators.data[j]? = some state.validators.data[j] :=
    Array.getElem?_eq_getElem lt
  simp only [read, Option.map_some, Option.getD_some, reserveEntry,
    Array.getD_eq_getD_getElem?] at before ⊢
  split <;> split <;> split <;> split <;> simp_all

end EthLib.Consensus
