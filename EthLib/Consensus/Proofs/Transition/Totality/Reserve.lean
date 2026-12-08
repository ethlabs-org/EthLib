module

public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Reserve
import EthLib.Base.Proofs.Uint64
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Totality of the PQ reserve accessors

The reserve indices, the reserve total and the total that the base reward curve reads succeed in a
registry within its limit whose effective balances fit 64 bits.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {state : BeaconState preset fork}

/-- The reserve indices at an epoch succeed in a registry within its limit.

They are distinct positions of the registry, by the state's reserve test. -/
theorem getReserveValidatorIndices_exists_ok (within : state.RegistryWithinLimit)
    (pqForkEpoch epoch : Epoch) :
    ∃ indices, getReserveValidatorIndices pqForkEpoch state epoch = .ok indices ∧
      (indices.map UInt64.toNat).Nodup ∧
      ∀ index ∈ indices, index.toNat < state.validators.data.size ∧
        ∃ validator, state.validators.data[index.toNat]? = some validator ∧
          isReserveValidator pqForkEpoch validator epoch = true := by
  have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  have bound : state.validators.data.size ≤ _ := within
  -- Each position of the registry fits 64 bits.
  have fits : ∀ entry ∈ state.validators.data.toList.zipIdx, entry.2 < 2 ^ 64 := by
    intro entry member
    have inside : entry.2 < state.validators.data.size := by
      simpa using (List.mem_zipIdx' member).1
    omega
  let positions := state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
    if isReserveValidator pqForkEpoch validator epoch then some index else none
  have small : ∀ n ∈ positions, n < 2 ^ 64 := by
    intro n member
    obtain ⟨⟨validator, index⟩, inZip, chosen⟩ := List.mem_filterMap.mp member
    by_cases reserve : isReserveValidator pqForkEpoch validator epoch = true
    · simp only [reserve, ↓reduceIte, Option.some.injEq] at chosen
      exact chosen ▸ fits _ inZip
    · simp [reserve] at chosen
  have converted : positions.mapM ofNatChecked = .ok (positions.map Nat.toUInt64) :=
    mapM_ofNatChecked_eq_ok_iff.mpr ⟨small, rfl⟩
  refine ⟨positions.map Nat.toUInt64, ?_, ?_, ?_⟩
  · unfold getReserveValidatorIndices liftArith Except.mapError
    rw [show (state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
      if isReserveValidator pqForkEpoch validator epoch then some index else none) = positions
      from rfl, converted]
  · have sorted := validatorPositions_sorted within (isReserveValidator pqForkEpoch · epoch)
    have same : positions.map Nat.toUInt64 = state.validators.data.toList.zipIdx.filterMap
        fun (validator, index) =>
          if isReserveValidator pqForkEpoch validator epoch then some index.toUInt64 else none := by
      simp only [positions, List.map_filterMap]
      congr 1
      funext entry
      split <;> rfl
    rw [same]
    exact List.pairwise_map.mpr (sorted.imp fun lt => Nat.ne_of_lt (UInt64.lt_iff_toNat_lt.mp lt))
  · intro index member
    obtain ⟨n, inPositions, rfl⟩ := List.mem_map.mp member
    obtain ⟨⟨validator, position⟩, inZip, chosen⟩ := List.mem_filterMap.mp inPositions
    by_cases reserve : isReserveValidator pqForkEpoch validator epoch = true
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
theorem getTotalReserveBalance_le (within : state.RegistryWithinLimit) (pqForkEpoch : Epoch)
    (summed : effectiveBalanceSum state < 2 ^ 64) :
    ∃ total, getTotalReserveBalance pqForkEpoch state = .ok total ∧
      total.toNat ≤ effectiveBalanceSum state := by
  obtain ⟨indices, indicesOk, distinct, inside⟩ :=
    getReserveValidatorIndices_exists_ok within pqForkEpoch (getCurrentEpoch state)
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
      getTotalReserveBalance_le within config.PQ_FORK_EPOCH (by omega)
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

/-- From PQ, an active validator is not in the reserve, at any epoch.

A replaced validator leaves the active set at its handover epoch, which is when it joins the
reserve. Any other reserve validator is not yet activated. -/
theorem isReserveValidator_eq_false_of_active (pq : .pq ≤ fork) (pqForkEpoch : Epoch)
    {validator : Validator} {epoch : Epoch}
    (active : isActiveValidatorAtFork fork validator epoch = true) :
    isReserveValidator pqForkEpoch validator epoch = false := by
  simp only [isActiveValidatorAtFork, pq, ↓reduceIte, isActiveValidator, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at active
  obtain ⟨notHandedOver, activated, _⟩ := active
  unfold isReserveValidator
  split
  · rename_i replaced
    have before : ¬ validator.activationEligibilityEpoch ≤ epoch := fun handedOver => by
      simp [replaced, handedOver] at notHandedOver
    simp [before]
  · simp

/-- Two disjoint filters of a list sum to at most the whole list. -/
private theorem sum_filter_add_sum_filter_le {α : Type} (f : α → Nat) (p q : α → Bool)
    (apart : ∀ a, p a = true → q a = false) :
    ∀ l : List α, ((l.filter p).map f).sum + ((l.filter q).map f).sum ≤ (l.map f).sum
  | [] => by simp
  | a :: rest => by
    have ih := sum_filter_add_sum_filter_le f p q apart rest
    by_cases first : p a = true
    · simp [first, apart a first]
      omega
    · by_cases second : q a = true
      · simp [first, second]
        omega
      · simp [first, second]
        omega

/-- From PQ, the effective balances of the active set and of the reserve at an epoch sum to at most
the sum of all the effective balances.

These are the plain sums, without the floor of one increment that the total active balance adds. -/
theorem activeSum_add_reserveSum_le (pq : .pq ≤ fork) (pqForkEpoch epoch : Epoch) :
    ((state.validators.data.toList.filter fun validator =>
        isActiveValidatorAtFork fork validator epoch).map (·.effectiveBalance.toNat)).sum +
      ((state.validators.data.toList.filter fun validator =>
        isReserveValidator pqForkEpoch validator epoch).map (·.effectiveBalance.toNat)).sum ≤
      effectiveBalanceSum state :=
  sum_filter_add_sum_filter_le _ _ _
    (fun _ active => isReserveValidator_eq_false_of_active pq pqForkEpoch active) _

/-- The plain sum of the effective balances of the validators active at an epoch, at the fork.

It has no floor of one increment, unlike the total active balance. -/
def activeEffectiveSum (state : BeaconState preset fork) (epoch : Epoch) : Nat :=
  ((state.validators.data.toList.filter fun validator =>
    isActiveValidatorAtFork fork validator epoch).map (·.effectiveBalance.toNat)).sum

/-- The plain sum of the effective balances of the reserve at an epoch. -/
def reserveEffectiveSum (pqForkEpoch : Epoch) (state : BeaconState preset fork)
    (epoch : Epoch) : Nat :=
  ((state.validators.data.toList.filter fun validator =>
    isReserveValidator pqForkEpoch validator epoch).map (·.effectiveBalance.toNat)).sum

/-- A filtered sum is the sum of the values that pass, with zero for the others. -/
private theorem sum_filter_eq_sum_ite {α : Type} (p : α → Bool) (f : α → Nat) :
    ∀ l : List α, ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum
  | [] => rfl
  | a :: rest => by
    have ih := sum_filter_eq_sum_ite p f rest
    by_cases pass : p a = true <;> simp [pass, ih]

/-- A sum over an array is the sum over its positions. -/
private theorem sum_toList_eq_sum_range {α : Type} (a : Array α) (g : α → Nat) :
    (a.toList.map g).sum = ((List.range a.size).map fun j => ((a[j]?).map g).getD 0).sum := by
  congr 1
  apply List.ext_getElem
  · simp
  · intro i first second
    simp [Array.getElem?_eq_getElem (by simpa using first)]

/-- The active total marks exactly the validators active at the fork, so its plain sum is the
active effective sum. -/
theorem sumMarked_active_eq (within : state.RegistryWithinLimit) (epoch : Epoch) :
    sumMarked state.validators.data
        (markIndices state.validators.data.size (getActiveValidatorIndices state epoch)) =
      activeEffectiveSum state epoch := by
  rw [sumMarked_eq_sum, activeEffectiveSum, sum_filter_eq_sum_ite,
    sum_toList_eq_sum_range state.validators.data]
  refine congrArg List.sum (List.map_congr_left fun j member => ?_)
  have lt := List.mem_range.mp member
  have read : state.validators.data[j]? = some state.validators.data[j] :=
    Array.getElem?_eq_getElem lt
  rw [getElem?_markIndices, read]
  simp only [lt, ↓reduceIte, Option.getD_some, Option.map_some]
  have marked : (getActiveValidatorIndices state epoch).any (·.toNat == j) =
      isActiveValidatorAtFork fork state.validators.data[j] epoch := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨index, listed, rfl⟩
      obtain ⟨validator, found, active⟩ := (mem_getActiveValidatorIndices within).mp listed
      rw [read] at found
      cases found
      exact active
    · intro active
      refine ⟨j.toUInt64, (mem_getActiveValidatorIndices within).mpr ⟨_, ?_, active⟩,
        toNat_toUInt64_of_lt within lt⟩
      rw [toNat_toUInt64_of_lt within lt]
      exact read
  rw [marked]

/-- The total active balance is the active effective sum, floored at one increment. -/
theorem getTotalActiveBalance_toNat_of_within (within : state.RegistryWithinLimit) {total : Gwei}
    (computed : getTotalActiveBalance state = .ok total) :
    total.toNat = max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      (activeEffectiveSum state (getCurrentEpoch state)) := by
  obtain ⟨-, fits, rfl⟩ := getTotalBalance_ok_iff.mp (getTotalActiveBalance_ok computed)
  rw [sumMarked_active_eq within] at fits ⊢
  rw [UInt64.max_def]
  split
  · rename_i le
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]
    rw [UInt64.le_iff_toNat_le, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits] at le
    omega
  · rename_i lt
    rw [UInt64.le_iff_toNat_le, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits] at lt
    omega

/-- A sum over the positions that a filter keeps reads each position's value from its entry. -/
private theorem sum_positions_eq {q : Validator → Bool} {lookup : Nat → Nat} :
    ∀ l : List (Validator × Nat), (∀ entry ∈ l, lookup entry.2 = entry.1.effectiveBalance.toNat) →
      ((l.filterMap fun (validator, index) =>
          if q validator then some index else none).map lookup).sum =
        ((l.filter fun entry => q entry.1).map fun entry => entry.1.effectiveBalance.toNat).sum
  | [], _ => rfl
  | (validator, index) :: rest, reads => by
    have ih := sum_positions_eq (q := q) rest fun entry member =>
      reads entry (List.mem_cons_of_mem _ member)
    have here := reads (validator, index) List.mem_cons_self
    by_cases pass : q validator = true <;> simp_all

/-- The reserve indices at an epoch read the reserve effective sum. -/
theorem sum_getReserveValidatorIndices
    {pqForkEpoch epoch : Epoch} {indices : List ValidatorIndex}
    (computed : getReserveValidatorIndices pqForkEpoch state epoch = .ok indices) :
    (indices.map fun index =>
        ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0).sum =
      reserveEffectiveSum pqForkEpoch state epoch := by
  unfold getReserveValidatorIndices liftArith Except.mapError at computed
  split at computed
  · cases computed
  · rename_i converted
    cases computed
    obtain ⟨small, rfl⟩ := mapM_ofNatChecked_eq_ok_iff.mp converted
    let lookup (j : Nat) := ((state.validators.data[j]?).map (·.effectiveBalance.toNat)).getD 0
    have back : ∀ n ∈ (state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
        if isReserveValidator pqForkEpoch validator epoch then some index else none),
        n.toUInt64.toNat = n := fun n member => by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (small n member)]
    rw [List.map_map]
    have same := List.map_congr_left (l := state.validators.data.toList.zipIdx.filterMap
        fun (validator, index) =>
          if isReserveValidator pqForkEpoch validator epoch then some index else none)
      (f := (fun index : ValidatorIndex =>
      ((state.validators.data[index.toNat]?).map (·.effectiveBalance.toNat)).getD 0) ∘
        Nat.toUInt64) (g := lookup) fun n member => by
      simp only [Function.comp_apply, lookup, back n member]
    rw [same]
    refine (sum_positions_eq (q := fun validator => isReserveValidator pqForkEpoch validator epoch)
      (lookup := lookup) _ fun entry member => ?_).trans ?_
    · have read := List.mem_zipIdx_iff_getElem?.mp member
      simp only [lookup]
      rw [show state.validators.data[entry.2]? = some entry.1 by simpa using read]
      rfl
    · rw [reserveEffectiveSum]
      conv_rhs => rw [← List.zipIdx_map_fst 0 state.validators.data.toList]
      rw [List.filter_map, List.map_map]
      rfl

/-- Two states with one registry at one epoch read the same base reward total, errors included. -/
theorem getBaseRewardTotal_congr {config : Config} {other : BeaconState preset fork}
    (validators : other.validators = state.validators)
    (epoch : getCurrentEpoch other = getCurrentEpoch state) :
    getBaseRewardTotal config other = getBaseRewardTotal config state := by
  simp only [getBaseRewardTotal, getTotalReserveBalance, getReserveValidatorIndices,
    getTotalActiveBalance, getActiveValidatorIndicesChecked, getTotalBalance, epoch, validators]

/-- From PQ, the reserve total is the reserve effective sum at the current epoch.

It succeeds when the effective balances fit 64 bits. -/
theorem getTotalReserveBalance_eq (within : state.RegistryWithinLimit) (pqForkEpoch : Epoch)
    (summed : effectiveBalanceSum state < 2 ^ 64) :
    ∃ total, getTotalReserveBalance pqForkEpoch state = .ok total ∧
      total.toNat = reserveEffectiveSum pqForkEpoch state (getCurrentEpoch state) := by
  obtain ⟨indices, indicesOk, distinct, inside⟩ :=
    getReserveValidatorIndices_exists_ok within pqForkEpoch (getCurrentEpoch state)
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
  have activeValue := getTotalActiveBalance_toNat_of_within within activeOk
  obtain ⟨reserve, reserveOk, reserveValue⟩ :=
    getTotalReserveBalance_eq within config.PQ_FORK_EPOCH (by omega)
  have apart := activeSum_add_reserveSum_le (state := state) pq config.PQ_FORK_EPOCH
    (getCurrentEpoch state)
  rw [← activeEffectiveSum, ← reserveEffectiveSum] at apart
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

end EthLib.Consensus
