module

public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.AttestingSets
import EthLib.Base.Proofs.Uint64
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Totality of the base reward total

The base reward total succeeds when the registry is within its limit and its sum fits 64 bits.

From PQ it is `getTotalActiveStake`, the stake of every active validator, attesting or not.

So it is at most the sum of the effective balances, or one increment.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {state : BeaconState preset fork}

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

/-- The stake that the PQ base reward reads, as a plain sum of effective balances.

It counts every validator active at the epoch, in the attesting set or not. -/
def stakeEffectiveSum (state : BeaconState preset fork) (epoch : Epoch) : Nat :=
  ((state.validators.data.toList.zipIdx.filter fun entry => isActiveValidator entry.1 epoch).map
    (·.1.effectiveBalance.toNat)).sum

/-- The stake is at most the sum of the effective balances. -/
theorem stakeEffectiveSum_le (epoch : Epoch) :
    stakeEffectiveSum state epoch ≤ effectiveBalanceSum state := by
  rw [stakeEffectiveSum, sum_filter_eq_sum_ite, sum_zipIdx_eq_sum_range,
    effectiveBalanceSum_eq_sum_range]
  refine sum_map_le_sum_map fun j _ => ?_
  cases state.validators.data[j]? with
  | none => simp
  | some v => by_cases active : isActiveValidator v epoch <;> simp [active]

/-- The total active stake succeeds when the effective balances fit 64 bits.

It is the stake, floored at one increment. -/
theorem getTotalActiveStake_exists_ok (within : state.RegistryWithinLimit)
    (summed : effectiveBalanceSum state < 2 ^ 64) :
    ∃ total, getTotalActiveStake state = .ok total ∧
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ total ∧
      total.toNat = max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
        (stakeEffectiveSum state (getCurrentEpoch state)) := by
  have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
  have bound : state.validators.data.size ≤ _ := within
  -- Each position of the registry fits 64 bits.
  have fits : ∀ entry ∈ state.validators.data.toList.zipIdx, entry.2 < 2 ^ 64 := by
    intro entry member
    have inside : entry.2 < state.validators.data.size := by
      simpa using (List.mem_zipIdx' member).1
    omega
  let positions := state.validators.data.toList.zipIdx.filterMap fun entry =>
    if isActiveValidator entry.1 (getCurrentEpoch state) then some entry.2 else none
  have member {n : Nat} (chosen : n ∈ positions) :
      n < 2 ^ 64 ∧ n < state.validators.data.size := by
    obtain ⟨entry, inZip, picked⟩ := List.mem_filterMap.mp chosen
    split at picked
    · rw [Option.some.injEq] at picked
      subst picked
      exact ⟨fits _ inZip, by simpa using (List.mem_zipIdx' inZip).1⟩
    · cases picked
  have converted : positions.mapM ofNatChecked = .ok (positions.map Nat.toUInt64) :=
    mapM_ofNatChecked_eq_ok_iff.mpr ⟨fun n chosen => (member chosen).1, rfl⟩
  have inside : ∀ index ∈ positions.map Nat.toUInt64, index.toNat < state.validators.data.size := by
    intro index chosen
    obtain ⟨n, inPositions, rfl⟩ := List.mem_map.mp chosen
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (member inPositions).1]
    exact (member inPositions).2
  -- The marked positions are those of the active validators, so the marked sum is the stake.
  have marked : sumMarked state.validators.data
      (markIndices state.validators.data.size (positions.map Nat.toUInt64)) =
      stakeEffectiveSum state (getCurrentEpoch state) := by
    rw [sumMarked_eq_sum, stakeEffectiveSum, sum_filter_eq_sum_ite, sum_zipIdx_eq_sum_range]
    refine congrArg List.sum (List.map_congr_left fun j range => ?_)
    have lt := List.mem_range.mp range
    have read : state.validators.data[j]? = some state.validators.data[j] :=
      Array.getElem?_eq_getElem lt
    have listed : (positions.map Nat.toUInt64).any (·.toNat == j) =
        isActiveValidator state.validators.data[j] (getCurrentEpoch state) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_map, beq_iff_eq]
      constructor
      · rintro ⟨_, ⟨n, chosen, rfl⟩, same⟩
        rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (member chosen).1] at same
        subst same
        obtain ⟨entry, inZip, picked⟩ := List.mem_filterMap.mp chosen
        split at picked
        · rename_i active
          rw [Option.some.injEq] at picked
          have at_ := List.mem_zipIdx_iff_getElem?.mp inZip
          rw [picked] at at_
          simp only [Array.getElem?_toList, read, Option.some.injEq] at at_
          rw [at_]
          exact active
        · cases picked
      · intro active
        refine ⟨j.toUInt64, ⟨j, List.mem_filterMap.mpr ⟨(state.validators.data[j], j), ?_, ?_⟩,
          rfl⟩, ?_⟩
        · exact List.mem_zipIdx_iff_getElem?.mpr (by simp [read])
        · simp [active]
        · have small : j < 2 ^ 64 := by
            have := Nat.lt_of_lt_of_le lt bound
            omega
          rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]
    simp only [getElem?_markIndices, lt, ↓reduceIte, Option.getD_some, listed, read,
      Option.map_some]
  have small := Nat.lt_of_le_of_lt (stakeEffectiveSum_le (state := state) (getCurrentEpoch state))
    summed
  have ok : getTotalActiveStake state = .ok (max preset.EFFECTIVE_BALANCE_INCREMENT
      (stakeEffectiveSum state (getCurrentEpoch state)).toUInt64) := by
    have listed : liftArith (positions.mapM ofNatChecked) =
        (.ok (positions.map Nat.toUInt64) : Except AccessorError _) := by
      rw [converted]
      rfl
    unfold getTotalActiveStake
    simp only [bind, Except.bind]
    rw [listed, ← marked]
    exact getTotalBalance_ok_iff.mpr ⟨inside, marked ▸ small, rfl⟩
  refine ⟨_, ok, ?_, ?_⟩
  · rw [UInt64.max_def]
    split
    · assumption
    · exact UInt64.le_refl _
  · rw [UInt64.max_def]
    split
    · rename_i le
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
      rw [UInt64.le_iff_toNat_le, Nat.toUInt64_eq, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt small] at le
      omega
    · rename_i lt
      rw [UInt64.le_iff_toNat_le, Nat.toUInt64_eq, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt small] at lt
      omega

/-- The total that the base reward curve reads succeeds, at least one increment.

It is at most one increment or the sum of the effective balances, plus that sum.

That bound must fit 64 bits.

From PQ it is the total active stake, before PQ the total active balance. -/
theorem getBaseRewardTotal_le_sum {config : Config} (within : state.RegistryWithinLimit)
    (fits : max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) +
      effectiveBalanceSum state < 2 ^ 64) :
    ∃ total, getBaseRewardTotal config state = .ok total ∧
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ total ∧
      total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) +
        effectiveBalanceSum state := by
  by_cases pq : Fork.pq ≤ fork
  · obtain ⟨stake, stakeOk, low, value⟩ := getTotalActiveStake_exists_ok within (by omega)
    have le := stakeEffectiveSum_le (state := state) (getCurrentEpoch state)
    refine ⟨stake, by simp only [getBaseRewardTotal, pq, ↓reduceIte, stakeOk], low, ?_⟩
    omega
  · have before := Nat.lt_of_not_le pq
    obtain ⟨active, activeOk, low, -⟩ := getTotalActiveBalance_exists_ok within (by omega)
      (AttestingSetsInRange.of_lt before state) (AttestingSetHeld.of_lt before state _)
    have activeLe := (getTotalActiveBalance_bounds activeOk).2
    refine ⟨active, ?_, low, by omega⟩
    simp only [getBaseRewardTotal, activeOk, pq, ↓reduceIte]

/-- The total that the base reward curve reads succeeds, at least one increment.

It is at most one increment or the budget, plus the budget.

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

/-- The plain sum of the effective balances of the active set at an epoch.

It has no floor of one increment, unlike the total active balance.

From PQ the active set is the attesting set. -/
def activeEffectiveSum (state : BeaconState preset fork) (epoch : Epoch) : Nat :=
  sumMarked state.validators.data
    (markIndices state.validators.data.size (getActiveValidatorIndices state epoch))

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

/-- Two states with one registry and epoch read the same base reward total.

That holds for errors too. -/
theorem getBaseRewardTotal_congr {config : Config} {other : BeaconState preset fork}
    (validators : other.validators = state.validators)
    (epoch : getCurrentEpoch other = getCurrentEpoch state) :
    getBaseRewardTotal config other = getBaseRewardTotal config state := by
  by_cases pq : Fork.pq ≤ fork
  · simp only [getBaseRewardTotal, getTotalActiveStake, getTotalBalance, pq, ↓reduceIte, epoch,
      validators]
  · simp only [getBaseRewardTotal, getTotalActiveBalance, getActiveValidatorIndicesChecked,
      getTotalBalance, pq, ↓reduceIte, ↓reduceDIte, epoch, validators]

/-- Before PQ, the total that the base reward curve reads is the total active balance.

It succeeds when the effective balances fit 64 bits.

It is at least one increment and at most one increment or their sum. -/
theorem getBaseRewardTotal_le_of_lt_pq {config : Config} (before : fork < .pq)
    (within : state.RegistryWithinLimit) (summed : effectiveBalanceSum state < 2 ^ 64) :
    ∃ total, getBaseRewardTotal config state = .ok total ∧
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ total ∧
      total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) := by
  obtain ⟨active, activeOk, low, -⟩ := getTotalActiveBalance_exists_ok within summed
    (AttestingSetsInRange.of_lt before state) (AttestingSetHeld.of_lt before state _)
  have pq : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt before
  refine ⟨active, ?_, low, (getTotalActiveBalance_bounds activeOk).2⟩
  simp only [getBaseRewardTotal, activeOk, pq, ↓reduceIte]

/-- The stake that stops being active at the current epoch, as a plain sum of effective balances.

It counts the validators active at the previous epoch and not at the current one.

These are the validators whose exit epoch is the current epoch. -/
def exitingStake (state : BeaconState preset fork) : Nat :=
  ((state.validators.data.toList.zipIdx.filter fun entry =>
    isActiveValidator entry.1 (getPreviousEpoch state) &&
      !isActiveValidator entry.1 (getCurrentEpoch state)).map (·.1.effectiveBalance.toNat)).sum

/-- A marked sum of validators active at the previous epoch is bounded by the epoch now.

It is at most the active stake now, plus the stake that stops being active.

Each such validator is active now, or else it leaves. -/
theorem sumMarked_le_of_previous (marks : Array Bool)
    (active : ∀ j (inside : j < state.validators.data.size), (marks[j]?).getD false = true →
      isActiveValidator state.validators.data[j] (getPreviousEpoch state) = true) :
    sumMarked state.validators.data marks ≤
      stakeEffectiveSum state (getCurrentEpoch state) + exitingStake state := by
  rw [sumMarked_eq_sum, stakeEffectiveSum, exitingStake, sum_filter_eq_sum_ite,
    sum_filter_eq_sum_ite, sum_zipIdx_eq_sum_range, sum_zipIdx_eq_sum_range, ← List.sum_map_add]
  refine sum_map_le_sum_map fun j member => ?_
  have lt := List.mem_range.mp member
  have before := active j lt
  have read : state.validators.data[j]? = some state.validators.data[j] :=
    Array.getElem?_eq_getElem lt
  simp only [read, Option.map_some, Option.getD_some] at before ⊢
  split <;> split <;> split <;> simp_all

end EthLib.Consensus
