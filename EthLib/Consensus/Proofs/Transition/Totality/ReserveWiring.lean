module

public import EthLib.Consensus.Proofs.Transition.Totality.ReservePotential
public import EthLib.Consensus.Proofs.Transition.Totality.RunStep

/-!
# Proofs: the reserve potential of a run

The bounds of a run supply each premise of `reservePotential_le_start`.

The registry bound is the load of the run, which bounds the registry at every state of it.

The funding at twice the budget comes from the bounds on the supply and the effective balances.

A chain counts the deposit credit of its allowance inside the scaled sum of the potential.

The start bound then grows by the scaled credit and one rounding.

Before PQ the potential is zero, so a chain keeps any allowance with nothing reserved.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {fork : Base.Fork} {state : BeaconState preset fork}

/-! ## The potential with a credit -/

/-- Before PQ the potential is zero, whatever the credit. -/
theorem Preset.reservePotentialWith_of_lt_pq {budget registry high : Nat} {chained : Bool}
    (credit : Nat) (before : fork < .pq) :
    preset.reservePotentialWith config budget registry high chained credit state = 0 := by
  have notPq : ¬ Fork.pq ≤ fork := Nat.not_le_of_lt before
  unfold Preset.reservePotentialWith
  simp only [notPq, ↓reduceIte]

/-- A larger credit gives a larger potential. -/
theorem Preset.reservePotentialWith_mono {budget registry high : Nat} {chained : Bool}
    {low more : Nat} (le : low ≤ more) :
    preset.reservePotentialWith config budget registry high chained low state ≤
      preset.reservePotentialWith config budget registry high chained more state := by
  unfold Preset.reservePotentialWith Preset.reserveInner
  split
  · exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))) _
  · exact Nat.le_refl _

/-- Before PQ, a chain keeps any allowance of the reserve with nothing reserved. -/
theorem Preset.reserveKept_of_lt_pq {budget registry high allowance : Nat} {chained : Bool}
    (credit : Nat) (before : fork < .pq) :
    ∃ reserved, reserved +
      preset.reservePotentialWith config budget registry high chained credit state ≤ allowance :=
  ⟨0, by rw [preset.reservePotentialWith_of_lt_pq credit before]; exact Nat.zero_le _⟩

/-- A floor of a sum is at most the sum of the floors, plus one. -/
private theorem add_mul_div_le (a b n d : Nat) :
    (a + b) * n / d ≤ a * n / d + b * n / d + 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | positive
  · simp
  rw [Nat.add_mul]
  have whole := Nat.div_add_mod (a * n) d
  have other := Nat.div_add_mod (b * n) d
  have small := Nat.mod_lt (a * n) positive
  have small' := Nat.mod_lt (b * n) positive
  rw [Nat.div_le_iff_le_mul_add_pred positive, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  omega

/-- The potential with a credit is at most the start bound, plus the scaled credit and one.

It takes the premises of `reservePotential_le_start`. -/
theorem reservePotentialWith_le_start {budget registry high : Nat} {chained : Bool}
    (credit : Nat) (within : state.RegistryWithinLimit)
    (funded : stakeSum state + pendingDepositSum state ≤ 2 * budget)
    (distinct : ∀ electra : .pectra ≤ fork,
      ((state.pendingConsolidations electra).data.toList.map (·.sourceIndex.toNat)).Nodup)
    (carried : ∀ electra : .pectra ≤ fork,
      (state.consolidationBalanceToConsume electra).toNat ≤ budget)
    (queued : ∀ electra : .pectra ≤ fork,
      (state.pendingConsolidations electra).data.size ≤ preset.PENDING_CONSOLIDATIONS_LIMIT.toNat) :
    preset.reservePotentialWith config budget registry high chained credit state ≤
      preset.reserveStart config budget registry high chained (getCurrentEpoch state).toNat +
        credit * preset.reserveScaleNum / preset.reserveScaleDen + 1 := by
  have start := reservePotential_le_start (config := config) (registry := registry) (high := high)
    (chained := chained) within funded distinct carried queued
  rw [← preset.reservePotentialWith_zero] at start
  have inner : preset.reserveInner config budget registry high chained credit state =
      preset.reserveInner config budget registry high chained 0 state + credit := by
    unfold Preset.reserveInner
    omega
  unfold Preset.reservePotentialWith at start ⊢
  by_cases pq : Fork.pq ≤ fork
  · simp only [pq, ↓reduceIte] at start ⊢
    rw [inner]
    have split := add_mul_div_le (preset.reserveInner config budget registry high chained 0 state)
      credit preset.reserveScaleNum preset.reserveScaleDen
    omega
  · simp only [pq, ↓reduceIte]
    exact Nat.zero_le _

/-! ## The premises from the bounds of a run -/

/-- The stake of each validator is at most its effective balance plus its balance. -/
private theorem sum_zipWith_max_le {α β : Type} (f : α → Nat) (g : β → Nat) :
    ∀ (first : List α) (second : List β),
      (first.zipWith (fun a b => max (f a) (g b)) second).sum ≤
        (first.map f).sum + (second.map g).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: rest, b :: others => by
    have := sum_zipWith_max_le f g rest others
    simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons]
    have : max (f a) (g b) ≤ f a + g b := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega

/-- The stake sum is at most the effective balances plus the balances. -/
theorem stakeSum_le_effective_add_balance :
    stakeSum state ≤ effectiveBalanceSum state + balanceSum state :=
  sum_zipWith_max_le (fun v : Validator => v.effectiveBalance.toNat) (fun b : Gwei => b.toNat)
    state.validators.data.toList state.balances.data.toList

/-- Up to the last epoch, a run funds the reserve potential at twice the budget.

The effective balances and the balances with the pending deposits are each within the budget. -/
theorem RunBounded.reserveFunded {start : RunStart} {budget elapsed epochs lastEpoch : Nat}
    (holds : RunBounded config start budget elapsed state)
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (le : elapsed ≤ epochs) :
    stakeSum state + pendingDepositSum state ≤ 2 * budget := by
  have stake := stakeSum_le_effective_add_balance (state := state)
  have effective := holds.effective_le conditions le
  have supply := holds.supply.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right (preset.epochIssuanceBeforeAltair budget) le) _)
  have total := conditions.supply_le_budget
  omega

/-- Up to the last epoch, the reserve potential of a run state is within the start bound.

The registry bound is the load of the run, and the bounds of the run supply the other premises.

The pending consolidations must have distinct sources, and the churns must fit the budget. -/
theorem RunBounded.reservePotential_le_start {start : RunStart}
    {budget elapsed epochs lastEpoch high : Nat} {chained : Bool}
    (holds : RunBounded config start budget elapsed state)
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (le : elapsed ≤ epochs) (within : state.RegistryWithinLimit)
    (distinct : ∀ electra : .pectra ≤ fork,
      ((state.pendingConsolidations electra).data.toList.map (·.sourceIndex.toNat)).Nodup)
    (startLe : start.consolidationChurn ≤ budget)
    (least : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ budget)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ budget) :
    preset.reservePotential config budget start.load high chained state ≤
      preset.reserveStart config budget start.load high chained (getCurrentEpoch state).toNat :=
  EthLib.Consensus.reservePotential_le_start within (holds.reserveFunded conditions le) distinct
    (holds.consolidationChurn_le_budget startLe least increment) holds.consolidationQueue

/-- Up to the last epoch, the potential of a run state with a credit is within the start bound.

It adds the scaled credit and one to `RunBounded.reservePotential_le_start`. -/
theorem RunBounded.reservePotentialWith_le_start {start : RunStart}
    {budget elapsed epochs lastEpoch high : Nat} {chained : Bool} (credit : Nat)
    (holds : RunBounded config start budget elapsed state)
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (le : elapsed ≤ epochs) (within : state.RegistryWithinLimit)
    (distinct : ∀ electra : .pectra ≤ fork,
      ((state.pendingConsolidations electra).data.toList.map (·.sourceIndex.toNat)).Nodup)
    (startLe : start.consolidationChurn ≤ budget)
    (least : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ budget)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ budget) :
    preset.reservePotentialWith config budget start.load high chained credit state ≤
      preset.reserveStart config budget start.load high chained (getCurrentEpoch state).toNat +
        credit * preset.reserveScaleNum / preset.reserveScaleDen + 1 :=
  EthLib.Consensus.reservePotentialWith_le_start credit within
    (holds.reserveFunded conditions le) distinct
    (holds.consolidationChurn_le_budget startLe least increment) holds.consolidationQueue

end EthLib.Consensus
