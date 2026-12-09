module

public import EthLib.Consensus.Proofs.Transition.Totality.ReservePotential
public import EthLib.Consensus.Proofs.Transition.Totality.RunStep

/-!
# Proofs: the reserve potential of a run

The bounds of a run supply each premise of `reservePotential_le_start`.

The registry bound is the load of the run, which bounds the registry at every state of it.

The funding at twice the budget comes from the bounds on the supply and the effective balances.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {fork : Base.Fork} {state : BeaconState preset fork}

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

end EthLib.Consensus
