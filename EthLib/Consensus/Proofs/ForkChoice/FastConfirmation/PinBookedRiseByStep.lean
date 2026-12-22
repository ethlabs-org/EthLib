module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinSuffixRises

/-!
# The booked sources' suffix rises, step by step

`Run.postBookedRise` chooses each source's rise over the suffix from its booking step.

This file bounds their sum by a sum over the run's steps that chooses nothing.

At each step it adds the step's end rise of each source already booked by then, that step included.

A source counts as booked once a charge of the run so far has its index and its booked amount.

That sum is at most the sum of the whole run's rises.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- Whether a run's charges include one of `v`'s index at its booked amount. -/
def _root_.EthLib.Consensus.Run.bookedBy {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (booked : ValidatorIndex → ℕ) (v : ValidatorIndex) : Bool :=
  run.departureCharges.any fun charge => charge.index == v.toNat && charge.amount == booked v

/-- Each step's end rises of the sources of `S` booked up to and including that step, summed. -/
def _root_.EthLib.Consensus.Run.bookedRiseByStep (S : Finset ValidatorIndex)
    (booked : ValidatorIndex → ℕ) :
    {x y : ForkedBeaconState preset} → Run config checks x y → ℕ
  | _, _, .nil => 0
  | _, _, .snoc pre step => pre.bookedRiseByStep S booked +
      ∑ v ∈ S.filter (fun v => (pre.snoc step).bookedBy booked v = true),
        step.keyEndRise v.toNat

/-- One source's end rises at the steps from its booking on, summed. -/
private def maskedRise (booked : ValidatorIndex → ℕ) (v : ValidatorIndex) :
    {x y : ForkedBeaconState preset} → Run config checks x y → ℕ
  | _, _, .nil => 0
  | _, _, .snoc pre step => maskedRise booked v pre +
      if (pre.snoc step).bookedBy booked v then step.keyEndRise v.toNat else 0

/-- The step sum is the sum over the sources of each one's masked rises. -/
private theorem bookedRiseByStep_eq_sum {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (S : Finset ValidatorIndex) (booked : ValidatorIndex → ℕ) :
    run.bookedRiseByStep S booked = ∑ v ∈ S, maskedRise booked v run := by
  induction run with
  | nil => simp [Run.bookedRiseByStep, maskedRise]
  | snoc pre step ih =>
    simp only [Run.bookedRiseByStep, maskedRise, ih, Finset.sum_add_distrib, Finset.sum_filter]

/-- A source's masked rises are at most the run's rises of its key. -/
private theorem maskedRise_le_keyEndRise {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (booked : ValidatorIndex → ℕ) (v : ValidatorIndex) :
    maskedRise booked v run ≤ run.keyEndRise v.toNat := by
  induction run with
  | nil => simp [maskedRise, Run.keyEndRise]
  | snoc pre step ih =>
    simp only [maskedRise, Run.keyEndRise]
    split <;> omega

/-- A charge of a run keeps the source booked in every longer run. -/
private theorem bookedBy_of_mem {x y : ForkedBeaconState preset} (run : Run config checks x y)
    {booked : ValidatorIndex → ℕ} {v : ValidatorIndex} {charge : DepartureCharge}
    (member : charge ∈ run.departureCharges) (index : charge.index = v.toNat)
    (amount : charge.amount = booked v) : run.bookedBy booked v = true :=
  List.any_eq_true.mpr ⟨charge, member, by simp [index, amount]⟩

/-- From the step that books a source, each later step's rise is in its masked rises. -/
private theorem suffix_le_maskedRise {x mid after : ForkedBeaconState preset}
    (pre : Run config checks x mid) (step : Step config checks mid after)
    {booked : ValidatorIndex → ℕ} {v : ValidatorIndex} {charge : DepartureCharge}
    (charged : charge ∈ step.departureCharges) (index : charge.index = v.toNat)
    (amount : charge.amount = booked v) :
    ∀ {y : ForkedBeaconState preset} (post : Run config checks after y),
      ((Run.nil.snoc step).append post).keyEndRise v.toNat ≤
        maskedRise booked v (pre.append ((Run.nil.snoc step).append post))
  | _, .nil => by
    have booked' : (pre.snoc step).bookedBy booked v = true :=
      bookedBy_of_mem _ (List.mem_append_right _ charged) index amount
    simp only [Run.append, Run.keyEndRise, maskedRise, booked', ↓reduceIte]
    omega
  | _, .snoc post next => by
    have ih := suffix_le_maskedRise pre step charged index amount post
    have inRun : charge ∈ (pre.append ((Run.nil.snoc step).append post)).departureCharges := by
      rw [Run.departureCharges_append, Run.departureCharges_append]
      simp only [Run.departureCharges, List.nil_append, List.mem_append]
      exact .inr (.inl charged)
    have booked' : ((pre.append ((Run.nil.snoc step).append post)).snoc next).bookedBy
        booked v = true :=
      bookedBy_of_mem _ (List.mem_append_left _ inRun) index amount
    have unfold : ((Run.nil.snoc step).append (post.snoc next)).keyEndRise v.toNat =
        ((Run.nil.snoc step).append post).keyEndRise v.toNat + next.keyEndRise v.toNat := by
      simp only [Run.append, Run.keyEndRise]
    have masked : maskedRise booked v (pre.append ((Run.nil.snoc step).append (post.snoc next))) =
        maskedRise booked v (pre.append ((Run.nil.snoc step).append post)) +
          next.keyEndRise v.toNat := by
      change maskedRise booked v ((pre.append ((Run.nil.snoc step).append post)).snoc next) = _
      simp only [maskedRise, booked', ↓reduceIte]
    omega

/-- **The booked sources' suffix rises are at most the run's masked step sum.**

At each step the sum takes the sources booked by then, that step included; it chooses nothing. -/
theorem _root_.EthLib.Consensus.Run.sum_postBookedRise_le_bookedRiseByStep
    {split fin : BeaconState preset fork} (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    {S : Finset ValidatorIndex} {booked : ValidatorIndex → ℕ}
    (charged : PinPostBooked config checks run S booked) :
    ∑ v ∈ S, run.postBookedRise charged v ≤ run.bookedRiseByStep S booked := by
  rw [bookedRiseByStep_eq_sum]
  refine Finset.sum_le_sum fun v member => ?_
  obtain ⟨charge, -, index, amount, mid, after, pre, step, post, split', chargedStep, -, rise⟩ :=
    Classical.choose_spec (run.exists_postBookedRise charged member)
  have value : run.postBookedRise charged v =
      ((Run.nil.snoc step).append post).keyEndRise v.toNat := by
    unfold Run.postBookedRise
    simp only [member, ↓reduceDIte]
    exact rise
  rw [value, split']
  exact suffix_le_maskedRise pre step chargedStep index amount post

/-- **The masked step sum is at most the whole run's rises of the sources.** -/
theorem _root_.EthLib.Consensus.Run.bookedRiseByStep_le_keyEndRise
    {x y : ForkedBeaconState preset} (run : Run config checks x y) (S : Finset ValidatorIndex)
    (booked : ValidatorIndex → ℕ) :
    run.bookedRiseByStep S booked ≤ ∑ v ∈ S, run.keyEndRise v.toNat := by
  rw [bookedRiseByStep_eq_sum]
  exact Finset.sum_le_sum fun v _ => maskedRise_le_keyEndRise run booked v

/-- **From PQ, the pin's charged inflow fits three budgets, with rises budgeted per step.**

It is `Run.pinConsolidationInflow_le_suffix_budgets` with `R` bounding the masked step sum. -/
theorem _root_.EthLib.Consensus.Run.pinConsolidationInflow_le_step_budgets
    {split fin : BeaconState preset fork} (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (pq : .pq ≤ fork) (call : BeaconState preset fork) {S : Finset ValidatorIndex}
    {booked : ValidatorIndex → ℕ} (charged : PinPostBooked config checks run S booked)
    (inflow : pinConsolidationInflow 1 call fin ≤
      stake booked S + ∑ v ∈ S, (pinInflowMass fin v.toNat - booked v))
    {B R E : ℕ} (bookedBudget : stake booked S ≤ B)
    (riseBudget : run.bookedRiseByStep S booked ≤ R)
    (excessBudget : ∑ v ∈ S, min ((((fin.balances.data[v.toNat]?).map (·.toNat)).getD 0) -
          balanceAt fin v.toNat)
        ((((fin.validators.data[v.toNat]?).map fun w =>
            (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0) -
          balanceAt fin v.toNat) ≤ E) :
    pinConsolidationInflow 1 call fin ≤ B + R + E :=
  run.pinConsolidationInflow_le_suffix_budgets pq call charged inflow bookedBudget
    ((run.sum_postBookedRise_le_bookedRiseByStep charged).trans riseBudget) excessBudget

end EthLib.Consensus.Models.Network
