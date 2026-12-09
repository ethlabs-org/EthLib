module

public import EthLib.Consensus.Proofs.Transition.DepartureQueue.Trace
import Batteries.Data.UInt

/-!
# The spend of one epoch of a balance queue

The calls of a trace that leave at one epoch spend at most one epoch of churn and one amount.

The first of them may carry the rest of an amount that spans several epochs.

The others take only the churn left in the epoch.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

/-- The amounts of the calls that leave at an epoch. -/
def DepartureQueueCall.spentAt (epoch : Nat) (calls : List DepartureQueueCall) : Nat :=
  ((calls.filter fun call => call.epoch.toNat = epoch).map (·.amount.toNat)).sum

/-- A call that leaves after its open queue epoch leaves at most one epoch of churn. -/
private theorem DepartureQueueCall.left_le_of_lt (call : DepartureQueueCall)
    (later : call.earliest.toNat < call.epoch.toNat) : call.left.toNat ≤ call.rate.toNat := by
  obtain ⟨placed, spent, fresh⟩ := churnQueue_spend call.computed
  rcases fresh with same | below
  · -- The call opens its epoch, so it starts from a whole epoch of churn.
    have opens : call.earliest < max call.earliest call.first := by
      rw [← same]
      exact UInt64.lt_iff_toNat_lt.mpr later
    rw [ite_eq_left opens, ← same, Nat.sub_self, Nat.zero_mul, Nat.add_zero] at spent
    omega
  · exact Nat.le_of_lt below

/-- The calls of a trace that leave at an epoch spend at most a bound fixed by the queue before.

Before the epoch it is one epoch of churn and one amount.

At the epoch it is the churn left, and after it nothing. -/
theorem DepartureQueueTrace.spentAt_le {earliest epoch : Epoch} {available left : Gwei}
    {calls : List DepartureQueueCall}
    (trace : DepartureQueueTrace earliest available calls epoch left) (at_ cap most : Nat)
    (rates : ∀ call ∈ calls, call.rate.toNat ≤ cap)
    (amounts : ∀ call ∈ calls, call.amount.toNat ≤ most) :
    DepartureQueueCall.spentAt at_ calls ≤
      if earliest.toNat < at_ then cap + most
      else if earliest.toNat = at_ then available.toNat else 0 := by
  induction trace with
  | nil => simp [DepartureQueueCall.spentAt]
  | cons call tail ih =>
    have rest := ih (fun c member => rates c (List.mem_cons_of_mem _ member))
      (fun c member => amounts c (List.mem_cons_of_mem _ member))
    have rate := rates call List.mem_cons_self
    have amount := amounts call List.mem_cons_self
    obtain ⟨placed, spent, fresh⟩ := churnQueue_spend call.computed
    have ordered := UInt64.le_iff_toNat_le.mp placed
    rw [UInt64.toNat_max] at ordered
    simp only [DepartureQueueCall.spentAt, List.filter_cons] at rest ⊢
    by_cases here : call.epoch.toNat = at_
    · simp only [here, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
      rw [ite_eq_right (by omega), ite_eq_left here] at rest
      by_cases before : call.earliest.toNat < at_
      · -- The call leaves after its open epoch, so at most a whole epoch is left.
        have left := call.left_le_of_lt (here ▸ before)
        rw [ite_eq_left before]
        omega
      · -- The open epoch is the epoch, so the call takes from the churn left in it.
        have same : call.earliest.toNat = at_ := by omega
        rw [ite_eq_right before, ite_eq_left same]
        have stays : max call.earliest call.first = call.earliest := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_max]
          omega
        have notOpen : ¬ call.earliest < max call.earliest call.first := by
          rw [stays]
          exact UInt64.lt_irrefl _
        rw [ite_eq_right notOpen, stays] at spent
        have zero : call.epoch.toNat - call.earliest.toNat = 0 := by omega
        rw [zero, Nat.zero_mul, Nat.add_zero] at spent
        omega
    · simp only [here, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases before : call.epoch.toNat < at_
      · rw [ite_eq_left before] at rest
        rw [ite_eq_left (Nat.lt_of_le_of_lt (le_of_max_le_left ordered) before)]
        exact rest
      · -- The call leaves after the epoch, and so does every later call.
        rw [ite_eq_right before, ite_eq_right here] at rest
        have zero := Nat.le_zero.mp rest
        rw [zero]
        split
        · exact Nat.zero_le _
        · split <;> exact Nat.zero_le _

end EthLib.Consensus.DirectSafety
