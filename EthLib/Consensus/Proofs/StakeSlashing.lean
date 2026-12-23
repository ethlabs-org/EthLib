module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Proofs: the whistleblower rewards of a window are paid once for each slashed validator

A validator is slashed once.

The reward for it is at most its effective balance over the quotient.

That effective balance is its opening one plus what it was credited, and the rewards are credits.

So the rewards bound themselves: a reward raises a balance that can be slashed later.
-/

@[expose] public section

namespace EthLib.Consensus

open Finset

/-- **The rewards of the slashed validators are at most the rest over the quotient less one.**

The members of `slashed` are the validators slashed in the window, each once.

A reward `reward v` is at most `effective v / quotient`.

The effective balance of `v` is at most its opening one `opening v` plus its credits `credit v`.

The openings add up to at most `X`, and the credits to at most `C` plus the rewards.

Then the rewards add up to at most `(X + C) / (quotient - 1)`. -/
theorem slashingRewards_le {ι : Type*} (slashed : Finset ι) {quotient X C : Nat}
    (large : 2 ≤ quotient) (reward effective opening credit : ι → Nat)
    (paid : ∀ v ∈ slashed, reward v ≤ effective v / quotient)
    (raised : ∀ v ∈ slashed, effective v ≤ opening v + credit v)
    (openings : ∑ v ∈ slashed, opening v ≤ X)
    (credits : ∑ v ∈ slashed, credit v ≤ C + ∑ v ∈ slashed, reward v) :
    ∑ v ∈ slashed, reward v ≤ (X + C) / (quotient - 1) := by
  have scaled : ∀ v ∈ slashed, quotient * reward v ≤ effective v := fun v member => by
    have := (Nat.le_div_iff_mul_le (by omega)).mp (paid v member)
    rwa [Nat.mul_comm] at this
  have summed : quotient * ∑ v ∈ slashed, reward v ≤ X + C + ∑ v ∈ slashed, reward v := by
    rw [Finset.mul_sum]
    calc ∑ v ∈ slashed, quotient * reward v
        ≤ ∑ v ∈ slashed, (opening v + credit v) :=
          Finset.sum_le_sum fun v member => (scaled v member).trans (raised v member)
      _ = ∑ v ∈ slashed, opening v + ∑ v ∈ slashed, credit v := Finset.sum_add_distrib
      _ ≤ X + C + ∑ v ∈ slashed, reward v := by omega
  refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
  have split : quotient * ∑ v ∈ slashed, reward v =
      (quotient - 1) * ∑ v ∈ slashed, reward v + ∑ v ∈ slashed, reward v := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  rw [Nat.mul_comm _ (quotient - 1)]
  omega

end EthLib.Consensus
