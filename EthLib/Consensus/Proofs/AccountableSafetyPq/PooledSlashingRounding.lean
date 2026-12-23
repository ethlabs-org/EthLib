module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Pooled slashing quotients against per-victim quotients

The spec pays `floor(effective / d)` per slashed victim; a pooled reading divides the sum once.

The pooled quotient is at least the sum of the per-victim quotients, and at most `n − 1` above it.
-/

@[expose] public section

namespace EthLib.Consensus.Models

/-- One division of a sum exceeds the sum of the two quotients by at most one. -/
theorem add_div_le_div_add_div_add_one (a b d : ℕ) : (a + b) / d ≤ a / d + b / d + 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | positive
  · simp
  · -- The two remainders add to less than `2 · d`, so the carry is at most one.
    have ha := Nat.div_add_mod a d
    have hb := Nat.div_add_mod b d
    have ra := Nat.mod_lt a positive
    have rb := Nat.mod_lt b positive
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul positive).mpr ?_)
    simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm (a / d), Nat.mul_comm (b / d)]
    omega

/-- **The sum of the per-victim quotients is at most the pooled quotient.** -/
theorem sum_div_le_div_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ) (d : ℕ) :
    ∑ i ∈ s, a i / d ≤ (∑ i ∈ s, a i) / d := by
  rcases Nat.eq_zero_or_pos d with rfl | positive
  · simp
  apply (Nat.le_div_iff_mul_le positive).mpr
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _

/-- **The pooled quotient is at most the sum of the per-victim quotients plus `n − 1`.**

Here `n` is the number of victims; with no victim both sides are `0`. -/
theorem div_sum_le_sum_div_add {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℕ)
    (d : ℕ) : (∑ i ∈ s, a i) / d ≤ ∑ i ∈ s, a i / d + (s.card - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s fresh ih =>
    rw [Finset.sum_insert fresh, Finset.sum_insert fresh, Finset.card_insert_of_notMem fresh]
    rcases s.eq_empty_or_nonempty with rfl | nonempty
    · simp
    · -- One more victim adds at most one carry to the pooled quotient.
      have carry := add_div_le_div_add_div_add_one (a j) (∑ i ∈ s, a i) d
      have positive := Finset.card_pos.mpr nonempty
      omega

/-- **With at most one victim, the pooled quotient is the per-victim sum.** -/
theorem div_sum_eq_sum_div_of_card_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℕ) (d : ℕ) (single : s.card ≤ 1) :
    (∑ i ∈ s, a i) / d = ∑ i ∈ s, a i / d := by
  have upper := div_sum_le_sum_div_add s a d
  have lower := sum_div_le_div_sum s a d
  omega

/-- **Known answer: two 36 ETH victims at `d = 4096` reach the slack of one.**

Pooled, `72,000,000,000 / 4096 = 17,578,125` Gwei; per victim, `2 · 8,789,062 = 17,578,124`. -/
theorem pooledSlashing_twoVictims :
    (36000000000 + 36000000000) / 4096 = 17578125 ∧
      36000000000 / 4096 + 36000000000 / 4096 = 17578124 := by
  decide

end EthLib.Consensus.Models
