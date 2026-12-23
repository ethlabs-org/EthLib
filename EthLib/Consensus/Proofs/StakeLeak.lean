module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

/-!
# Proofs: what a balance keeps under penalties that scale with its effective balance

An epoch penalty of a validator is its effective balance times a rate, over a common denominator.

The effective balance can rise above its opening value only by the credits and a fixed amount.

So the penalty on the rise is at most the credits.

The rates of the epochs add up to at most 1.

The balance then falls by at most the opening effective balance times the rates.
-/

@[expose] public section

namespace EthLib.Consensus

open Finset

/-- **A balance keeps its opening value less the penalties on the opening effective balance.**

Epoch `j` credits `credit j` and pays `penalty j`, and the balance after it is `balance (j + 1)`.

The penalty is at most the effective balance of the epoch times its rate over `denominator`.

That effective balance is at most `base + extra` plus the credits of the epochs before it.

The rates add up to at most the denominator.

Then `balance 0 * denominator` is at most `balance W * denominator` plus the rates.

The rates enter as `(base + extra)` times their sum. -/
theorem balance_keeps_of_rates {denominator base extra W : Nat}
    (rate credit penalty balance effective : Nat → Nat)
    (budget : ∑ j ∈ range W, rate j ≤ denominator)
    (paid : ∀ j < W, balance j + credit j ≤ balance (j + 1) + penalty j)
    (scaled : ∀ j < W, denominator * penalty j ≤ effective j * rate j)
    (raised : ∀ j < W, effective j ≤ base + extra + ∑ i ∈ range j, credit i) :
    balance 0 * denominator ≤
      balance W * denominator + (base + extra) * ∑ j ∈ range W, rate j := by
  -- The balance after `n` epochs, with its penalties, covers the opening balance and the credits.
  have kept : ∀ n ≤ W, balance 0 + ∑ j ∈ range n, credit j ≤
      balance n + ∑ j ∈ range n, penalty j := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro le
      rw [sum_range_succ, sum_range_succ]
      have := paid n (by omega)
      have := ih (by omega)
      omega
  -- The penalties on the rise are at most the credits, since the rates add up to at most 1.
  have credits_le : ∀ j < W, (∑ i ∈ range j, credit i) * rate j ≤
      (∑ i ∈ range W, credit i) * rate j := fun j lt =>
    Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset (range_mono (by omega)))
  have total : denominator * ∑ j ∈ range W, penalty j ≤
      (base + extra) * ∑ j ∈ range W, rate j +
        (∑ i ∈ range W, credit i) * ∑ j ∈ range W, rate j := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j mem => ?_
    have lt := Finset.mem_range.mp mem
    have first := scaled j lt
    have second := Nat.mul_le_mul_right (rate j) (raised j lt)
    have third := credits_le j lt
    rw [Nat.add_mul] at second
    omega
  have rates : (∑ i ∈ range W, credit i) * ∑ j ∈ range W, rate j ≤
      (∑ i ∈ range W, credit i) * denominator := Nat.mul_le_mul_left _ budget
  have final := Nat.mul_le_mul_right denominator (kept W le_rfl)
  rw [Nat.add_mul, Nat.add_mul] at final
  rw [Nat.mul_comm (∑ j ∈ range W, penalty j) denominator] at final
  omega

/-- **The lesser of a balance and its cap keeps its opening value, less penalties and payments.**

A sweep pays the balance above the cap, so it leaves this level alone.

Epoch `j` pays `penalty j` and the partial withdrawals `withdrawn j`.

The level falls by at most their sum.

The penalty is at most the effective balance of the epoch times its rate over `denominator`.

That effective balance is at most `base + extra` plus the rises of the level before it.

A rise counts the payments that come out of it, so a credit that a payment cancels counts once.

Then the level at `0` is at most the level at `W` plus the partial withdrawals.

It also loses the penalties that the rates give, each over `denominator`. -/
theorem level_keeps_of_rates {denominator base extra W : Nat}
    (rate penalty withdrawn level effective : Nat → Nat)
    (budget : ∑ j ∈ range W, rate j ≤ denominator)
    (fall : ∀ j < W, level j ≤ level (j + 1) + penalty j + withdrawn j)
    (scaled : ∀ j < W, denominator * penalty j ≤ effective j * rate j)
    (raised : ∀ j < W, effective j ≤ base + extra +
      ∑ i ∈ range j, (level (i + 1) + penalty i + withdrawn i - level i)) :
    level 0 * denominator ≤
      (level W + ∑ j ∈ range W, withdrawn j) * denominator +
        (base + extra) * ∑ j ∈ range W, rate j := by
  -- Add the payments back to the level, and the rises become credits.
  have lifted := balance_keeps_of_rates (denominator := denominator) (base := base)
    (extra := extra) (W := W) rate
    (fun j => level (j + 1) + penalty j + withdrawn j - level j) penalty
    (fun j => level j + ∑ i ∈ range j, withdrawn i) effective budget
    (fun j lt => by
      have := fall j lt
      rw [sum_range_succ]
      omega)
    scaled raised
  simpa using lifted

/-- **The effective balance is within the opening values plus the rises of the level.**

An effective balance is at most the larger of its opening value and the level plus the charges.

The level at the start is at most `base + extra`.

Then the effective balance of epoch `j` is at most `base + extra` plus the rises before it.

That is the sum that `level_keeps_of_rates` reads.

The levels must fall by at most the charges in each epoch before `j`. -/
theorem raised_of_effective_le_level {base extra : Nat}
    (penalty withdrawn level effective : Nat → Nat) {W : Nat}
    (fall : ∀ j < W, level j ≤ level (j + 1) + penalty j + withdrawn j)
    (opening : level 0 ≤ base + extra)
    (bound : ∀ j < W, effective j ≤ max base
      (level j + ∑ i ∈ range j, (penalty i + withdrawn i))) :
    ∀ j < W, effective j ≤ base + extra +
      ∑ i ∈ range j, (level (i + 1) + penalty i + withdrawn i - level i) := by
  -- The rises add up to the level at `j` plus the charges, less the opening level.
  have telescoped : ∀ n ≤ W, level 0 + ∑ i ∈ range n, (level (i + 1) + penalty i + withdrawn i -
      level i) = level n + ∑ i ∈ range n, (penalty i + withdrawn i) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro le
      rw [sum_range_succ, sum_range_succ]
      have := fall n (by omega)
      have := ih (by omega)
      omega
  intro j lt
  have := telescoped j lt.le
  have := bound j lt
  rcases Nat.le_total base (level j + ∑ i ∈ range j, (penalty i + withdrawn i)) with large | small
  · rw [Nat.max_eq_right large] at *
    omega
  · rw [Nat.max_eq_left small] at *
    omega

/-- The scores of `W` epochs in a leak add up to `W * s + bias * (W * (W + 1) / 2)`, at most.

A score is at most `s` at the opening and rises by at most `bias` each epoch.

Epoch `j` pays on the score after its own rise, `s + bias * (j + 1)`. -/
theorem sum_leakScores (s bias W : Nat) :
    ∑ j ∈ range W, (s + bias * (j + 1)) = W * s + bias * (W * (W + 1) / 2) := by
  have double : ∀ n, (∑ j ∈ range n, (j + 1)) * 2 = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Nat.add_mul, ih]; ring
  have gauss : ∑ j ∈ range W, (j + 1) = W * (W + 1) / 2 :=
    (Nat.div_eq_of_eq_mul_left (by omega) (double W).symm).symm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, gauss]
  simp [mul_comm]

/-- **A group of balances keeps its opening effective balance less the leak, up to the gaps.**

Each balance `b0 i` falls to `bW i` with `b0 i * D ≤ bW i * D + (e0 i + K) * T`.

Here `T ≤ D`.

The opening balances may sit `gap` below the opening effective balances in total.

Then the final balances are at least the opening effective balances times `(D - T) / D`.

They lose also the gap and `K` for each member. -/
theorem kept_le_of_leak {ι : Type*} (members : Finset ι) {D T K gap : Nat} (rates : T ≤ D)
    (e0 b0 bW : ι → Nat)
    (falls : ∀ i ∈ members, b0 i * D ≤ bW i * D + (e0 i + K) * T)
    (opening : ∑ i ∈ members, e0 i ≤ ∑ i ∈ members, b0 i + gap) :
    (∑ i ∈ members, e0 i) * (D - T) / D ≤ ∑ i ∈ members, bW i + gap + members.card * K := by
  by_cases zero : D = 0
  · subst zero
    simp
  have summed : (∑ i ∈ members, b0 i) * D ≤
      (∑ i ∈ members, bW i) * D + ((∑ i ∈ members, e0 i) + members.card * K) * T := by
    have spread : ∑ i ∈ members, (bW i * D + (e0 i + K) * T) =
        (∑ i ∈ members, bW i) * D + ((∑ i ∈ members, e0 i) + members.card * K) * T := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, add_mul, Finset.sum_const,
        nsmul_eq_mul, Nat.cast_id]
    rw [Finset.sum_mul, ← spread]
    exact Finset.sum_le_sum falls
  have positive : 0 < D := Nat.pos_of_ne_zero zero
  refine Nat.div_le_of_le_mul ?_
  have scaled := Nat.mul_le_mul_right D opening
  have cap := Nat.mul_le_mul_left (members.card * K) rates
  have first : (∑ i ∈ members, e0 i) * (D - T) + (∑ i ∈ members, e0 i) * T =
      (∑ i ∈ members, e0 i) * D := by rw [← Nat.mul_add]; congr 1; omega
  rw [Nat.add_mul] at scaled
  have expand : D * (∑ i ∈ members, bW i + gap + members.card * K) =
      (∑ i ∈ members, bW i) * D + gap * D + members.card * K * D := by ring
  have cross : ((∑ i ∈ members, e0 i) + members.card * K) * T =
      (∑ i ∈ members, e0 i) * T + members.card * K * T := by ring
  have swap : members.card * K * D = D * (members.card * K) := Nat.mul_comm _ _
  have swap' : members.card * K * T = T * (members.card * K) := Nat.mul_comm _ _
  omega

/-- **The rates of `n ≤ W` epochs add up to the three terms of the loss over `W`.**

Each epoch pays a flag rate.

It also pays an inactivity rate on a score of at most `m + bias * (j + 1)`.

Epoch `s` pays one slashing rate besides. -/
theorem sum_rates_le {flagR inactR slashR m bias s n W : Nat} (within : n ≤ W) :
    ∑ j ∈ range n, (flagR + inactR * (m + bias * (j + 1)) + if j = s then slashR else 0) ≤
      W * flagR + inactR * (W * m + bias * (W * (W + 1) / 2)) + slashR := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_leakScores]
  have flags : ∑ j ∈ range n, flagR = n * flagR := by simp
  have slash : ∑ j ∈ range n, (if j = s then slashR else 0) ≤ slashR := by
    rw [Finset.sum_ite_eq']
    split <;> omega
  have triangle : n * (n + 1) / 2 ≤ W * (W + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul within (by omega))
  have scores : n * m + bias * (n * (n + 1) / 2) ≤ W * m + bias * (W * (W + 1) / 2) :=
    Nat.add_le_add (Nat.mul_le_mul_right _ within) (Nat.mul_le_mul_left _ triangle)
  have first : n * flagR ≤ W * flagR := Nat.mul_le_mul_right _ within
  have second := Nat.mul_le_mul_left inactR scores
  omega

/-- **A level keeps its opening value, less a rate on the reserve, the payments and the bands.**

Epoch `j < n` pays `penalty j` and `withdrawn j`, and the level falls by at most their sum.

The penalty is at most the effective balance times the rate of the epoch, over `D`.

Epoch `0` has an effective balance of at most `reserve`.

Later epochs have one of at most their level plus the band `H`.

The level at the start is at most `reserve`, and at least `backed`.

The level after `n ≥ 1` epochs is at most `final + U`.

With no epoch, `backed` is at most `final`.

Then `backed` times `D` is at most the final value, the upward band and the payments, times `D`.

It also loses the reserve plus `H` times the loss `L` of the rates, which is at most `D`. -/
theorem validator_keeps_of_rates
    {D flagR inactR slashR m bias s n W H U L reserve backed final : Nat}
    (level penalty withdrawn effective : Nat → Nat) (within : n ≤ W)
    (fall : ∀ j < n, level j ≤ level (j + 1) + penalty j + withdrawn j)
    (scaled : ∀ j < n, D * penalty j ≤ effective j *
      (flagR + inactR * (m + bias * (j + 1)) + if j = s then slashR else 0))
    (first : 1 ≤ n → effective 0 ≤ reserve)
    (band : ∀ j, 1 ≤ j → j < n → effective j ≤ level j + H)
    (opening : level 0 ≤ reserve) (start : backed ≤ level 0)
    (stop : 1 ≤ n → level n ≤ final + U) (empty : n = 0 → backed ≤ final)
    (loss : W * flagR + inactR * (W * m + bias * (W * (W + 1) / 2)) + slashR ≤ L)
    (rates : L ≤ D) :
    backed * D ≤ (final + U + ∑ j ∈ range n, withdrawn j) * D + (reserve + H) * L := by
  rcases Nat.eq_zero_or_pos n with zero | positive
  · have := empty zero
    subst zero
    have := Nat.mul_le_mul_right D (empty rfl)
    simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero]
    calc backed * D ≤ final * D := this
      _ ≤ (final + U) * D := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.le_add_right _ _
  -- The rises add up to the level at `j` plus the charges, less the opening level.
  have telescoped : ∀ k ≤ n, level 0 + ∑ i ∈ range k, (level (i + 1) + penalty i + withdrawn i -
      level i) = level k + ∑ i ∈ range k, (penalty i + withdrawn i) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro le
      rw [sum_range_succ, sum_range_succ]
      have := fall k (by omega)
      have := ih (by omega)
      omega
  have raised : ∀ j < n, effective j ≤ reserve + H +
      ∑ i ∈ range j, (level (i + 1) + penalty i + withdrawn i - level i) := by
    intro j lt
    rcases Nat.eq_zero_or_pos j with rfl | later
    · have := first positive
      simp
      omega
    · have := band j later lt
      have := telescoped j lt.le
      omega
  have sumRates := sum_rates_le (flagR := flagR) (inactR := inactR) (slashR := slashR) (m := m)
    (bias := bias) (s := s) within
  have budget : ∑ j ∈ range n, (flagR + inactR * (m + bias * (j + 1)) +
      if j = s then slashR else 0) ≤ D := by omega
  have kept := level_keeps_of_rates (denominator := D) (base := reserve) (extra := H) (W := n)
    (fun j => flagR + inactR * (m + bias * (j + 1)) + if j = s then slashR else 0)
    penalty withdrawn level effective budget fall scaled raised
  have cap : (reserve + H) * ∑ j ∈ range n, (flagR + inactR * (m + bias * (j + 1)) +
      if j = s then slashR else 0) ≤ (reserve + H) * L :=
    Nat.mul_le_mul_left _ (by omega)
  have lower := Nat.mul_le_mul_right D start
  have upper : (level n + ∑ j ∈ range n, withdrawn j) * D ≤
      (final + U + ∑ j ∈ range n, withdrawn j) * D :=
    Nat.mul_le_mul_right _ (by have := stop positive; omega)
  omega

/-- **A group keeps its backed stake, less a rate on its reserve, the payments and the bands.**

Each member satisfies `validator_keeps_of_rates`, with the loss `L` at most `D`.

Then the backed stakes add up to at most the final values, the upward bands and the payments.

They also lose `H` for each member and the reserves times `L` over `D`.

It needs no rounding up. -/
theorem group_keeps_of_rates {ι : Type*} (members : Finset ι) {D L H U : Nat} (positive : 0 < D)
    (rates : L ≤ D)
    (backed final reserve withdrawn : ι → Nat)
    (keeps : ∀ i ∈ members, backed i * D ≤ (final i + U + withdrawn i) * D +
      (reserve i + H) * L) :
    ∑ i ∈ members, backed i ≤ ∑ i ∈ members, final i + (U + H) * members.card +
      ∑ i ∈ members, withdrawn i + (∑ i ∈ members, reserve i) * L / D := by
  have summed : (∑ i ∈ members, backed i) * D ≤
      (∑ i ∈ members, final i + U * members.card + ∑ i ∈ members, withdrawn i) * D +
        ((∑ i ∈ members, reserve i) + H * members.card) * L := by
    have spread : ∑ i ∈ members, ((final i + U + withdrawn i) * D + (reserve i + H) * L) =
        (∑ i ∈ members, final i + U * members.card + ∑ i ∈ members, withdrawn i) * D +
          ((∑ i ∈ members, reserve i) + H * members.card) * L := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul,
        Nat.cast_id]
      ring
    rw [Finset.sum_mul, ← spread]
    exact Finset.sum_le_sum keeps
  have bands : H * members.card * L ≤ H * members.card * D := Nat.mul_le_mul_left _ rates
  generalize ∑ i ∈ members, backed i = B at summed ⊢
  generalize ∑ i ∈ members, final i = F at summed ⊢
  generalize ∑ i ∈ members, withdrawn i = P at summed ⊢
  generalize ∑ i ∈ members, reserve i = R at summed ⊢
  generalize members.card = c at summed bands ⊢
  -- Split the product on the right, and round the quotient down.
  have spread : (R + H * c) * L = R * L + H * c * L := by ring
  have shifted : (F + (U + H) * c + P) * D = (F + U * c + P) * D + H * c * D := by ring
  have division := Nat.div_add_mod (R * L) D
  have remainder := Nat.mod_lt (R * L) positive
  have wide : (F + (U + H) * c + P + R * L / D + 1) * D =
      (F + (U + H) * c + P) * D + D * (R * L / D) + D := by ring
  have below : B * D < (F + (U + H) * c + P + R * L / D + 1) * D := by omega
  have := Nat.lt_of_mul_lt_mul_right below
  omega

/-- **The steady stake that a window leaves, less its losses, is at most the total at its end.**

Here `D` is the denominator of the loss rate and `L` the loss, with the reserve times `L` over `D`.

The group bound holds if `L ≤ D`, and the backed stake is at most the reserve.

The final values of the stayers and the booked prices of the leavers add up to `sumFinal`.

That is at most the total plus the booked prices.

The payments are at most the orbit's extra and the partial withdrawals.

The departures are at most `exited`.

If `L` is above `D`, the loss alone passes the reserve, so the left side is 0. -/
theorem kept_sub_le_total {backed reserve L D bands orbit exited sumFinal sumWithdrawn booked
    partials total : Nat} (positive : 0 < D) (reserved : backed ≤ reserve)
    (group : L ≤ D → backed ≤ sumFinal + bands + sumWithdrawn + reserve * L / D)
    (stayers : sumFinal ≤ total + booked) (paid : sumWithdrawn ≤ orbit + partials)
    (exits : booked + partials ≤ exited) :
    backed - (reserve * L / D + 1 + bands + orbit + exited) ≤ total := by
  by_cases rates : L ≤ D
  · have := group rates
    omega
  · have large : reserve ≤ reserve * L / D := by
      rw [Nat.le_div_iff_mul_le positive]
      exact Nat.mul_le_mul_left _ (by omega)
    omega

end EthLib.Consensus
