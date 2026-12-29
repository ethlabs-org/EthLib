module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinKeyPath

/-!
# The pin's keys at its epoch ends: one end, then a whole run

The PQ pin's drift and ledger bridge read each key's effective balance at a few states of a run.

From PQ those balances change only at the slot steps that end an epoch.

So the pin weighs each key's rise and fall at each such end, by a coefficient per key and end.

`PinKeyEnds.oneEnd_le` bounds one end: the keys' weighted moves are at most the end's own bounds.

Each bound is a hypothesis, so the caller chooses it.

Within depth 4 the bounds are the end's kept rise and falls.

Past depth 4 the deep pin supplies its own at the ends that the window does not fix.

`Run.endAmount_keys_le` repeats it over every end of a run.

A rise can enter as two parts, `a + b`, and only `b` is summed against the end's bound.

The other part stays per key, weighed by its coefficient's positive part.

So a consolidation's inflow into a key can be paid by a per-key share instead of the end's bound.

`PinBranchDrift.runEndPartWeighted` weighs one end part by the end's offset from the run's start.

`PinBranchDrift.runEndPartWeighted_le_sum_mul` bounds it by the weights over the offsets.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## One epoch end -/

namespace PinKeyEnds

/-- A coefficient times an amount is at most the coefficient's positive part times it. -/
private theorem mul_le_max (c : ℤ) (n : ℕ) : c * (n : ℤ) ≤ max c 0 * (n : ℤ) :=
  Int.mul_le_mul_of_nonneg_right (le_max_left _ _) (Int.natCast_nonneg _)

/-- A coefficient times an amount is at most a bound's multiple, or at most `0`.

The bound holds for the keys that `p` selects, and the coefficient is at most `0` for the others. -/
private theorem mul_le_ite (p : Bool) (c : ℤ) (α n : ℕ) (inside : p = true → c ≤ α)
    (outside : p = false → c ≤ 0) :
    c * (n : ℤ) ≤ if p = true then (α : ℤ) * n else 0 := by
  cases p
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Int.mul_nonpos_of_nonpos_of_nonneg (outside rfl) (Int.natCast_nonneg _)
  · simp only [↓reduceIte]
    exact Int.mul_le_mul_of_nonneg_right (inside rfl) (Int.natCast_nonneg _)

/-- A bound's multiples over the keys that `p` selects are at most the bound times their total. -/
private theorem sum_ite_le {ν : Type} [DecidableEq ν] (K : Finset ν) (p : ν → Bool) (α B : ℕ)
    (n : ν → ℕ) (total : ∑ k ∈ K with p k = true, n k ≤ B) :
    ∑ k ∈ K, (if p k = true then (α : ℤ) * n k else 0) ≤ (α : ℤ) * B := by
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  exact Int.mul_le_mul_of_nonneg_left (by exact_mod_cast total) (Int.natCast_nonneg _)

/-- **One epoch end: the keys' weighted moves are at most the end's weighted bounds.**

Each key `k` rises by `a k + b k` and falls by `f k` at the end.

Its coefficients are `ρ k` on its rise and `φ k` on its fall.

The keys that `risers` selects rise by at most `R` in their `b` parts.

The keys that `fallers` selects fall by at most `F`.

For them the coefficients are at most `αR` and `αF`; for any other key they are at most `0`.

The `a` parts stay per key, at their coefficients' positive parts. -/
theorem oneEnd_le {ν : Type} [DecidableEq ν] (K : Finset ν) (risers fallers : ν → Bool)
    (ρ φ : ν → ℤ) (a b f : ν → ℕ) (αR αF R F : ℕ)
    (rises : ∑ k ∈ K with risers k = true, b k ≤ R)
    (falls : ∑ k ∈ K with fallers k = true, f k ≤ F)
    (riseIn : ∀ k ∈ K, risers k = true → ρ k ≤ αR)
    (riseOut : ∀ k ∈ K, risers k = false → ρ k ≤ 0)
    (fallIn : ∀ k ∈ K, fallers k = true → φ k ≤ αF)
    (fallOut : ∀ k ∈ K, fallers k = false → φ k ≤ 0) :
    ∑ k ∈ K, (ρ k * ((a k + b k : ℕ) : ℤ) + φ k * (f k : ℤ)) ≤
      (αR : ℤ) * R + (αF : ℤ) * F + ∑ k ∈ K, max (ρ k) 0 * (a k : ℤ) := by
  have each : ∀ k ∈ K, ρ k * ((a k + b k : ℕ) : ℤ) + φ k * (f k : ℤ) ≤
      max (ρ k) 0 * (a k : ℤ) + (if risers k = true then (αR : ℤ) * b k else 0) +
        (if fallers k = true then (αF : ℤ) * f k else 0) := by
    intro k member
    have partA := mul_le_max (ρ k) (a k)
    have partB := mul_le_ite (risers k) (ρ k) αR (b k) (riseIn k member) (riseOut k member)
    have partF := mul_le_ite (fallers k) (φ k) αF (f k) (fallIn k member) (fallOut k member)
    push_cast
    linarith
  have sumR := sum_ite_le K risers αR R b rises
  have sumF := sum_ite_le K fallers αF F f falls
  refine (Finset.sum_le_sum each).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

end PinKeyEnds

/-! ## Every end of a run -/

/-- An amount read at a slot step that ends an epoch, from the step's input and output.

Any other step reads `0`. -/
def _root_.EthLib.Consensus.Step.endAmount
    (f : ForkedBeaconState preset → ForkedBeaconState preset → ℤ) :
    {x y : ForkedBeaconState preset} → Step config checks x y → ℤ
  | before, after, .slot _ =>
    if getCurrentEpoch before.state < getCurrentEpoch after.state then f before after else 0
  | _, _, .block (fork := _fork) .. => 0

/-- An amount read at each slot step of a run that ends an epoch, summed. -/
def _root_.EthLib.Consensus.Run.endAmount
    (f : ForkedBeaconState preset → ForkedBeaconState preset → ℤ) :
    {x y : ForkedBeaconState preset} → Run config checks x y → ℤ
  | _, _, .nil => 0
  | _, _, .snoc pre step => pre.endAmount f + step.endAmount f

/-- A run's end amounts add over its two parts. -/
theorem _root_.EthLib.Consensus.Run.endAmount_append
    (f : ForkedBeaconState preset → ForkedBeaconState preset → ℤ)
    {x y z : ForkedBeaconState preset} (pre : Run config checks x y)
    (post : Run config checks y z) :
    (pre.append post).endAmount f = pre.endAmount f + post.endAmount f := by
  induction post with
  | nil => simp only [Run.append, Run.endAmount, add_zero]
  | snoc _ step ih => simp only [Run.append, Run.endAmount, ih, add_assoc]

/-- A run's end amounts of a sum are the sum of its end amounts. -/
theorem _root_.EthLib.Consensus.Run.endAmount_add
    (f g : ForkedBeaconState preset → ForkedBeaconState preset → ℤ)
    {x y : ForkedBeaconState preset} (run : Run config checks x y) :
    run.endAmount (fun z w => f z w + g z w) = run.endAmount f + run.endAmount g := by
  induction run with
  | nil => simp only [Run.endAmount, add_zero]
  | snoc pre step ih =>
    have one : step.endAmount (fun z w => f z w + g z w) = step.endAmount f + step.endAmount g := by
      cases step with
      | block => simp only [Step.endAmount, add_zero]
      | slot => simp only [Step.endAmount]; split <;> simp
    simp only [Run.endAmount, ih, one]
    ring

/-- A run's end amounts of a sum over keys are the sum over keys of its end amounts. -/
theorem _root_.EthLib.Consensus.Run.endAmount_sum {ν : Type} (K : Finset ν)
    (f : ν → ForkedBeaconState preset → ForkedBeaconState preset → ℤ)
    {x y : ForkedBeaconState preset} (run : Run config checks x y) :
    run.endAmount (fun z w => ∑ k ∈ K, f k z w) = ∑ k ∈ K, run.endAmount (f k) := by
  induction run with
  | nil => simp only [Run.endAmount, Finset.sum_const_zero]
  | snoc pre step ih =>
    have one : step.endAmount (fun z w => ∑ k ∈ K, f k z w) = ∑ k ∈ K, step.endAmount (f k) := by
      cases step with
      | block => simp only [Step.endAmount, Finset.sum_const_zero]
      | slot => simp only [Step.endAmount]; split <;> simp
    simp only [Run.endAmount, ih, one, Finset.sum_add_distrib]

/-- A run's end amounts grow with the amount read at each end. -/
theorem _root_.EthLib.Consensus.Run.endAmount_mono_of_le
    (f g : ForkedBeaconState preset → ForkedBeaconState preset → ℤ)
    {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (le : ∀ z w, f z w ≤ g z w) : run.endAmount f ≤ run.endAmount g := by
  induction run with
  | nil => simp only [Run.endAmount, le_refl]
  | snoc pre step ih =>
    have one : step.endAmount f ≤ step.endAmount g := by
      cases step with
      | block => simp only [Step.endAmount, le_refl]
      | slot => simp only [Step.endAmount]; split <;> simp [le]
    simp only [Run.endAmount]
    exact add_le_add ih one

/-- A run's end amounts of a negation are the negation of its end amounts. -/
theorem _root_.EthLib.Consensus.Run.endAmount_neg
    (f : ForkedBeaconState preset → ForkedBeaconState preset → ℤ)
    {x y : ForkedBeaconState preset} (run : Run config checks x y) :
    run.endAmount (fun z w => -f z w) = -run.endAmount f := by
  induction run with
  | nil => simp only [Run.endAmount, neg_zero]
  | snoc pre step ih =>
    have one : step.endAmount (fun z w => -f z w) = -step.endAmount f := by
      cases step with
      | block => simp [Step.endAmount]
      | slot => simp only [Step.endAmount]; split <;> simp
    simp only [Run.endAmount, ih, one, neg_add]

/-- A run's end amounts of a constant multiple are that multiple of its end amounts. -/
theorem _root_.EthLib.Consensus.Run.endAmount_const_mul (c : ℤ)
    (f : ForkedBeaconState preset → ForkedBeaconState preset → ℤ)
    {x y : ForkedBeaconState preset} (run : Run config checks x y) :
    run.endAmount (fun z w => c * f z w) = c * run.endAmount f := by
  induction run with
  | nil => simp only [Run.endAmount, mul_zero]
  | snoc pre step ih =>
    have one : step.endAmount (fun z w => c * f z w) = c * step.endAmount f := by
      cases step with
      | block => simp [Step.endAmount]
      | slot => simp only [Step.endAmount]; split <;> simp
    simp only [Run.endAmount, ih, one, mul_add]

/-- **Every end of a run: the keys' weighted moves are at most the ends' weighted bounds.**

`oneEnd_le` holds at each slot step of the run that ends an epoch, with that end's data.

The data are read from the step's input `z` and output `w`.

Summed over the ends, the keys' weighted moves are at most the weighted bounds.

The `a` parts stay per key and per end, at their coefficients' positive parts. -/
theorem _root_.EthLib.Consensus.Run.endAmount_keys_le {ν : Type} [DecidableEq ν]
    {x y : ForkedBeaconState preset} (run : Run config checks x y) (K : Finset ν)
    (risers fallers : ν → ForkedBeaconState preset → Bool)
    (ρ φ : ν → ForkedBeaconState preset → ℤ)
    (a b f : ν → ForkedBeaconState preset → ForkedBeaconState preset → ℕ)
    (αR αF R F : ForkedBeaconState preset → ℕ)
    (ends : ∀ (z w : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks z = .ok w),
      run.Contains (Step.slot computed) → getCurrentEpoch z.state < getCurrentEpoch w.state →
        (∑ k ∈ K with risers k z = true, b k z w ≤ R z) ∧
        (∑ k ∈ K with fallers k z = true, f k z w ≤ F z) ∧
        (∀ k ∈ K, risers k z = true → ρ k z ≤ αR z) ∧
        (∀ k ∈ K, risers k z = false → ρ k z ≤ 0) ∧
        (∀ k ∈ K, fallers k z = true → φ k z ≤ αF z) ∧
        (∀ k ∈ K, fallers k z = false → φ k z ≤ 0)) :
    run.endAmount (fun z w => ∑ k ∈ K,
        (ρ k z * ((a k z w + b k z w : ℕ) : ℤ) + φ k z * (f k z w : ℤ))) ≤
      run.endAmount (fun z _ => (αR z : ℤ) * R z + (αF z : ℤ) * F z) +
        run.endAmount (fun z w => ∑ k ∈ K, max (ρ k z) 0 * (a k z w : ℤ)) := by
  induction run with
  | nil => simp only [Run.endAmount, add_zero, le_refl]
  | @snoc middle last pre step ih =>
    have before := ih fun z w computed member crossing =>
      ends z w computed (.earlier member step) crossing
    have one : step.endAmount (fun z w => ∑ k ∈ K,
          (ρ k z * ((a k z w + b k z w : ℕ) : ℤ) + φ k z * (f k z w : ℤ))) ≤
        step.endAmount (fun z _ => (αR z : ℤ) * R z + (αF z : ℤ) * F z) +
          step.endAmount (fun z w => ∑ k ∈ K, max (ρ k z) 0 * (a k z w : ℤ)) := by
      cases step with
      | block => simp only [Step.endAmount, add_zero, le_refl]
      | slot computed =>
        simp only [Step.endAmount]
        split
        · rename_i crossing
          obtain ⟨rises, falls, riseIn, riseOut, fallIn, fallOut⟩ :=
            ends middle last computed (.last pre (Step.slot computed)) crossing
          exact PinKeyEnds.oneEnd_le K (risers · middle) (fallers · middle) (ρ · middle)
            (φ · middle) (a · middle last) (b · middle last) (f · middle last) (αR middle)
            (αF middle) (R middle) (F middle) rises falls riseIn riseOut fallIn fallOut
        · simp
    simp only [Run.endAmount]
    linarith

/-! ## A key's path, end by end -/

/-- A key's end rises are the end amounts of its effective balance's rise. -/
theorem _root_.EthLib.Consensus.Run.keyEndRise_eq_endAmount {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (i : ℕ) :
    (run.keyEndRise i : ℤ) =
      run.endAmount fun z w => ((effectiveAt w i - effectiveAt z i : ℕ) : ℤ) := by
  induction run with
  | nil => simp only [Run.keyEndRise, Run.endAmount, Nat.cast_zero]
  | snoc pre step ih =>
    simp only [Run.keyEndRise, Run.endAmount, Nat.cast_add, ih]
    congr 1
    cases step with
    | block => simp [Step.keyEndRise, Step.endAmount]
    | slot => simp only [Step.keyEndRise, Step.endAmount]; split <;> simp

/-- A key's end falls are the end amounts of its effective balance's fall. -/
theorem _root_.EthLib.Consensus.Run.keyEndFall_eq_endAmount {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (i : ℕ) :
    (run.keyEndFall i : ℤ) =
      run.endAmount fun z w => ((effectiveAt z i - effectiveAt w i : ℕ) : ℤ) := by
  induction run with
  | nil => simp only [Run.keyEndFall, Run.endAmount, Nat.cast_zero]
  | snoc pre step ih =>
    simp only [Run.keyEndFall, Run.endAmount, Nat.cast_add, ih]
    congr 1
    cases step with
    | block => simp [Step.keyEndFall, Step.endAmount]
    | slot => simp only [Step.keyEndFall, Step.endAmount]; split <;> simp

/-- A key's move at one end: its rise less its fall there. -/
def keyEndMove (i : ℕ) (z w : ForkedBeaconState preset) : ℤ :=
  ((effectiveAt w i - effectiveAt z i : ℕ) : ℤ) - ((effectiveAt z i - effectiveAt w i : ℕ) : ℤ)

/-- **From PQ, a key's net move along a run is the sum of its moves at the run's ends.** -/
theorem _root_.EthLib.Consensus.Run.effectiveAt_sub_eq_endAmount {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) (i : ℕ) :
    (effectiveAt y i : ℤ) - effectiveAt x i = run.endAmount (fun z w => keyEndMove i z w) := by
  have path := run.effectiveAt_sub_eq_keyEnd pq i
  have split := run.endAmount_add (fun z w => ((effectiveAt w i - effectiveAt z i : ℕ) : ℤ))
    (fun z w => -((effectiveAt z i - effectiveAt w i : ℕ) : ℤ))
  have neg := run.endAmount_neg fun z w => ((effectiveAt z i - effectiveAt w i : ℕ) : ℤ)
  simp only [keyEndMove, sub_eq_add_neg]
  rw [split, neg, ← run.keyEndRise_eq_endAmount, ← run.keyEndFall_eq_endAmount]
  omega

/-- The end amounts of a run whose last epoch is at most `T`, at ends whose input is before `T`.

They are all of the run's end amounts: each end's input is before its output. -/
theorem _root_.EthLib.Consensus.Run.endAmount_ite_lt_of_le
    (g : ForkedBeaconState preset → ForkedBeaconState preset → ℤ) (T : ℕ)
    {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (late : (getCurrentEpoch y.state).toNat ≤ T) :
    run.endAmount (fun z w => if (getCurrentEpoch z.state).toNat < T then g z w else 0) =
      run.endAmount g := by
  induction run with
  | nil => simp only [Run.endAmount]
  | @snoc middle last pre step ih =>
    have stepLe := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (.single step.chainStep))
    simp only [Run.endAmount, ih (by omega)]
    congr 1
    cases step with
    | block => rfl
    | slot =>
      simp only [Step.endAmount]
      split
      · rename_i crossing
        have := UInt64.lt_iff_toNat_lt.mp crossing
        simp only [show (getCurrentEpoch middle.state).toNat < T by omega, ↓reduceIte]
      · rfl

/-- The end amounts of a run whose first epoch is at least `T`, at ends whose input is before `T`.

There are none. -/
theorem _root_.EthLib.Consensus.Run.endAmount_ite_lt_of_ge
    (g : ForkedBeaconState preset → ForkedBeaconState preset → ℤ) (T : ℕ)
    {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (early : T ≤ (getCurrentEpoch x.state).toNat) :
    run.endAmount (fun z w => if (getCurrentEpoch z.state).toNat < T then g z w else 0) = 0 := by
  induction run with
  | nil => simp only [Run.endAmount]
  | @snoc middle last pre step ih =>
    have fromStart := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    simp only [Run.endAmount, ih, zero_add]
    cases step with
    | block => rfl
    | slot =>
      simp only [Step.endAmount]
      split
      · simp only [show ¬ (getCurrentEpoch middle.state).toNat < T by omega, ↓reduceIte]
      · rfl

/-- A prefix's end amounts are the whole run's, at the ends before the prefix's last epoch. -/
theorem _root_.EthLib.Consensus.Run.endAmount_prefix
    (g : ForkedBeaconState preset → ForkedBeaconState preset → ℤ)
    {x m y : ForkedBeaconState preset} (pre : Run config checks x m)
    (post : Run config checks m y) :
    pre.endAmount g =
      (pre.append post).endAmount fun z w =>
        if (getCurrentEpoch z.state).toNat < (getCurrentEpoch m.state).toNat then g z w else 0 := by
  rw [Run.endAmount_append, pre.endAmount_ite_lt_of_le g _ le_rfl,
    post.endAmount_ite_lt_of_ge g _ le_rfl, add_zero]

/-- **From PQ, an update's price of a key is the split's, moved by the run's ends up to its own.**

The update reads the effective balances after its slot step, in the epoch `after` starts.

So its price less the split's is the sum of the key's moves at the run's ends before that epoch.

The update's own end, the slot step from `mid` to `after`, is the last of them. -/
theorem Run.UpdateAt.balanceAt_sub_eq_endAmount (pq : .pq ≤ fork)
    {split : BeaconState preset fork} {last : ForkedBeaconState preset}
    {run : Run config checks ⟨fork, split⟩ last} {mid update : BeaconState preset fork}
    (input : Run.UpdateAt run mid update) :
    ∃ after : BeaconState preset fork,
      advanceSlotAcross config checks ⟨fork, mid⟩ = .ok ⟨fork, after⟩ ∧ ∀ i,
      (balanceAt update i : ℤ) - balanceAt split i =
        run.endAmount fun z w =>
          if (getCurrentEpoch z.state).toNat < (getCurrentEpoch after).toNat then
            keyEndMove i z w
          else 0 := by
  obtain ⟨after, toAfter, post, joined, ⟨computed, -, -⟩, moved⟩ := input.balanceAt_sub_eq pq
  refine ⟨after, computed, fun i => ?_⟩
  have path := toAfter.effectiveAt_sub_eq_endAmount pq i
  have whole := toAfter.endAmount_prefix (fun z w => keyEndMove i z w) post
  rw [← joined] at whole
  have same : (effectiveAt ⟨fork, after⟩ i : ℤ) - effectiveAt ⟨fork, split⟩ i =
      (toAfter.keyEndRise i : ℤ) - toAfter.keyEndFall i := toAfter.effectiveAt_sub_eq_keyEnd pq i
  rw [moved i, ← same, path, whole]

/-- From PQ, the split's price is at most an update's plus the key's falls up to its own end.

Those are the ends before the epoch that its slot step starts.

It supplies the fall inequality for the deep bridge's sets (`PinDeepGeneric.keyBridge_le`). -/
theorem Run.UpdateAt.balanceAt_le_add_falls (pq : .pq ≤ fork)
    {split : BeaconState preset fork} {last : ForkedBeaconState preset}
    {run : Run config checks ⟨fork, split⟩ last} {mid update : BeaconState preset fork}
    (input : Run.UpdateAt run mid update) :
    ∃ after : BeaconState preset fork,
      advanceSlotAcross config checks ⟨fork, mid⟩ = .ok ⟨fork, after⟩ ∧ ∀ i,
      (balanceAt split i : ℤ) ≤ balanceAt update i +
        run.endAmount fun z w =>
          if (getCurrentEpoch z.state).toNat < (getCurrentEpoch after).toNat then
            ((effectiveAt z i - effectiveAt w i : ℕ) : ℤ)
          else 0 := by
  obtain ⟨after, computed, moved⟩ := input.balanceAt_sub_eq_endAmount pq
  refine ⟨after, computed, fun i => ?_⟩
  have eq := moved i
  have le := run.endAmount_mono_of_le
    (fun z w => -(if (getCurrentEpoch z.state).toNat < (getCurrentEpoch after).toNat then
      keyEndMove i z w else 0))
    (fun z w => if (getCurrentEpoch z.state).toNat < (getCurrentEpoch after).toNat then
      ((effectiveAt z i - effectiveAt w i : ℕ) : ℤ) else 0)
    (fun z w => by split <;> (try simp only [keyEndMove]) <;> omega)
  have neg := run.endAmount_neg fun z w =>
    if (getCurrentEpoch z.state).toNat < (getCurrentEpoch after).toNat then keyEndMove i z w else 0
  omega

/-- From PQ, an update's price is at most the split's plus the key's rises up to its own end.

Those are the ends before the epoch that its slot step starts.

It supplies the rise inequality for the deep bridge's credits (`PinDeepGeneric.keyBridge_le`).
-/
theorem Run.UpdateAt.balanceAt_le_add_rises (pq : .pq ≤ fork)
    {split : BeaconState preset fork} {last : ForkedBeaconState preset}
    {run : Run config checks ⟨fork, split⟩ last} {mid update : BeaconState preset fork}
    (input : Run.UpdateAt run mid update) :
    ∃ after : BeaconState preset fork,
      advanceSlotAcross config checks ⟨fork, mid⟩ = .ok ⟨fork, after⟩ ∧ ∀ i,
      (balanceAt update i : ℤ) ≤ balanceAt split i +
        run.endAmount fun z w =>
          if (getCurrentEpoch z.state).toNat < (getCurrentEpoch after).toNat then
            ((effectiveAt w i - effectiveAt z i : ℕ) : ℤ)
          else 0 := by
  obtain ⟨after, computed, moved⟩ := input.balanceAt_sub_eq_endAmount pq
  refine ⟨after, computed, fun i => ?_⟩
  have eq := moved i
  have le := run.endAmount_mono_of_le
    (fun z w => if (getCurrentEpoch z.state).toNat < (getCurrentEpoch after).toNat then
      keyEndMove i z w else 0)
    (fun z w => if (getCurrentEpoch z.state).toNat < (getCurrentEpoch after).toNat then
      ((effectiveAt w i - effectiveAt z i : ℕ) : ℤ) else 0)
    (fun z w => by split <;> (try simp only [keyEndMove]) <;> omega)
  omega

/-! ## End parts weighed by their offset from the run's start -/

namespace PinBranchDrift

/-- One part of the pin-only end reserve at a slot step that ends an epoch, weighed by its offset.

The offset is the step's input epoch less `start`; other steps add `0`. -/
def stepEndPartWeighted (config : Config) (anc : BeaconState preset fork) (windowEnd : Epoch)
    (part : ReserveParts → ℕ) (w : ℕ → ℕ) (start : ℕ) :
    {x y : ForkedBeaconState preset} → Step config checks x y → ℕ
  | before, after, .slot _ =>
    if same : before.fork = fork then
      if getCurrentEpoch before.state < getCurrentEpoch after.state then
        w ((getCurrentEpoch before.state).toNat - start) *
          part (pinEndGainLoss config (cast (congrArg (BeaconState preset) same) before.state) anc
            windowEnd)
      else 0
    else 0
  | _, _, .block (fork := _fork) .. => 0

/-- One part of the pin-only end reserve at each epoch end of a run, weighed by its offset.

The offset is the end's input epoch less the run's first epoch. -/
def runEndPartWeighted (config : Config) (anc : BeaconState preset fork) (windowEnd : Epoch)
    (part : ReserveParts → ℕ) (w : ℕ → ℕ) {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → ℕ
  | _, .nil => 0
  | _, .snoc pre step => runEndPartWeighted config anc windowEnd part w pre +
      stepEndPartWeighted config anc windowEnd part w (getCurrentEpoch x.state).toNat step

/-- With weight `1` at every offset, the weighted end parts are `runEndPart`. -/
theorem runEndPartWeighted_one (anc : BeaconState preset fork) (windowEnd : Epoch)
    (part : ReserveParts → ℕ) {x y : ForkedBeaconState preset} (run : Run config checks x y) :
    runEndPartWeighted config anc windowEnd part (fun _ => 1) run =
      runEndPart config anc windowEnd part run := by
  induction run with
  | nil => simp only [runEndPartWeighted, runEndPart]
  | snoc pre step ih =>
    simp only [runEndPartWeighted, runEndPart, ih]
    congr 1
    cases step with
    | block => rfl
    | slot => simp only [stepEndPartWeighted, stepEndPart, Nat.one_mul]

/-- The weighted end parts as end amounts: each end reads its weight times its part.

So `Run.endAmount_keys_le` can take them as its weighted bounds. -/
theorem runEndPartWeighted_eq_endAmount (anc : BeaconState preset fork) (windowEnd : Epoch)
    (part : ReserveParts → ℕ) (w : ℕ → ℕ) {x y : ForkedBeaconState preset}
    (run : Run config checks x y) :
    (runEndPartWeighted config anc windowEnd part w run : ℤ) =
      run.endAmount fun z _ =>
        if same : z.fork = fork then
          ((w ((getCurrentEpoch z.state).toNat - (getCurrentEpoch x.state).toNat) *
            part (pinEndGainLoss config (cast (congrArg (BeaconState preset) same) z.state) anc
              windowEnd) : ℕ) : ℤ)
        else 0 := by
  induction run with
  | nil => simp only [runEndPartWeighted, Run.endAmount, Nat.cast_zero]
  | snoc pre step ih =>
    simp only [runEndPartWeighted, Run.endAmount, Nat.cast_add, ih]
    congr 1
    cases step with
    | block => rfl
    | slot =>
      simp only [stepEndPartWeighted, Step.endAmount]
      split <;> split <;> simp_all

/-- **The weighted end parts are at most the weights over the run's offsets times a bound.**

Each slot step of the run that ends an epoch reads a part of at most `c`.

Each such end has its own offset below the run's epoch count, so the weights add at most once. -/
theorem runEndPartWeighted_le_sum_mul (anc : BeaconState preset fork) (windowEnd : Epoch)
    (part : ReserveParts → ℕ) (w : ℕ → ℕ) (c : ℕ) {x y : ForkedBeaconState preset}
    (run : Run config checks x y)
    (bound : ∀ (z : BeaconState preset fork) (u : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨fork, z⟩ = .ok u),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch u.state →
        part (pinEndGainLoss config z anc windowEnd) ≤ c) :
    runEndPartWeighted config anc windowEnd part w run ≤
      (∑ k ∈ Finset.range ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat),
        w k) * c := by
  induction run with
  | nil => simp [runEndPartWeighted]
  | @snoc middle last pre step ih =>
    have before := ih fun z u computed member crossing =>
      bound z u computed (.earlier member step) crossing
    have fromStart := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have toLast := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (.single step.chainStep))
    have one :
        stepEndPartWeighted config anc windowEnd part w (getCurrentEpoch x.state).toNat step ≤
        if getCurrentEpoch middle.state < getCurrentEpoch last.state then
          w ((getCurrentEpoch middle.state).toNat - (getCurrentEpoch x.state).toNat) * c
        else 0 := by
      cases step with
      | block => simp [stepEndPartWeighted]
      | slot ok =>
        simp only [stepEndPartWeighted]
        split
        · rename_i same
          obtain ⟨f, st⟩ := middle
          dsimp only at same
          subst same
          split
          · rename_i crossing
            exact Nat.mul_le_mul_left _ (bound st last ok (.last pre (Step.slot ok)) crossing)
          · exact Nat.zero_le _
        · exact Nat.zero_le _
    simp only [runEndPartWeighted]
    generalize hs : (getCurrentEpoch x.state).toNat = s at before one fromStart ⊢
    generalize hm : (getCurrentEpoch middle.state).toNat = m at before one fromStart toLast
    generalize hl : (getCurrentEpoch last.state).toNat = l at toLast ⊢
    split at one
    · rename_i crossing
      have more := UInt64.lt_iff_toNat_lt.mp crossing
      rw [hm, hl] at more
      have grow : (∑ k ∈ Finset.range (m - s), w k) * c + w (m - s) * c ≤
          (∑ k ∈ Finset.range (l - s), w k) * c := by
        rw [← Nat.add_mul, ← Finset.sum_range_succ]
        exact Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset
          (Finset.range_subset_range.mpr (Nat.succ_le_of_lt (Nat.sub_lt_sub_right fromStart more))))
      omega
    · have stay : (∑ k ∈ Finset.range (m - s), w k) * c ≤ (∑ k ∈ Finset.range (l - s), w k) * c :=
        Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset
          (Finset.range_subset_range.mpr (Nat.sub_le_sub_right toLast _)))
      omega

end PinBranchDrift

end EthLib.Consensus.Models.Network
