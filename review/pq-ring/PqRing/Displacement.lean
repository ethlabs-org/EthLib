import PqRing.Model

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset} {config : Config} {rc : RingConfig} {s : RingState preset}

/-- Gross effective balance admitted by full-core swaps in the loop. Free admissions add zero;
the observable is used only for a successful loop. -/
def displacement (rc : RingConfig) (s : RingState preset) :
    List ValidatorIndex → List ValidatorIndex → Gwei → Nat
  | _, [], _ => 0
  | core, i :: tail, budget =>
    if core.length < rc.CORE_SIZE.toNat then displacement rc s (core.insert i) tail budget
    else if (canEnterCore s core i).toOption = some true ∧ effectiveBalanceOf s i ≤ budget then
      match enterCore s core i with
      | .ok next => (effectiveBalanceOf s i).toNat + displacement rc s next tail (budget - effectiveBalanceOf s i)
      | .error _ => 0
    else 0

/-- A successful loop pays for every swap and keeps at most the unspent balance. -/
theorem displacement_and_carry_le {core entrants final : List ValidatorIndex} {budget : Gwei}
    {saved : Option Gwei} (ok : admitEntrants rc s core entrants budget = .ok (final, saved)) :
    displacement rc s core entrants budget + (saved.getD 0).toNat ≤ budget.toNat := by
  induction entrants generalizing core budget with
  | nil => cases ok; simp [displacement]
  | cons i tail ih =>
    by_cases free : core.length < rc.CORE_SIZE.toNat
    · simp [admitEntrants, free] at ok
      simpa [displacement, free] using ih ok
    cases can : canEnterCore s core i with
    | error err => simp [admitEntrants, free, can, bind, Except.bind] at ok
    | ok allowed =>
      cases allowed with
      | false =>
        simp [admitEntrants, free, can, bind, Except.bind, pure, Except.pure] at ok
        simp [displacement, free, can, Except.toOption, ← ok.2]
      | true =>
        by_cases short : budget < effectiveBalanceOf s i
        · simp [admitEntrants, free, can, short, bind, Except.bind, pure, Except.pure] at ok
          have no : ¬ effectiveBalanceOf s i ≤ budget := fun h =>
            Nat.not_le_of_lt (UInt64.lt_iff_toNat_lt.mp short) (UInt64.le_iff_toNat_le.mp h)
          simp [displacement, free, no, ← ok.2]
        · have fits := UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_gt fun h => short (UInt64.lt_iff_toNat_lt.mpr h))
          cases entered : enterCore s core i with
          | error => simp [admitEntrants, free, can, short, entered, bind, Except.bind] at ok
          | ok next =>
            simp [admitEntrants, free, can, short, entered, bind, Except.bind] at ok
            have bound := ih ok
            rw [UInt64.toNat_sub_of_le _ _ fits] at bound
            simp [displacement, free, can, Except.toOption, fits, entered]
            have := UInt64.le_iff_toNat_le.mp fits
            omega

/-- The successful `updateCore` loop uses opening credit plus half the consolidation churn.
A leak bypasses the loop and resets credit, so no churn read is needed on that branch. -/
theorem update_displacement {epoch prev : Epoch} {set : AttestingSet} {c final : List ValidatorIndex}
    {out : RingState preset} {leak : Bool} (pred : arith (subChecked epoch 1) = .ok prev)
    (read : getAttestingSet s prev = .ok set) (mode : isInInactivityLeak s.beacon = .ok leak)
    (ok : updateCore config rc s epoch c = .ok (out, final)) :
    if leak then out.coreEntryBalance = 0 else
      ∃ rate budget, getConsolidationChurnLimit config s = .ok rate ∧
        budget.toNat = s.coreEntryBalance.toNat + rate.toNat / 2 ∧
        let kept := (set.core.filter (c.contains ·)).dedup
        displacement rc s kept (getCoreEntrants s kept c) budget + out.coreEntryBalance.toNat ≤ budget.toNat := by
  cases leak
  · simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [updateCore, pred, read, transition, mode, Except.mapError, bind, Except.bind,
      Bool.false_eq_true, ↓reduceIte] at ok
    cases churn : getConsolidationChurnLimit config s with
    | error => simp [getCoreEntryChurnLimit, churn, bind, Except.bind] at ok
    | ok rate =>
      simp only [getCoreEntryChurnLimit, churn, bind, Except.bind, pure, Except.pure] at ok
      by_cases fits : s.coreEntryBalance.toNat + (rate / 2).toNat < 2 ^ 64
      · simp only [arith, addChecked, fits, ↓reduceIte, Except.mapError] at ok
        split at ok <;> try contradiction
        rename_i pair admitted
        obtain ⟨last, saved⟩ := pair
        have carry := congrArg (fun p => p.1.coreEntryBalance) (Except.ok.inj ok)
        refine ⟨rate, s.coreEntryBalance + rate / 2, rfl, ?_, ?_⟩
        · rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits, UInt64.toNat_div]; rfl
        · rw [← carry]; exact displacement_and_carry_le admitted
      · simp only [arith, addChecked, fits, ↓reduceIte, Except.mapError] at ok
        contradiction
  · obtain ⟨_, eq⟩ := updateCore_of_leak mode ok
    exact congrArg (fun p => p.1.coreEntryBalance) eq

/-- Summing the per-update charge and carrying the remainder gives the window bound, including
leak steps that reset credit and do not displace anyone. -/
theorem displacement_window {k : Nat} {swaps credit fresh : Nat → Nat}
    (step : ∀ t < k, swaps t + credit (t+1) ≤ credit t + fresh t) :
    ((List.range k).map swaps).sum + credit k ≤ credit 0 + ((List.range k).map fresh).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := ih (fun t h => step t (by omega))
    have b := step k (by omega)
    simp [List.range_succ]
    omega

/-- At 33.7M ETH of core-plus-orbit stake, the full exit weight gives 1,150 epochs. The
previous two-thirds exit weight on the same inputs gave 1,348 epochs. -/
theorem mainnet_period_full_exit {state : RingState Preset.mainnet}
    (total : getTotalActiveBalance state = .ok 33700000000000000) :
    computeWeakSubjectivityPeriod Config.mainnet state = .ok 1150 := by
  have ex : getExitChurnLimit Config.mainnet state = .ok 1028000000000 := by
    rw [getExitChurnLimit, total]; rfl
  have ac : getActivationChurnLimit Config.mainnet state = .ok 256000000000 := by
    rw [getActivationChurnLimit, ex]; rfl
  have co : getConsolidationChurnLimit Config.mainnet state = .ok 514000000000 := by
    rw [getConsolidationChurnLimit, total]; rfl
  have en : getCoreEntryChurnLimit Config.mainnet state = .ok 257000000000 := by
    rw [getCoreEntryChurnLimit, co]; rfl
  rw [computeWeakSubjectivityPeriod, total, ex, ac, co, en]
  rfl

end EthLib.Consensus.Ring
