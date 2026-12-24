module

public import EthLib.Consensus.AttestingSets
public import EthLib.Consensus.Proofs.Churn
import Batteries.Data.UInt

/-!
# Proofs: the churn limits of Izar read the total of the state

From Gloas the exit, consolidation and activation churns are shares of `get_total_active_balance`.

The core entry churn is the exit churn.

Each limit is a function of that total alone, so a bound on the total bounds the limit.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-! ## The limits as functions of the total -/

/-- The exit churn of one epoch at a total: its share, at least the least churn, in increments.

It is also the core entry churn. -/
def exitChurnAt (config : Config) (preset : Preset) (total : Gwei) : Nat :=
  (roundToIncrement preset (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA
    (total / config.CHURN_LIMIT_QUOTIENT_GLOAS))).toNat

/-- The consolidation churn of one epoch at a total, from Gloas. -/
def consolidationChurnAt (config : Config) (preset : Preset) (total : Gwei) : Nat :=
  (roundToIncrement preset (total / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT)).toNat

/-- The activation churn of one epoch at a total, from Gloas: the exit churn up to a maximum.

The pending deposits take it. -/
def activationChurnAt (config : Config) (preset : Preset) (total : Gwei) : Nat :=
  min config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat (exitChurnAt config preset total)

/-- Rounding down to an increment keeps the order of two amounts. -/
theorem roundToIncrement_toNat_mono {a b : Gwei} (le : a.toNat ≤ b.toNat) :
    (roundToIncrement preset a).toNat ≤ (roundToIncrement preset b).toNat := by
  rw [toNat_roundToIncrement, toNat_roundToIncrement]
  -- Each side is its quotient by the increment times the increment.
  generalize preset.EFFECTIVE_BALANCE_INCREMENT.toNat = n
  have left := Nat.div_add_mod a.toNat n
  have right := Nat.div_add_mod b.toNat n
  have quotient := Nat.mul_le_mul_left n (Nat.div_le_div_right (c := n) le)
  omega

/-! ## The limit read in a state -/

/-- The exit churn of a state is its function at the total that the state reads. -/
theorem getExitChurnLimit_eq_exitChurnAt {config : Config} {state : BeaconState preset fork}
    {total churn : Gwei} (totalOk : getTotalActiveBalance state = .ok total)
    (computed : getExitChurnLimit config state = .ok churn) :
    churn.toNat = exitChurnAt config preset total := by
  obtain ⟨read, readOk, -, rfl⟩ := getExitChurnLimit_ok_iff.mp computed
  rw [totalOk] at readOk
  cases readOk
  rfl

/-- The consolidation churn of a state from Gloas is its function at the total that it reads. -/
theorem getConsolidationChurnLimit_eq_consolidationChurnAt {config : Config}
    {state : BeaconState preset fork} {total churn : Gwei} (gloas : .glamsterdam ≤ fork)
    (totalOk : getTotalActiveBalance state = .ok total)
    (computed : getConsolidationChurnLimit config state = .ok churn) :
    churn.toNat = consolidationChurnAt config preset total := by
  simp only [getConsolidationChurnLimit, gloas, ↓reduceIte, liftArith, bind_ok_iff,
    mapError_ok_iff, divChecked_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨read, readOk, share, ⟨-, value⟩, rfl⟩ := computed
  rw [totalOk] at readOk
  cases readOk
  unfold consolidationChurnAt
  rw [UInt64.toNat_inj.mp (value.trans (UInt64.toNat_div _ _).symm)]

/-- The activation churn of a state from Gloas is its function at the total that it reads. -/
theorem getActivationChurnLimit_eq_activationChurnAt {config : Config}
    {state : BeaconState preset fork} {total churn : Gwei}
    (totalOk : getTotalActiveBalance state = .ok total)
    (computed : getActivationChurnLimit config state = .ok churn) :
    churn.toNat = activationChurnAt config preset total := by
  simp only [getActivationChurnLimit, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨exit, exitOk, rfl⟩ := computed
  rw [UInt64.toNat_min, getExitChurnLimit_eq_exitChurnAt totalOk exitOk]
  rfl

/-- The churn that the pending deposits take from Gloas is the activation churn at the total. -/
theorem depositChurnLimit_eq_activationChurnAt {config : Config}
    {state : BeaconState preset fork} {total churn : Gwei} (gloas : .glamsterdam ≤ fork)
    (totalOk : getTotalActiveBalance state = .ok total)
    (computed : depositChurnLimitAtFork config state = .ok churn) :
    churn.toNat = activationChurnAt config preset total := by
  rw [depositChurnLimitAtFork_of_gloas gloas] at computed
  exact getActivationChurnLimit_eq_activationChurnAt totalOk computed

/-- The core entry churn of a state is its function at the total that it reads. -/
theorem getCoreEntryChurnLimit_eq_exitChurnAt {config : Config}
    {state : BeaconState preset fork} {total churn : Gwei}
    (totalOk : getTotalActiveBalance state = .ok total)
    (computed : getCoreEntryChurnLimit config state = .ok churn) :
    churn.toNat = exitChurnAt config preset total :=
  getExitChurnLimit_eq_exitChurnAt totalOk computed

/-! ## Monotone in the total -/

/-- The exit churn grows with the total. -/
theorem exitChurnAt_mono (config : Config) {total total' : Gwei}
    (le : total.toNat ≤ total'.toNat) :
    exitChurnAt config preset total ≤ exitChurnAt config preset total' := by
  apply roundToIncrement_toNat_mono
  rw [UInt64.toNat_max, UInt64.toNat_max, UInt64.toNat_div, UInt64.toNat_div]
  have := Nat.div_le_div_right (c := config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat) le
  omega

/-- The consolidation churn grows with the total. -/
theorem consolidationChurnAt_mono (config : Config) {total total' : Gwei}
    (le : total.toNat ≤ total'.toNat) :
    consolidationChurnAt config preset total ≤ consolidationChurnAt config preset total' := by
  apply roundToIncrement_toNat_mono
  rw [UInt64.toNat_div, UInt64.toNat_div]
  exact Nat.div_le_div_right le

/-- The activation churn grows with the total. -/
theorem activationChurnAt_mono (config : Config) {total total' : Gwei}
    (le : total.toNat ≤ total'.toNat) :
    activationChurnAt config preset total ≤ activationChurnAt config preset total' := by
  have := exitChurnAt_mono (preset := preset) config le
  unfold activationChurnAt
  omega

/-- A total at most `T` gives an exit churn at most that of `T`. -/
theorem getExitChurnLimit_le_exitChurnAt {config : Config} {state : BeaconState preset fork}
    {T churn : Gwei}
    (totals : ∀ total, getTotalActiveBalance state = .ok total → total.toNat ≤ T.toNat)
    (computed : getExitChurnLimit config state = .ok churn) :
    churn.toNat ≤ exitChurnAt config preset T := by
  obtain ⟨total, totalOk, -, -⟩ := getExitChurnLimit_ok_iff.mp computed
  rw [getExitChurnLimit_eq_exitChurnAt totalOk computed]
  exact exitChurnAt_mono config (totals total totalOk)

/-- A total at most `T` gives a core entry churn at most the exit churn of `T`. -/
theorem getCoreEntryChurnLimit_le_exitChurnAt {config : Config}
    {state : BeaconState preset fork} {T churn : Gwei}
    (totals : ∀ total, getTotalActiveBalance state = .ok total → total.toNat ≤ T.toNat)
    (computed : getCoreEntryChurnLimit config state = .ok churn) :
    churn.toNat ≤ exitChurnAt config preset T :=
  getExitChurnLimit_le_exitChurnAt totals computed

/-- A total at most `T` gives a consolidation churn at most that of `T`, from Gloas. -/
theorem getConsolidationChurnLimit_le_consolidationChurnAt {config : Config}
    {state : BeaconState preset fork} {T churn : Gwei} (gloas : .glamsterdam ≤ fork)
    (totals : ∀ total, getTotalActiveBalance state = .ok total → total.toNat ≤ T.toNat)
    (computed : getConsolidationChurnLimit config state = .ok churn) :
    churn.toNat ≤ consolidationChurnAt config preset T := by
  have totalOk : ∃ total, getTotalActiveBalance state = .ok total := by
    simp only [getConsolidationChurnLimit, gloas, ↓reduceIte, bind_ok_iff] at computed
    obtain ⟨total, totalOk, -⟩ := computed
    exact ⟨total, totalOk⟩
  obtain ⟨total, totalOk⟩ := totalOk
  rw [getConsolidationChurnLimit_eq_consolidationChurnAt gloas totalOk computed]
  exact consolidationChurnAt_mono config (totals total totalOk)

/-- A total at most `T` gives a pending deposit churn at most the activation churn of `T`. -/
theorem depositChurnLimit_le_activationChurnAt {config : Config}
    {state : BeaconState preset fork} {T churn : Gwei} (gloas : .glamsterdam ≤ fork)
    (totals : ∀ total, getTotalActiveBalance state = .ok total → total.toNat ≤ T.toNat)
    (computed : depositChurnLimitAtFork config state = .ok churn) :
    churn.toNat ≤ activationChurnAt config preset T := by
  rw [depositChurnLimitAtFork_of_gloas gloas] at computed
  have totalOk : ∃ total, getTotalActiveBalance state = .ok total := by
    simp only [getActivationChurnLimit, bind_ok_iff] at computed
    obtain ⟨exit, exitOk, -⟩ := computed
    obtain ⟨total, totalOk, -, -⟩ := getExitChurnLimit_ok_iff.mp exitOk
    exact ⟨total, totalOk⟩
  obtain ⟨total, totalOk⟩ := totalOk
  rw [getActivationChurnLimit_eq_activationChurnAt totalOk computed]
  exact activationChurnAt_mono config (totals total totalOk)

/-! ## The growth of the limits with the total -/

/-- A sum of two amounts divided by a quotient is at most the two quotients and one. -/
private theorem add_div_le_add_div_add_one (b d q : Nat) :
    (b + d) / q ≤ b / q + d / q + 1 := by
  rcases Nat.eq_zero_or_pos q with zero | positive
  · subst zero
    simp
  · have left : b < q * (b / q) + q := by
      have := Nat.lt_mul_div_succ b positive
      rwa [Nat.mul_add, Nat.mul_one] at this
    have right : d < q * (d / q) + q := by
      have := Nat.lt_mul_div_succ d positive
      rwa [Nat.mul_add, Nat.mul_one] at this
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul positive, Nat.succ_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul,
      Nat.mul_comm (b / q) q, Nat.mul_comm (d / q) q]
    omega

/-- An amount rounded down to an increment is at most a smaller one rounded, plus the difference.

The difference may be one more than `k`, and one increment is added for the rounding. -/
private theorem round_le_add {i x y k : Nat} (le : y ≤ x + k + 1) :
    y - y % i ≤ (x - x % i) + k + i := by
  rcases Nat.eq_zero_or_pos i with zero | positive
  · subst zero
    simp
  · have := Nat.mod_lt x positive
    have := Nat.mod_le y i
    omega

/-- The shares of a total and of a larger one, floored at `m`, differ by at most the difference's.

Each is rounded down to the increment `i`, and one increment is added. -/
private theorem rounded_share_le_add (m i q a a' : Nat) (le : a ≤ a') :
    max m (a' / q) - max m (a' / q) % i ≤
      (max m (a / q) - max m (a / q) % i) + (a' - a) / q + i := by
  have share := add_div_le_add_div_add_one a (a' - a) q
  rw [Nat.add_sub_cancel' le] at share
  apply round_le_add (i := i) (x := max m (a / q)) (y := max m (a' / q)) (k := (a' - a) / q)
  generalize a / q = α at share ⊢
  generalize a' / q = β at share ⊢
  generalize (a' - a) / q = γ at share ⊢
  omega

/-- The exit churn at a larger total is at most that at a smaller one, plus the difference's share.

The share of the difference is the one of the quotient, and one increment is added. -/
theorem exitChurnAt_le_add (config : Config) {total total' : Gwei}
    (le : total.toNat ≤ total'.toNat) :
    exitChurnAt config preset total' ≤ exitChurnAt config preset total +
      (total'.toNat - total.toNat) / config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat +
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  unfold exitChurnAt
  rw [toNat_roundToIncrement, toNat_roundToIncrement, UInt64.toNat_max, UInt64.toNat_max,
    UInt64.toNat_div, UInt64.toNat_div]
  exact rounded_share_le_add _ _ _ _ _ le

/-- The consolidation churn at a larger total is at most that at a smaller one, plus the share. -/
theorem consolidationChurnAt_le_add (config : Config) {total total' : Gwei}
    (le : total.toNat ≤ total'.toNat) :
    consolidationChurnAt config preset total' ≤ consolidationChurnAt config preset total +
      (total'.toNat - total.toNat) / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat +
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  unfold consolidationChurnAt
  rw [toNat_roundToIncrement, toNat_roundToIncrement, UInt64.toNat_div, UInt64.toNat_div]
  have := rounded_share_le_add 0 preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat total.toNat total'.toNat le
  simpa only [Nat.zero_max] using this

end EthLib.Consensus
