module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Accounting

/-!
# The arithmetic of one consolidation transfer at the PQ fork

A transfer moves `fill` from a source to a target: the source's balance, or the target's room
below its fixed cap if smaller. The room is read from the target's live balance.

After the move, a source's effective balance can be capped at its rounded remainder
(`sourceEffective`), and a target's can be raised to its rounded balance (`targetEffective`).

The statements read natural numbers in Gwei and assume no particular fork text.
`transfer` is the balance step of `Accounting`, whose sums `transfer_sum` keeps.
The last section reads `UInt64` values as natural numbers.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.TransferArithmetic

/-- A balance in whole increments of `inc`. -/
def rounded (inc x : Nat) : Nat :=
  x - x % inc

/-- The amount moved: the source's balance `sb`, or the room below `cap` above `tb` if smaller. -/
def fill (sb tb cap : Nat) : Nat :=
  min sb (cap - tb)

/-- A source's effective balance after a move: the old one, capped at its rounded remainder. -/
def sourceEffective (inc old remainder : Nat) : Nat :=
  min old (rounded inc remainder)

/-- A target's effective balance after a move: the old one, raised to its rounded balance. -/
def targetEffective (inc old balance : Nat) : Nat :=
  max old (rounded inc balance)

variable {inc x y : Nat}

/-! ## Rounding -/

theorem rounded_le (inc x : Nat) : rounded inc x ≤ x := by
  unfold rounded
  omega

theorem rounded_dvd (inc x : Nat) : inc ∣ rounded inc x :=
  Nat.dvd_sub_mod x

/-- Rounding loses less than one increment. -/
theorem sub_rounded_lt (pos : 0 < inc) (x : Nat) : x - rounded inc x < inc := by
  have := Nat.mod_lt x pos
  have := Nat.mod_le x inc
  unfold rounded
  omega

/-- A whole number of increments rounds to itself. -/
theorem rounded_of_dvd (aligned : inc ∣ x) : rounded inc x = x := by
  unfold rounded
  rw [Nat.mod_eq_zero_of_dvd aligned, Nat.sub_zero]

/-- Rounding is monotone. -/
theorem rounded_mono (le : x ≤ y) : rounded inc x ≤ rounded inc y := by
  have hx : rounded inc x = inc * (x / inc) := by
    have := Nat.div_add_mod x inc
    unfold rounded
    omega
  have hy : rounded inc y = inc * (y / inc) := by
    have := Nat.div_add_mod y inc
    unfold rounded
    omega
  rw [hx, hy]
  exact Nat.mul_le_mul_left inc (Nat.div_le_div_right le)

/-- The rounded balance is the largest whole number of increments at most the balance. -/
theorem le_rounded (aligned : inc ∣ x) (le : x ≤ y) : x ≤ rounded inc y :=
  rounded_of_dvd aligned ▸ rounded_mono le

/-! ## The fill and the live room -/

variable {sb tb cap : Nat}

theorem fill_le_source (sb tb cap : Nat) : fill sb tb cap ≤ sb := by
  unfold fill
  omega

/-- A target below its cap ends at most at its cap. -/
theorem add_fill_le (below : tb < cap) : tb + fill sb tb cap ≤ cap := by
  unfold fill
  omega

/-- The fill drains the source or fills the target exactly to its cap. -/
theorem fill_cases (below : tb < cap) : fill sb tb cap = sb ∨ tb + fill sb tb cap = cap := by
  unfold fill
  omega

/-- A source with a balance moves something into a target below its cap. -/
theorem fill_pos (funded : 0 < sb) (below : tb < cap) : 0 < fill sb tb cap := by
  unfold fill
  omega

/-! ## One transfer on balances -/

variable {ι : Type} [DecidableEq ι]

/-- A transfer from a validator to itself keeps every balance. -/
theorem transfer_self (b : ι → Nat) (s : ι) (a : Nat) : transfer b (s, s, a) = b := by
  funext i
  unfold transfer
  by_cases hit : i = s
  · simp [hit]
  · simp [hit]

/-- A transfer raises only its target's balance. -/
theorem transfer_le_of_ne (b : ι → Nat) (e : ι × ι × Nat) {i : ι} (other : i ≠ e.2.1) :
    transfer b e i ≤ b i := by
  unfold transfer
  split <;> simp_all

/-- The source keeps its balance less the amount, unless it is also the target. -/
theorem transfer_source (b : ι → Nat) {s t : ι} (ne : s ≠ t) (a : Nat) :
    transfer b (s, t, a) s = b s - a := by
  simp [transfer, ne]

/-- The target gains the amount, unless it is also the source. -/
theorem transfer_target (b : ι → Nat) {s t : ι} (ne : s ≠ t) (a : Nat) :
    transfer b (s, t, a) t = b t + a := by
  simp [transfer, Ne.symm ne]

/-- A transfer of the fill leaves a target below its cap at most at its cap.

This holds for a self-transfer too, which keeps the balance. -/
theorem transfer_fill_target_le (b : ι → Nat) (s t : ι) (below : b t < cap) :
    transfer b (s, t, fill (b s) (b t) cap) t ≤ cap := by
  by_cases same : s = t
  · subst same
    rw [transfer_self]
    omega
  · rw [transfer_target b same]
    exact add_fill_le below

/-- Indices at most their caps stay so under a transfer of the fill into a target below its cap.

So the caps hold along any run of fills, with repeated or self endpoints. -/
theorem transfer_fill_within (b : ι → Nat) (caps : ι → Nat) (s t : ι) (below : b t < caps t)
    {i : ι} (within : i = t ∨ b i ≤ caps i) :
    transfer b (s, t, fill (b s) (b t) (caps t)) i ≤ caps i := by
  by_cases hit : i = t
  · subst hit
    exact transfer_fill_target_le b s i below
  · rcases within with same | le
    · exact absurd same hit
    · exact Nat.le_trans (transfer_le_of_ne b _ hit) le

/-! ## The effective balances after a transfer -/

variable {old remainder balance : Nat}

theorem sourceEffective_le_old : sourceEffective inc old remainder ≤ old := by
  unfold sourceEffective
  omega

theorem sourceEffective_le_remainder : sourceEffective inc old remainder ≤ remainder := by
  have := rounded_le inc remainder
  unfold sourceEffective
  omega

/-- A source keeps its old effective balance, at most its rounded remainder.

Otherwise it takes its rounded remainder, less than one increment below the remainder.
The first arm does not bound the remainder above the effective balance. -/
theorem sourceEffective_cases (pos : 0 < inc) :
    (sourceEffective inc old remainder = old ∧ old ≤ rounded inc remainder) ∨
      (sourceEffective inc old remainder = rounded inc remainder ∧
        remainder - sourceEffective inc old remainder < inc) := by
  have := sub_rounded_lt pos remainder
  unfold sourceEffective
  omega

theorem le_targetEffective_old : old ≤ targetEffective inc old balance := by
  unfold targetEffective
  omega

theorem rounded_le_targetEffective : rounded inc balance ≤ targetEffective inc old balance := by
  unfold targetEffective
  omega

/-- A target keeps an old effective balance above its rounded balance.

Otherwise it takes its rounded balance, less than one increment below the balance. -/
theorem targetEffective_cases (pos : 0 < inc) :
    (targetEffective inc old balance = old ∧ rounded inc balance ≤ old) ∨
      (targetEffective inc old balance = rounded inc balance ∧
        balance - targetEffective inc old balance < inc) := by
  have := sub_rounded_lt pos balance
  unfold targetEffective
  omega

/-- A target whose old effective balance and balance are within a cap stays within it. -/
theorem targetEffective_le (old_le : old ≤ cap) (balance_le : balance ≤ cap) :
    targetEffective inc old balance ≤ cap := by
  have := rounded_le inc balance
  unfold targetEffective
  omega

/-- A target's effective balance is at most its balance when the old one is. -/
theorem targetEffective_le_balance (old_le : old ≤ balance) :
    targetEffective inc old balance ≤ balance :=
  targetEffective_le old_le (Nat.le_refl _)

theorem sourceEffective_dvd (aligned : inc ∣ old) : inc ∣ sourceEffective inc old remainder := by
  unfold sourceEffective
  rw [Nat.min_def]
  split
  · exact aligned
  · exact rounded_dvd inc remainder

theorem targetEffective_dvd (aligned : inc ∣ old) : inc ∣ targetEffective inc old balance := by
  unfold targetEffective
  rw [Nat.max_def]
  split
  · exact rounded_dvd inc balance
  · exact aligned

/-- A self-transfer writes the source, then the target over it: it ends at its rounded balance. -/
theorem targetEffective_sourceEffective (inc old balance : Nat) :
    targetEffective inc (sourceEffective inc old balance) balance = rounded inc balance := by
  unfold targetEffective sourceEffective
  omega

/-! ## Reading `UInt64` values -/

theorem toNat_rounded (x k : UInt64) : (x - x % k).toNat = rounded k.toNat x.toNat := by
  have rem : (x % k).toNat = x.toNat % k.toNat := UInt64.toNat_mod _ _
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, rem]; exact Nat.mod_le _ _), rem]
  rfl

theorem toNat_min (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  rw [UInt64.min_def]
  split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le] at h <;> omega

theorem toNat_max (a b : UInt64) : (max a b).toNat = max a.toNat b.toNat := by
  rw [UInt64.max_def]
  split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le] at h <;> omega

/-- The source write `min old (rem - rem % inc)` in Gwei is `sourceEffective`. -/
theorem toNat_sourceWrite (inc old remainder : UInt64) :
    (min old (remainder - remainder % inc)).toNat =
      sourceEffective inc.toNat old.toNat remainder.toNat := by
  rw [toNat_min, toNat_rounded]
  rfl

/-- The target write `max old (bal - bal % inc)` in Gwei is `targetEffective`. -/
theorem toNat_targetWrite (inc old balance : UInt64) :
    (max old (balance - balance % inc)).toNat =
      targetEffective inc.toNat old.toNat balance.toNat := by
  rw [toNat_max, toNat_rounded]
  rfl

/-- The fill `min sb (cap - tb)` in Gwei, for a target below its cap, is `fill`. -/
theorem toNat_fillWrite {sb tb cap : UInt64} (below : tb < cap) :
    (min sb (cap - tb)).toNat = fill sb.toNat tb.toNat cap.toNat := by
  rw [toNat_min, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt below)]
  rfl

end EthLib.Consensus.MassConsolidation.TransferArithmetic
