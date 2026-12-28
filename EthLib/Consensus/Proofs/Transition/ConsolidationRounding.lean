module

public import EthLib.Base.Proofs.Uint64

/-!
# The arithmetic of upgrade consolidations and the effective-balance pass

In `specs/izar/fork.md`, `apply_consolidation` moves

  `min(saturating_sub(max_effective_balance, target), saturating_sub(source, pending))`

from a source to a target.

Here `pending` is the source's balance committed to pending partial withdrawals.

`apply_consolidation` writes no effective balance.

After all consolidations the upgrade runs `process_effective_balance_updates`.

Outside the hysteresis band, it sets an effective balance to the balance in whole increments.

The result is capped at `max_effective_balance`.

The statements read natural numbers in Gwei, where subtraction saturates as `saturating_sub` does.

They assume no state model.

The last section reads `UInt64` values as natural numbers.
-/

@[expose] public section

namespace EthLib.Consensus.ConsolidationRounding

open EthLib.Base

/-- A balance in whole increments of `inc`. -/
def rounded (inc x : Nat) : Nat :=
  x - x % inc

/-- The amount `apply_consolidation` moves is the smaller of two quantities.

One is the target's capacity below `cap`.

The other is the source's balance above its pending withdrawals `pending`. -/
def unlocked (cap target source pending : Nat) : Nat :=
  min (cap - target) (source - pending)

/-- `decrease_balance` then `increase_balance` of `a` from `s` to `t`, on balances `b`. -/
def move {ι : Type} [DecidableEq ι] (b : ι → Nat) (s t : ι) (a : Nat) (i : ι) : Nat :=
  if i = t then (if i = s then b i - a else b i) + a
  else if i = s then b i - a else b i

/-- The effective balance after `process_effective_balance_updates`, from `old` at balance `bal`.

`down` and `up` are the hysteresis thresholds in Gwei.

`cap` is the validator's `max_effective_balance`. -/
def updated (inc down up cap old bal : Nat) : Nat :=
  if bal + down < old ∨ old + up < bal then min (rounded inc bal) cap else old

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

theorem rounded_of_dvd (aligned : inc ∣ x) : rounded inc x = x := by
  unfold rounded
  rw [Nat.mod_eq_zero_of_dvd aligned, Nat.sub_zero]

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

/-! ## The amount moved -/

variable {cap target source pending : Nat}

theorem unlocked_le_capacity : unlocked cap target source pending ≤ cap - target := by
  unfold unlocked
  omega

/-- The source keeps at least its pending withdrawals, when it holds them. -/
theorem pending_le_remainder (held : pending ≤ source) :
    pending ≤ source - unlocked cap target source pending := by
  unfold unlocked
  omega

theorem unlocked_le_source : unlocked cap target source pending ≤ source := by
  unfold unlocked
  omega

/-- A target at or above its cap receives nothing, so its excess does not grow. -/
theorem unlocked_eq_zero_of_full (full : cap ≤ target) : unlocked cap target source pending = 0 := by
  unfold unlocked
  omega

/-- The target ends at most at the larger of its balance and its cap. -/
theorem add_unlocked_le : target + unlocked cap target source pending ≤ max target cap := by
  unfold unlocked
  omega

/-- The amount drains the source down to its pending withdrawals, or fills the target to its cap. -/
theorem unlocked_cases (held : pending ≤ source) :
    source - unlocked cap target source pending = pending ∨
      target + unlocked cap target source pending = cap ∨
      unlocked cap target source pending = 0 := by
  unfold unlocked
  omega

/-! ## One consolidation on balances -/

variable {ι : Type} [DecidableEq ι]

/-- A consolidation of a validator into itself keeps its balance, since `a` is at most it. -/
theorem move_self (b : ι → Nat) (s : ι) {a : Nat} (le : a ≤ b s) : move b s s a = b := by
  funext i
  unfold move
  by_cases hit : i = s
  · subst hit
    simp only [ite_true]
    omega
  · simp [hit]

/-- A consolidation raises only its target's balance. -/
theorem move_le_of_ne (b : ι → Nat) (s t : ι) (a : Nat) {i : ι} (other : i ≠ t) :
    move b s t a i ≤ b i := by
  unfold move
  split
  · contradiction
  · split <;> omega

theorem move_source (b : ι → Nat) {s t : ι} (ne : s ≠ t) (a : Nat) : move b s t a s = b s - a := by
  simp [move, ne]

theorem move_target (b : ι → Nat) {s t : ι} (ne : s ≠ t) (a : Nat) : move b s t a t = b t + a := by
  simp [move, Ne.symm ne]

/-- Each index stays at most the larger of its balance and its cap.

So the caps hold along any run of consolidations, with repeated or self endpoints.

This needs each index to start at most at its cap or never receive. -/
theorem move_unlocked_within (b : ι → Nat) (caps : ι → Nat) (pend : ι → Nat) (s t : ι) {i : ι}
    (within : b i ≤ caps i) :
    move b s t (unlocked (caps t) (b t) (b s) (pend s)) i ≤ caps i := by
  by_cases hit : i = t
  · subst hit
    by_cases same : s = i
    · subst same
      rw [move_self b s unlocked_le_source]
      exact within
    · rw [move_target b same]
      have := add_unlocked_le (cap := caps i) (target := b i) (source := b s) (pending := pend s)
      omega
  · exact Nat.le_trans (move_le_of_ne b s t _ hit) within

/-- A consolidation keeps the sum of the source's and the target's balances. -/
theorem move_pair_sum (b : ι → Nat) {s t : ι} (ne : s ≠ t) {a : Nat} (le : a ≤ b s) :
    move b s t a s + move b s t a t = b s + b t := by
  rw [move_source b ne, move_target b ne]
  omega

/-! ## The effective-balance pass -/

variable {down up old bal : Nat}

/-- An effective balance within its cap stays within it. -/
theorem updated_le_cap (within : old ≤ cap) : updated inc down up cap old bal ≤ cap := by
  unfold updated
  split <;> omega

/-- An updated effective balance is at most the balance, in whole increments. -/
theorem updated_le_balance_of_moved (moved : bal + down < old ∨ old + up < bal) :
    updated inc down up cap old bal ≤ bal := by
  have := rounded_le inc bal
  unfold updated
  rw [ite_eq_left moved]
  omega

/-- The pass keeps an effective balance inside the band, or sets the rounded balance, capped. -/
theorem updated_cases :
    updated inc down up cap old bal = old ∨
      updated inc down up cap old bal = min (rounded inc bal) cap := by
  unfold updated
  split
  · exact .inr rfl
  · exact .inl rfl

/-- Below its cap, a moved effective balance is within one increment below the balance. -/
theorem balance_sub_updated_lt (pos : 0 < inc) (moved : bal + down < old ∨ old + up < bal)
    (room : rounded inc bal ≤ cap) : bal - updated inc down up cap old bal < inc := by
  have := sub_rounded_lt pos bal
  unfold updated
  rw [ite_eq_left moved]
  omega

/-- An updated effective balance is a whole number of increments when the cap and old one are. -/
theorem updated_dvd (capAligned : inc ∣ cap) (oldAligned : inc ∣ old) :
    inc ∣ updated inc down up cap old bal := by
  unfold updated
  split
  · rw [Nat.min_def]
    split
    · exact rounded_dvd inc bal
    · exact capAligned
  · exact oldAligned

/-- A consolidation target's balance rose; the pass counts it once it leaves the band. -/
theorem updated_of_above (above : old + up < bal) :
    updated inc down up cap old bal = min (rounded inc bal) cap := by
  unfold updated
  rw [ite_eq_left (.inr above)]

/-- A source's balance fell; the pass lowers its effective balance once below the band. -/
theorem updated_of_below (below : bal + down < old) :
    updated inc down up cap old bal = min (rounded inc bal) cap := by
  unfold updated
  rw [ite_eq_left (.inl below)]

/-! ## Reading `UInt64` values -/

theorem toNat_rounded (x k : UInt64) : (x - x % k).toNat = rounded k.toNat x.toNat := by
  have rem : (x % k).toNat = x.toNat % k.toNat := UInt64.toNat_mod _ _
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, rem]; exact Nat.mod_le _ _), rem]
  rfl

theorem toNat_min (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  rw [UInt64.min_def]
  split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le] at h <;> omega

/-- The amount in Gwei, with `saturating_sub` on both sides, is `unlocked`. -/
theorem toNat_unlockedWrite (cap target source pending : UInt64) :
    (min (Uint64.saturatingSub cap target) (Uint64.saturatingSub source pending)).toNat =
      unlocked cap.toNat target.toNat source.toNat pending.toNat := by
  rw [toNat_min, Uint64.toNat_saturatingSub, Uint64.toNat_saturatingSub]
  rfl

end EthLib.Consensus.ConsolidationRounding
