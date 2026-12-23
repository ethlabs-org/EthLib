module

public import EthLib.Consensus.Proofs.Transition.EpochUpdates

/-!
# Proofs: the rise of one effective balance from any point on an Izar balance path

An update can lower the effective balance to the stored maximum and leave the balance intact.

A later threshold increase can then let the effective balance recover without a credit.

The opening surplus therefore uses the smaller of the two values at the start of the path.
-/

@[expose] public section

namespace EthLib.Consensus.StakeFall

open Base

/-- The three amounts at one registry position, in Gwei. -/
structure BalancePoint where
  balance : Nat
  effective : Nat
  cap : Nat

/-- Changes at one position, indexed by the final amounts and the sum of all credits.

Each payment or credit is a separate move. A request can lower the cap only to the balance or above.
-/
inductive BalancePath (p : Preset) (x : BalancePoint) : BalancePoint → Nat → Prop where
  | nil : BalancePath p x x 0
  | move {m : BalancePoint} {a : Nat} (pre : BalancePath p x m a) (balance : Nat) :
      BalancePath p x {m with balance} (a + (balance - m.balance))
  | request {m : BalancePoint} {a : Nat} (pre : BalancePath p x m a) (cap : Nat)
      (ok : m.balance ≤ cap) : BalancePath p x {m with cap} a
  | update {a : Nat} {balance effective cap result : Gwei}
      (pre : BalancePath p x ⟨balance.toNat, effective.toNat, cap.toNat⟩ a)
      (ok : updatedEffectiveBalance p cap balance effective = .ok result) :
      BalancePath p x ⟨balance.toNat, result.toNat, cap.toNat⟩ a

/-- The opening balance above the lower of the two values and the upward band. -/
def surplus (p : Preset) (x : BalancePoint) : Nat :=
  x.balance - (min x.effective x.cap + p.upwardBand)

variable {p : Preset} {x m u : BalancePoint} {a b : Nat}

/-- Only credits can increase the surplus. -/
theorem BalancePath.gap (bands : p.IncrementWithinUpwardBand) (pre : BalancePath p x m a) :
    m.balance ≤ min m.effective m.cap + p.upwardBand + surplus p x + a := by
  induction pre with
  | nil => unfold surplus; omega
  | move _ _ ih => dsimp; omega
  | request _ _ ok ih => dsimp; omega
  | update _ ok ih =>
    dsimp at ih ⊢
    rcases updatedEffectiveBalance_band bands ok with within | capped
    · omega
    · have := UInt64.le_iff_toNat_le.mp capped
      omega

/-- An update cannot raise the larger of the balance and the effective balance. -/
theorem BalancePath.funded (tail : BalancePath p m u b) :
    max u.balance u.effective ≤ max m.balance m.effective + b := by
  induction tail with
  | nil => omega
  | move _ _ ih => dsimp; omega
  | request _ _ _ ih => exact ih
  | update _ ok ih =>
    dsimp at ih ⊢
    have := updatedEffectiveBalance_le_max ok
    omega

/-- The rise from any intermediate point costs at most the opening surplus, credits and one band. -/
theorem rise_from_any_start (bands : p.IncrementWithinUpwardBand)
    (pre : BalancePath p x m a) (tail : BalancePath p m u b) :
    u.effective ≤ m.effective + (a + b) + p.upwardBand + surplus p x := by
  have := pre.gap bands
  have := tail.funded
  omega

end EthLib.Consensus.StakeFall
