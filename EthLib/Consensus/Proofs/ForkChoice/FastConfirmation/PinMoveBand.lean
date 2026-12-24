module

public import EthLib.Base.Proofs.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Order.Lattice

/-!
# How far one effective balance can move over a few epoch ends

At each end the update reads the balance and moves the effective balance only past a band.

`own` gains and losses belong to the validator, such as rewards for its votes.

`shared` credits can go to anyone, such as a proposer reward or a deposit.

If the own gains are too small, the validator rises over a band at most once by itself.

Every other rise then needs a shared credit, which pays one upward band.

The same holds for own losses, falls and slashing debits.
-/

@[expose] public section

namespace EthLib.Consensus.PinMoveBand

/-- One epoch end of a validator, in Gwei. The capped balance is `min balance cap`.

`gain` and `loss` are the validator's own moves since the end before, and `credit` a shared one.

`toll` is at least the upward band when a shared credit arrives.

`debit` is what a slashing takes, and `fine` then pays for the move that it can cause. -/
structure End (inc up down cap balance effective balance' effective' gain loss credit toll
    debit fine : ℕ) : Prop where
  /-- The balance rises by at most its credits. -/
  rises : balance' ≤ balance + gain + credit
  /-- Up to the cap, the balance falls by at most the own losses and the debit. -/
  falls : min balance cap ≤ min balance' cap + loss + debit
  /-- A shared credit pays one upward band. -/
  paid : credit = 0 ∨ up ≤ toll
  /-- A debit pays one increment and one downward band, up to the cap in all. -/
  fined : debit = 0 ∨ min cap (debit + (inc + down)) ≤ debit + fine
  /-- The effective balance stays, or it moves past a band to the rounded balance. -/
  update : effective' = effective ∨
    ((balance' + down < effective ∨ effective + up < balance') ∧
      effective' = min (balance' - balance' % inc) cap)

/-- The moves of a validator over some ends, from its first balance and effective balance.

It adds up the own gains and losses, the shared credits and their tolls, and the debits and fines.

It also adds up the rises and the falls of the effective balance. -/
inductive Path (inc up down cap balance effective : ℕ) :
    (ends balance' effective' gain loss credit toll debit fine rise fall : ℕ) → Prop
  | start : Path inc up down cap balance effective 0 balance effective 0 0 0 0 0 0 0 0
  | next {n b e g l s q d x r f b' e' g' l' s' q' d' x' : ℕ}
      (prior : Path inc up down cap balance effective n b e g l s q d x r f)
      (one : End inc up down cap b e b' e' g' l' s' q' d' x') :
      Path inc up down cap balance effective (n + 1) b' e' (g + g') (l + l') (s + s') (q + q')
        (d + d') (x + x') (r + (e' - e)) (f + (e - e'))

variable {inc up down cap balance effective n b e g l s q d x r f : ℕ}

/-- The effective balance stays within the cap. -/
theorem Path.capped (path : Path inc up down cap balance effective n b e g l s q d x r f)
    (within : effective ≤ cap) : e ≤ cap := by
  induction path with
  | start => exact within
  | next _ one ih =>
    rcases one.update with same | ⟨-, moved⟩
    · omega
    · rw [moved]; exact Nat.min_le_right _ _

/-- At any size of the moves, each end adds at most one increment to the rises and to the falls. -/
theorem Path.loud (path : Path inc up down cap balance effective n b e g l s q d x r f)
    (positive : 0 < inc) (within : effective ≤ cap) :
    r + (min b cap - e) ≤ (min balance cap - effective) + g + s + n * inc ∧
      f + (e - min b cap) ≤ (effective - balance) + l + d + n * inc := by
  induction path with
  | start => constructor <;> omega
  | @next n b e g l s q d x r f b' e' g' l' s' q' d' x' prior one ih =>
    obtain ⟨rises, falls⟩ := ih
    have capE := prior.capped within
    have high := one.rises
    have low := one.falls
    have rest := Nat.mod_lt b' positive
    rw [Nat.succ_mul]
    rcases one.update with same | ⟨crossed, moved⟩
    · subst same
      constructor <;> omega
    · subst moved
      generalize b' % inc = m at *
      constructor <;> omega

/-- Each end moves the effective balance by at most the cap. -/
theorem Path.most (path : Path inc up down cap balance effective n b e g l s q d x r f)
    (within : effective ≤ cap) : r ≤ n * cap ∧ f ≤ n * cap := by
  induction path with
  | start => constructor <;> omega
  | @next n b e g l s q d x r f b' e' g' l' s' q' d' x' prior one ih =>
    have before := prior.capped within
    have after := (prior.next one).capped within
    rw [Nat.succ_mul]
    constructor <;> omega

/-- The effective balance falls below the start by at most the losses, the debits and one increment.

An update sets it within one increment of the capped balance at that end. -/
theorem Path.low (path : Path inc up down cap balance effective n b e g l s q d x r f)
    (positive : 0 < inc) (within : effective ≤ cap) :
    min balance cap ≤ min b cap + l + d ∧
      min (min balance effective) cap ≤ e + l + d + inc := by
  induction path with
  | start => constructor <;> omega
  | @next n b e g l s q d x r f b' e' g' l' s' q' d' x' prior one ih =>
    obtain ⟨capped, least⟩ := ih
    have low := one.falls
    have rest := Nat.mod_lt b' positive
    rcases one.update with same | ⟨-, moved⟩
    · subst same
      constructor <;> omega
    · subst moved
      generalize b' % inc = m at *
      constructor <;> omega

/-- What a quiet validator can rise by itself: once, and only past the upward band. -/
def quietRise (up cap balance effective gain : ℕ) : ℕ :=
  if effective + up < balance + gain then min (balance + gain) cap - effective else 0

/-- What a quiet validator can fall by itself: once, and only past the downward band. -/
def quietFall (inc down balance effective loss : ℕ) : ℕ :=
  if effective ≤ balance - loss + down then 0
  else effective - (balance - loss - (balance - loss) % inc)

/-- **A validator with small own gains rises over the upward band at most once by itself.**

After a move its balance is within one increment of the effective balance.

So the next rise needs the rest of the band, whatever it has lost since.

Every further rise then has a shared credit, which pays for it with its toll. -/
theorem Path.quiet_rise (path : Path inc up down cap balance effective n b e g l s q d x r f)
    (positive : 0 < inc) (wide : inc ≤ up) (within : effective ≤ cap) {gain : ℕ}
    (gains : g ≤ gain) (quiet : gain ≤ up - inc) :
    r ≤ quietRise up cap balance effective gain + s + q := by
  -- Before the first move the sums run from the start, and after a move they run from that move.
  have state : (e = effective ∧ r = 0 ∧ b ≤ balance + g + s ∧ (s = 0 ∨ up ≤ q)) ∨
      ∃ gs ss qs, gs ≤ g ∧ (ss = 0 ∨ up ≤ qs) ∧ (e = cap ∨ b < e + inc + gs + ss) ∧
        r + ss + qs ≤ quietRise up cap balance effective gain + s + q := by
    induction path with
    | start => exact .inl ⟨rfl, rfl, by omega, .inl rfl⟩
    | @next n b e g l s q d x r f b' e' g' l' s' q' d' x' prior one ih =>
      have capE := prior.capped within
      have high := one.rises
      have paid := one.paid
      have rest := Nat.mod_lt b' positive
      have before := ih (by omega)
      clear ih
      rcases one.update with same | ⟨crossed, moved⟩
      · subst same
        rcases before with ⟨rfl, rfl, above, tolls⟩ | ⟨gs, ss, qs, gsLe, tolls, near, rises⟩
        · exact .inl ⟨rfl, by omega, by omega, by omega⟩
        · refine .inr ⟨gs + g', ss + s', qs + q', ?_, ?_, ?_, ?_⟩ <;> omega
      · generalize b' % inc = m at *
        subst moved
        refine .inr ⟨0, 0, 0, Nat.zero_le _, .inl rfl, by clear before; omega, ?_⟩
        rcases before with ⟨rfl, rfl, above, tolls⟩ | ⟨gs, ss, qs, gsLe, tolls, near, rises⟩
        · have pays : s + s' = 0 ∨ up ≤ q + q' := by omega
          have top : b' ≤ balance + gain + (s + s') := by omega
          clear above high tolls paid
          unfold quietRise
          rcases crossed with fell | rose <;> split <;> omega
        · rcases crossed with fell | rose
          · have low : min (b' - m) cap ≤ e := by omega
            rw [Nat.sub_eq_zero_of_le low]
            omega
          · rcases near with atCap | near
            · have low : min (b' - m) cap ≤ e := by omega
              rw [Nat.sub_eq_zero_of_le low]
              omega
            · have pays : ss + s' = 0 ∨ up ≤ qs + q' := by omega
              have top : b' < e + inc + gain + (ss + s') := by omega
              clear near high tolls paid
              omega
  rcases state with ⟨-, rfl, -⟩ | ⟨gs, ss, qs, -, -, -, rises⟩ <;> omega

/-- **A validator with small own losses falls under the downward band at most once by itself.**

After a move its effective balance is at most its balance.

So the next fall needs a loss of a whole band, whatever it has gained since.

Every further fall then has a debit, which pays for it with its fine. -/
theorem Path.quiet_fall (path : Path inc up down cap balance effective n b e g l s q d x r f)
    (positive : 0 < inc) (wide : inc ≤ up) (within : effective ≤ cap) {loss : ℕ}
    (losses : l ≤ loss) (quiet : loss ≤ down) :
    f ≤ quietFall inc down balance effective loss + d + x := by
  have state : (e = effective ∧ f = 0 ∧ min balance cap ≤ min b cap + l + d ∧
        (d = 0 ∨ min cap (d + (inc + down)) ≤ d + x)) ∨
      ∃ ls ds xs, ls ≤ l ∧ (ds = 0 ∨ min cap (ds + (inc + down)) ≤ ds + xs) ∧
        e ≤ min b cap + ls + ds ∧
          f + ds + xs ≤ quietFall inc down balance effective loss + d + x := by
    induction path with
    | start => exact .inl ⟨rfl, rfl, by omega, .inl rfl⟩
    | @next n b e g l s q d x r f b' e' g' l' s' q' d' x' prior one ih =>
      have capE := prior.capped within
      have low := one.falls
      have fined := one.fined
      have rest := Nat.mod_lt b' positive
      have before := ih (by omega)
      clear ih
      rcases one.update with same | ⟨crossed, moved⟩
      · subst same
        rcases before with ⟨rfl, rfl, floor, fines⟩ | ⟨ls, ds, xs, lsLe, fines, floor, falls⟩
        · exact .inl ⟨rfl, by omega, by omega, by omega⟩
        · refine .inr ⟨ls + l', ds + d', xs + x', ?_, ?_, ?_, ?_⟩ <;> omega
      · have part := Nat.mod_le (balance - loss) inc
        have mono := fun le => Base.rounded_mono inc (low := balance - loss) (high := b') le
        generalize b' % inc = m at *
        subst moved
        refine .inr ⟨0, 0, 0, Nat.zero_le _, .inl rfl, by clear before; omega, ?_⟩
        rcases before with ⟨rfl, rfl, floor, fines⟩ | ⟨ls, ds, xs, lsLe, fines, floor, falls⟩
        · have pays : d + d' = 0 ∨ min cap (d + d' + (inc + down)) ≤ d + d' + (x + x') := by omega
          have reach : min balance cap ≤ b' + loss + (d + d') := by omega
          clear low floor fines fined
          unfold quietFall
          rcases crossed with fell | rose
          · rw [Nat.min_eq_left (by omega : b' - m ≤ cap)]
            rcases pays with none | some
            · have := mono (by omega)
              split <;> omega
            · split <;> omega
          · have high : e ≤ min (b' - m) cap := by omega
            rw [Nat.sub_eq_zero_of_le high]
            exact Nat.zero_le _
        · clear mono part
          rcases crossed with fell | rose
          · have pays : ds + d' = 0 ∨
                min cap (ds + d' + (inc + down)) ≤ ds + d' + (xs + x') := by omega
            have reach : e ≤ b' + loss + (ds + d') := by omega
            clear low floor fines fined
            rw [Nat.min_eq_left (by omega : b' - m ≤ cap)]
            omega
          · have high : e ≤ min (b' - m) cap := by omega
            rw [Nat.sub_eq_zero_of_le high]
            omega
  rcases state with ⟨-, rfl, -⟩ | ⟨ls, ds, xs, -, -, -, falls⟩ <;> omega

end EthLib.Consensus.PinMoveBand
