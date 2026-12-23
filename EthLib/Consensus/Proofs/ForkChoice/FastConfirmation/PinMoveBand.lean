module

public import EthLib.Base.Proofs.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Order.Lattice

/-!
# How far one effective balance can move over a few epoch ends

At each end the update reads the balance and moves the effective balance only past a band.

`own` gains and losses belong to the validator, such as rewards for its votes.

`shared` credits can go to anyone, such as a proposer reward or a deposit.

If the own moves are too small, the validator crosses a band at most once by itself.

Every other crossing then needs a shared credit, which pays one upward band.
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

/-- The state of a quiet validator before its first move. -/
private def Unmoved (inc up down cap balance effective b e g l s q d x r f : ℕ) : Prop :=
  e = effective ∧ r = 0 ∧ f = 0 ∧ b ≤ balance + g + s ∧ min balance cap ≤ min b cap + l + d ∧
    (s = 0 ∨ up ≤ q) ∧ (d = 0 ∨ min cap (d + (inc + down)) ≤ d + x)

/-- The state of a quiet validator after a move.

The amounts with the letter `s` at the end are those since that move. -/
private def Moved (inc up down cap rises falls b e g l s q d x r f : ℕ) : Prop :=
  ∃ gs ls ss qs ds xs, gs ≤ g ∧ ls ≤ l ∧ (ss = 0 ∨ up ≤ qs) ∧
    (ds = 0 ∨ min cap (ds + (inc + down)) ≤ ds + xs) ∧
    (e = cap ∨ b < e + inc + gs + ss) ∧ e ≤ min b cap + ls + ds ∧
    r + ss + qs ≤ rises + s + q ∧ f + ds + xs ≤ falls + d + x

/-- The first move of a quiet validator. -/
private theorem moved_of_unmoved {b' e' g' l' s' q' d' x' gain loss : ℕ} (positive : 0 < inc)
    (wide : inc ≤ up) (within : effective ≤ cap) (gains : g + g' ≤ gain) (losses : l + l' ≤ loss)
    (quiet : gain + loss ≤ min down (up - inc))
    (one : End inc up down cap b e b' e' g' l' s' q' d' x')
    (before : Unmoved inc up down cap balance effective b e g l s q d x r f)
    (crossed : b' + down < e ∨ e + up < b') (moved : e' = min (b' - b' % inc) cap) :
    Moved inc up down cap (quietRise up cap balance effective gain)
      (quietFall inc down balance effective loss) b' e' (g + g') (l + l') (s + s') (q + q')
      (d + d') (x + x') (r + (e' - e)) (f + (e - e')) := by
  obtain ⟨rfl, rfl, rfl, above, floor, tolls, fines⟩ := before
  obtain ⟨high, low, paid, fined, -⟩ := one
  have rest := Nat.mod_lt b' positive
  have part := Nat.mod_le (balance - loss) inc
  have mono := fun le => Base.rounded_mono inc (low := balance - loss) (high := b') le
  generalize b' % inc = m at *
  subst moved
  refine ⟨0, 0, 0, 0, 0, 0, Nat.zero_le _, Nat.zero_le _, .inl rfl, .inl rfl, by omega, by omega,
    ?_, ?_⟩
  · clear low floor fines fined mono part
    have pays : s + s' = 0 ∨ up ≤ q + q' := by omega
    have top : b' ≤ balance + gain + (s + s') := by omega
    clear above high tolls paid
    unfold quietRise
    rcases crossed with fell | rose <;> split <;> omega
  · clear above high tolls paid
    have pays : d + d' = 0 ∨ min cap (d + d' + (inc + down)) ≤ d + d' + (x + x') := by omega
    have reach : min balance cap ≤ b' + loss + (d + d') := by omega
    clear low floor fines fined
    unfold quietFall
    rcases crossed with fell | rose
    · rw [Nat.min_eq_left (by omega : b' - m ≤ cap)]
      rcases pays with none | some
      · have := mono (by omega)
        split <;> omega
      · split <;> omega
    · have up : e ≤ min (b' - m) cap := by omega
      rw [Nat.sub_eq_zero_of_le up]
      exact Nat.zero_le _

/-- A later move of a quiet validator: a shared credit or a debit has to cause it. -/
private theorem moved_of_moved {b' e' g' l' s' q' d' x' rises falls gain loss : ℕ}
    (positive : 0 < inc) (wide : inc ≤ up) (gains : g + g' ≤ gain) (losses : l + l' ≤ loss)
    (quiet : gain + loss ≤ min down (up - inc)) (capped : e ≤ cap)
    (one : End inc up down cap b e b' e' g' l' s' q' d' x')
    (before : Moved inc up down cap rises falls b e g l s q d x r f)
    (crossed : b' + down < e ∨ e + up < b') (moved : e' = min (b' - b' % inc) cap) :
    Moved inc up down cap rises falls b' e' (g + g') (l + l') (s + s') (q + q') (d + d')
      (x + x') (r + (e' - e)) (f + (e - e')) := by
  obtain ⟨gs, ls, ss, qs, ds, xs, gsLe, lsLe, tolls, fines, near, floor, riseLe, fallLe⟩ := before
  obtain ⟨high, low, paid, fined, -⟩ := one
  have rest := Nat.mod_lt b' positive
  generalize b' % inc = m at *
  subst moved
  refine ⟨0, 0, 0, 0, 0, 0, Nat.zero_le _, Nat.zero_le _, .inl rfl, .inl rfl, by omega, by omega,
    ?_, ?_⟩
  · clear low floor fines fined fallLe
    rcases crossed with fell | rose
    · have down : min (b' - m) cap ≤ e := by omega
      rw [Nat.sub_eq_zero_of_le down]
      omega
    · rcases near with atCap | near
      · have down : min (b' - m) cap ≤ e := by omega
        rw [Nat.sub_eq_zero_of_le down]
        omega
      · have pays : ss + s' = 0 ∨ up ≤ qs + q' := by omega
        have top : b' < e + inc + gain + (ss + s') := by omega
        clear near high tolls paid
        omega
  · clear near high tolls paid riseLe
    rcases crossed with fell | rose
    · have pays : ds + d' = 0 ∨
          min cap (ds + d' + (inc + down)) ≤ ds + d' + (xs + x') := by omega
      have reach : e ≤ b' + loss + (ds + d') := by omega
      clear low floor fines fined
      rw [Nat.min_eq_left (by omega : b' - m ≤ cap)]
      omega
    · have up : e ≤ min (b' - m) cap := by omega
      rw [Nat.sub_eq_zero_of_le up]
      omega

/-- **A quiet validator crosses each band at most once by itself.**

Its own gains and losses together are too small to cross a band after a move.

Then its rises are at most its own one, the shared credits and their tolls.

Its falls are at most its own one, the debits and their fines. -/
theorem Path.quiet (path : Path inc up down cap balance effective n b e g l s q d x r f)
    (positive : 0 < inc) (wide : inc ≤ up) (within : effective ≤ cap) {gain loss : ℕ}
    (gains : g ≤ gain) (losses : l ≤ loss) (quiet : gain + loss ≤ min down (up - inc)) :
    r ≤ quietRise up cap balance effective gain + s + q ∧
      f ≤ quietFall inc down balance effective loss + d + x := by
  have state : Unmoved inc up down cap balance effective b e g l s q d x r f ∨
      Moved inc up down cap (quietRise up cap balance effective gain)
        (quietFall inc down balance effective loss) b e g l s q d x r f := by
    induction path with
    | start => exact .inl ⟨rfl, rfl, rfl, by omega, by omega, .inl rfl, .inl rfl⟩
    | @next n b e g l s q d x r f b' e' g' l' s' q' d' x' prior one ih =>
      have capE := prior.capped within
      have high := one.rises
      have low := one.falls
      have paid := one.paid
      have fined := one.fined
      have rest := Nat.mod_lt b' positive
      have before := ih (by omega) (by omega)
      rcases one.update with same | ⟨crossed, moved⟩
      · -- No move at this end, so the sums since the last move grow.
        subst same
        rcases before with ⟨rfl, rfl, rfl, above, floor, tolls, fines⟩ |
          ⟨gs, ls, ss, qs, ds, xs, gsLe, lsLe, tolls, fines, near, floor, rises, falls⟩
        · exact .inl ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · refine .inr ⟨gs + g', ls + l', ss + s', qs + q', ds + d', xs + x',
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
      · -- A move resets them.
        rcases before with first | later
        · exact .inr (moved_of_unmoved positive wide within (by omega) (by omega) quiet one first
            crossed moved)
        · exact .inr (moved_of_moved positive wide (by omega) (by omega) quiet capE one later
            crossed moved)
  rcases state with ⟨-, rfl, rfl, -⟩ | ⟨gs, ls, ss, qs, ds, xs, -, -, -, -, -, -, rises, falls⟩ <;>
    constructor <;> omega

end EthLib.Consensus.PinMoveBand
