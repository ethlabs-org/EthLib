module

public import EthLib.Base.Proofs.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Order.Lattice

/-!
# How far one effective balance can move over a few epoch ends

At each end the update reads the balance and moves the effective balance only past a band.

`own` gains and losses belong to the validator, such as rewards for its votes.

`shared` credits can go to anyone, such as a proposer reward or a deposit.

If the own moves stay within the downward band, the validator crosses a band once by itself.

Every other crossing then needs a shared credit, which pays one upward band.
-/

@[expose] public section

namespace EthLib.Consensus.PinMoveBand

/-- One epoch end of a validator, in Gwei. The capped balance is `min balance cap`.

`gain` and `loss` are the validator's own moves since the end before, and `credit` a shared one.

`toll` is at least the upward band when a shared credit arrives. -/
structure End (inc down cap balance effective balance' effective' gain loss credit toll : ℕ) :
    Prop where
  /-- The balance rises by at most its credits. -/
  up : balance' ≤ balance + gain + credit
  /-- Up to the cap, the balance falls by at most the validator's own losses. -/
  low : min balance cap ≤ min balance' cap + loss
  /-- A shared credit pays one upward band. -/
  paid : credit = 0 ∨ inc + down ≤ toll
  /-- The effective balance stays, or it moves past a band to the rounded balance. -/
  update : effective' = effective ∨
    ((balance' + down < effective ∨ effective + (inc + down) < balance') ∧
      effective' = min (balance' - balance' % inc) cap)

/-- The moves of a validator over some ends, from its first balance and effective balance.

It adds up the own gains and losses, the shared credits, the tolls, the rises and the falls. -/
inductive Path (inc down cap balance effective : ℕ) :
    (ends balance' effective' gain loss credit toll rise fall : ℕ) → Prop
  | start : Path inc down cap balance effective 0 balance effective 0 0 0 0 0 0
  | next {n b e g l s q r f b' e' g' l' s' q' : ℕ}
      (prior : Path inc down cap balance effective n b e g l s q r f)
      (one : End inc down cap b e b' e' g' l' s' q') :
      Path inc down cap balance effective (n + 1) b' e' (g + g') (l + l') (s + s') (q + q')
        (r + (e' - e)) (f + (e - e'))

variable {inc down cap balance effective n b e g l s q r f : ℕ}

/-- The effective balance stays within the cap. -/
theorem Path.capped (path : Path inc down cap balance effective n b e g l s q r f)
    (within : effective ≤ cap) : e ≤ cap := by
  induction path with
  | start => exact within
  | next _ one ih =>
    rcases one.update with same | ⟨-, moved⟩
    · omega
    · rw [moved]; exact Nat.min_le_right _ _

/-- At any size of the moves, each end adds at most one increment to the rises and to the falls. -/
theorem Path.loud (path : Path inc down cap balance effective n b e g l s q r f)
    (positive : 0 < inc) (within : effective ≤ cap) :
    r + (b - e) ≤ (balance - effective) + g + s + n * inc ∧
      f + (e - min b cap) ≤ (effective - balance) + l + n * inc := by
  induction path with
  | start => constructor <;> omega
  | @next n b e g l s q r f b' e' g' l' s' q' prior one ih =>
    obtain ⟨rises, falls⟩ := ih
    have capE := prior.capped within
    have up := one.up
    have low := one.low
    have rest := Nat.mod_lt b' positive
    rw [Nat.succ_mul]
    rcases one.update with same | ⟨crossed, moved⟩
    · subst same
      constructor <;> omega
    · subst moved
      generalize b' % inc = m at *
      constructor <;> omega

/-- What a quiet validator can rise by itself: once, and only past the upward band. -/
def quietRise (inc down cap balance effective gain : ℕ) : ℕ :=
  if effective + (inc + down) < balance + gain then min (balance + gain) cap - effective else 0

/-- What a quiet validator can fall by itself: once, and only past the downward band. -/
def quietFall (inc down balance effective loss : ℕ) : ℕ :=
  if effective ≤ balance - loss + down then 0
  else effective - (balance - loss - (balance - loss) % inc)

/-- The state of a quiet validator before its first move. -/
private def Unmoved (inc down cap balance effective b e g l s q r f : ℕ) : Prop :=
  e = effective ∧ r = 0 ∧ f = 0 ∧ b ≤ balance + g + s ∧ min balance cap ≤ min b cap + l ∧
    (s = 0 ∨ inc + down ≤ q)

/-- The state of a quiet validator after a move.

`gs`, `ls`, `ss` and `qs` are the own moves, the shared credits and the tolls since that move. -/
private def Moved (inc down cap rises falls b e g l s q r f : ℕ) : Prop :=
  ∃ gs ls ss qs, gs ≤ g ∧ ls ≤ l ∧ (ss = 0 ∨ inc + down ≤ qs) ∧
    (e = cap ∨ b < e + inc + gs + ss) ∧ e ≤ min b cap + ls ∧
    r + ss + qs ≤ rises + s + q ∧ f ≤ falls

/-- **A quiet validator crosses each band at most once by itself.**

Its own gains and losses together stay within the downward band.

Then its rises are at most its own one, the shared credits and their tolls.

Its falls are at most its own one. -/
theorem Path.quiet (path : Path inc down cap balance effective n b e g l s q r f)
    (positive : 0 < inc) (within : effective ≤ cap) {gain loss : ℕ} (gains : g ≤ gain)
    (losses : l ≤ loss) (quiet : gain + loss ≤ down) :
    r ≤ quietRise inc down cap balance effective gain + s + q ∧
      f ≤ quietFall inc down balance effective loss := by
  have state : Unmoved inc down cap balance effective b e g l s q r f ∨
      Moved inc down cap (quietRise inc down cap balance effective gain)
        (quietFall inc down balance effective loss) b e g l s q r f := by
    induction path with
    | start => exact .inl ⟨rfl, rfl, rfl, by omega, by omega, .inl rfl⟩
    | @next n b e g l s q r f b' e' g' l' s' q' prior one ih =>
      have capE := prior.capped within
      have up := one.up
      have low := one.low
      have paid := one.paid
      have rest := Nat.mod_lt b' positive
      have before := ih (by omega) (by omega)
      rcases one.update with same | ⟨crossed, moved⟩
      · -- No move at this end, so the sums since the last move grow.
        subst same
        rcases before with ⟨rfl, rfl, rfl, high, floor, tolls⟩ |
          ⟨gs, ls, ss, qs, gsLe, lsLe, tolls, near, floor, rises, falls⟩
        · exact .inl ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩
        · refine .inr ⟨gs + g', ls + l', ss + s', qs + q', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
      · -- A move resets them.
        refine .inr ⟨0, 0, 0, 0, Nat.zero_le _, Nat.zero_le _, .inl rfl, ?_, ?_, ?_, ?_⟩
        · subst moved; omega
        · subst moved; omega
        · rcases before with ⟨rfl, rfl, rfl, high, floor, tolls⟩ |
            ⟨gs, ls, ss, qs, gsLe, lsLe, tolls, near, floor, rises, falls⟩
          · unfold quietRise
            subst moved
            split <;> omega
          · subst moved
            omega
        · rcases before with ⟨rfl, rfl, rfl, high, floor, tolls⟩ |
            ⟨gs, ls, ss, qs, gsLe, lsLe, tolls, near, floor, rises, falls⟩
          · unfold quietFall
            rcases crossed with fell | rose
            · have mono := Base.rounded_mono inc (show balance - loss ≤ b' by omega)
              have part := Nat.mod_le b' inc
              subst moved
              split <;> omega
            · subst moved
              split <;> omega
          · subst moved
            omega
  rcases state with ⟨-, rfl, rfl, -⟩ | ⟨gs, ls, ss, qs, -, -, -, -, -, rises, falls⟩ <;>
    constructor <;> omega

end EthLib.Consensus.PinMoveBand
