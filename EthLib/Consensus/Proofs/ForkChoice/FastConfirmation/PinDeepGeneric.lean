module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJointCoefficients

/-!
# Proofs: the deep PQ pin's coefficients at every depth

The deep ledger bridge prices each of its sets once, at the split's price `s`.

Its events price a key at each update's input, so a key's events together cost at most its falls.

This file bounds the bridge per key, and the drift and bridge per epoch end, at every depth.

Summed over the ends at depth `d`, the per-end extras are `4 * d - 10` on rises.

On falls they are `6 * d - 15`.

The near-exit cohort's uplift weighs at most 11, and a due key's at most 12, at every depth.

Each bound is a statement about prices and membership bits, as in `PinJointCoefficients.lean`.

Tying them to reached runs is the producer's work for `PinDeepBalanceDriftWithin`.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.PinDeepGeneric

open PinJoint

/-! ## The bridge of one key -/

/-- A set term of the bridge for one key: the set's price, less the prices of its events.

The set prices the key once at `s` if it has an event; each event prices it at its own input. -/
def setTerm (k s : ℕ) (events : List ℕ) : ℤ :=
  (k : ℤ) * (if events = [] then 0 else (s : ℤ)) - (k : ℤ) * (events.sum : ℤ)

/-- A set term is at most its weight times the fall from the split's price to any event's price.

One event already pays the set's price less its fall, and further events only lower the term. -/
theorem setTerm_le (k s fall : ℕ) (events : List ℕ) (falls : ∀ p ∈ events, s ≤ p + fall) :
    setTerm k s events ≤ (k : ℤ) * (fall : ℤ) := by
  unfold setTerm
  cases events with
  | nil => simp only [↓reduceIte, List.sum_nil, Nat.cast_zero, mul_zero, sub_zero]; positivity
  | cons p rest =>
    have first : s ≤ p + fall := falls p List.mem_cons_self
    have total : ((p :: rest).sum : ℤ) ≥ (p : ℤ) := by
      simp only [List.sum_cons, Nat.cast_add]
      have : (0 : ℤ) ≤ (rest.sum : ℤ) := Int.natCast_nonneg _
      omega
    simp only [reduceCtorEq, ↓reduceIte]
    have kNonneg : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg _
    have gap : (s : ℤ) - ((p :: rest).sum : ℤ) ≤ (fall : ℤ) := by omega
    calc (k : ℤ) * (s : ℤ) - (k : ℤ) * ((p :: rest).sum : ℤ)
        = (k : ℤ) * ((s : ℤ) - ((p :: rest).sum : ℤ)) := by ring
      _ ≤ (k : ℤ) * (fall : ℤ) := Int.mul_le_mul_of_nonneg_left gap kNonneg

/-- The credit term of the bridge for one key: its credits at their inputs, less its removal.

A key leaves the candidates at most once on a branch, and a credited key is removed. -/
def creditTerm (k s : ℕ) (credits : List ℕ) (removed : Bool) : ℤ :=
  (k : ℤ) * (credits.sum : ℤ) - (k : ℤ) * (if removed then (s : ℤ) else 0)

/-- A credit term is at most its weight times the rise from the split's price to the credit. -/
theorem creditTerm_le (k s rise : ℕ) (credits : List ℕ) (removed : Bool)
    (once : credits.length ≤ 1) (rises : ∀ p ∈ credits, p ≤ s + rise)
    (classified : credits ≠ [] → removed = true) :
    creditTerm k s credits removed ≤ (k : ℤ) * (rise : ℤ) := by
  unfold creditTerm
  have kNonneg : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg _
  have riseNonneg : (0 : ℤ) ≤ (rise : ℤ) := Int.natCast_nonneg _
  match credits, once with
  | [], _ =>
    simp only [List.sum_nil, Nat.cast_zero, mul_zero, zero_sub]
    have : (0 : ℤ) ≤ (k : ℤ) * (if removed then (s : ℤ) else 0) := by
      split <;> positivity
    nlinarith
  | [p], _ =>
    have bound : p ≤ s + rise := rises p List.mem_cons_self
    have rem := classified (List.cons_ne_nil p [])
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, rem, ↓reduceIte]
    have gap : (p : ℤ) - (s : ℤ) ≤ (rise : ℤ) := by omega
    calc (k : ℤ) * (p : ℤ) - (k : ℤ) * (s : ℤ) = (k : ℤ) * ((p : ℤ) - (s : ℤ)) := by ring
      _ ≤ (k : ℤ) * (rise : ℤ) := Int.mul_le_mul_of_nonneg_left gap kNonneg

/-- **The per-key falls lemma.** One branch's bridge for one key is at most its weighted moves.

The admission and displacement weights take its fall, and the credit weight takes its rise.

The bound does not depend on how many updates the branch has, so it holds at every depth. -/
theorem keyBridge_le (kA kD kC s fall rise : ℕ) (admitted displaced credits : List ℕ)
    (removed : Bool) (admFalls : ∀ p ∈ admitted, s ≤ p + fall)
    (dispFalls : ∀ p ∈ displaced, s ≤ p + fall) (once : credits.length ≤ 1)
    (rises : ∀ p ∈ credits, p ≤ s + rise) (classified : credits ≠ [] → removed = true) :
    setTerm kA s admitted + setTerm kD s displaced + creditTerm kC s credits removed ≤
      ((kA + kD : ℕ) : ℤ) * (fall : ℤ) + (kC : ℤ) * (rise : ℤ) := by
  have a := setTerm_le kA s fall admitted admFalls
  have b := setTerm_le kD s fall displaced dispFalls
  have c := creditTerm_le kC s rise credits removed once rises classified
  push_cast
  linarith

/-! ## The coefficient of one epoch end

On a rise the bridge adds only its credit weight, 3 on either branch, if a credit follows the end.

On a fall it adds at most its admission and displacement weights: `2 + 1` on A and `1 + 2` on B.

It adds them only if such an event follows the end, since `keyBridge_le`'s fall ends at an event.

The drift weights are `PinJoint.weightA` and `PinJoint.weightB` at the branches' ends. -/

/-- A's coefficient on a rise at an end: its drift weight, and 3 if a credit follows.

A credited key left the candidates, so it is in neither the call's current nor next core.

It is in the call's previous core exactly when it left at A's last update (`late`).

That update reads the previous core and writes the current one. -/
theorem riseA_le : ∀ prev cur next voter credited late : Bool,
    (!voter || cur) = true → (!credited || (!cur && !next)) = true →
    (!(credited && !late) || !prev) = true → (!(credited && late) || prev) = true →
    weightA prev cur next voter + 3 * bit credited ≤
      2 + (if credited && !late then 1 else 0) := by
  decide

/-- B's coefficient on a rise at an end: its drift weight, and 3 if a credit follows.

B's drift weight is at most 3 for every membership, so it needs no fact about the credit. -/
theorem riseB_le : ∀ other counted credited : Bool,
    weightB other counted + 3 * bit credited ≤ 3 + (if credited then 3 else 0) := by
  decide

/-- A's coefficient on a fall at an end: its drift weight's magnitude, at most 4.

It adds `2 + 1` when an admission or displacement follows. -/
theorem fallA_le : ∀ prev cur next voter follows : Bool, (!voter || cur) = true →
    -weightA prev cur next voter + (2 + 1) * bit follows ≤ 4 + (if follows then 3 else 0) := by
  decide

/-- B's coefficient on a fall at an end: its drift weight's magnitude, at most 2.

It adds `1 + 2` when an admission or displacement follows. -/
theorem fallB_le : ∀ other counted follows : Bool,
    -weightB other counted + (1 + 2) * bit follows ≤ 2 + (if follows then 3 else 0) := by
  decide

/-- Each per-end bound and each bridge bound is reached.

The rises: A credited before its last update, B credited while a counted quorum voter.

The falls are numeric witnesses: A in the previous and next cores only, B in its counted core.

Each fall has a following event.

Then one admission, and one credit. -/
theorem bounds_tight :
    weightA false false false false + 3 * bit true = 2 + 1 ∧
    weightB true false + 3 * bit true = 3 + 3 ∧
    -weightA true false true false + (2 + 1) * bit true = 4 + 3 ∧
    -weightB false true + (1 + 2) * bit true = 2 + 3 ∧
    setTerm 2 10 [7] = 2 * 3 ∧ creditTerm 3 10 [12] true = 3 * 2 := by
  decide

/-! ## The coefficient of end `c + e` at depth `d`

A crosses the ends `c` to `c + d - 3` and B the ends `c` to `c + d - 2`.

A's ledgered updates are at the ends `c` to `c + d - 4`; the last writes the call's current core.

So a credit at an update other than A's last can follow only the ends `c` to `c + d - 5`.

An admission or displacement on A can follow only the ends `c` to `c + d - 4`.

B's updates are at the ends `c` to `c + d - 3`, so an event can follow any end but its last. -/

/-- A's rise extra at its end `c + e`: 1 when a credit at an earlier-than-last update can follow. -/
def riseExtraA (d e : ℕ) : ℕ := if e + 5 ≤ d then 1 else 0

/-- B's rise extra at its end `c + e`: 3 when a credit can follow. -/
def riseExtraB (d e : ℕ) : ℕ := if e + 3 ≤ d then 3 else 0

/-- A's fall extra at its end `c + e`: `2 + 1` when an admission or displacement can follow.

A's last ledgered update is at the end `c + d - 4`, so the extra is 0 at `c + d - 3`. -/
def fallExtraA (d e : ℕ) : ℕ := if e + 4 ≤ d then 3 else 0

/-- B's fall extra at its end `c + e`: `1 + 2` when an admission or displacement can follow.

B's last update is at the end `c + d - 3`, so the extra is 0 at `c + d - 2`. -/
def fallExtraB (d e : ℕ) : ℕ := if e + 3 ≤ d then 3 else 0

/-- A's rise coefficient at end `c + e` is at most its drift weight 2 and `riseExtraA d e`. -/
theorem riseA_at (d e : ℕ) (prev cur next voter credited late : Bool)
    (inCur : (!voter || cur) = true) (gone : (!credited || (!cur && !next)) = true)
    (early : (!(credited && !late) || !prev) = true) (last : (!(credited && late) || prev) = true)
    (placed : (credited && !late) = true → e + 5 ≤ d) :
    weightA prev cur next voter + 3 * bit credited ≤ 2 + riseExtraA d e := by
  have bound := riseA_le prev cur next voter credited late inCur gone early last
  unfold riseExtraA
  cases h : (credited && !late)
  · simp only [h, Bool.false_eq_true, ↓reduceIte, add_zero] at bound
    split <;> push_cast <;> omega
  · simp only [h, ↓reduceIte] at bound
    simp only [placed h, ↓reduceIte, Nat.cast_one]
    exact bound

/-- B's rise coefficient at end `c + e` is at most its drift weight 3 and `riseExtraB d e`. -/
theorem riseB_at (d e : ℕ) (other counted credited : Bool)
    (placed : credited = true → e + 3 ≤ d) :
    weightB other counted + 3 * bit credited ≤ 3 + riseExtraB d e := by
  have bound := riseB_le other counted credited
  unfold riseExtraB
  cases credited
  · simp only [Bool.false_eq_true, ↓reduceIte] at bound
    split <;> push_cast <;> omega
  · simp only [↓reduceIte] at bound
    simp only [placed rfl, ↓reduceIte, Nat.cast_ofNat]
    exact bound

/-- A's fall coefficient at end `c + e` is at most its drift weight 4 and `fallExtraA d e`. -/
theorem fallA_at (d e : ℕ) (prev cur next voter follows : Bool)
    (inCur : (!voter || cur) = true) (placed : follows = true → e + 4 ≤ d) :
    -weightA prev cur next voter + (2 + 1) * bit follows ≤ 4 + fallExtraA d e := by
  have bound := fallA_le prev cur next voter follows inCur
  unfold fallExtraA
  cases follows
  · simp only [Bool.false_eq_true, ↓reduceIte] at bound
    split <;> push_cast <;> omega
  · simp only [↓reduceIte] at bound
    simp only [placed rfl, ↓reduceIte, Nat.cast_ofNat]
    exact bound

/-- B's fall coefficient at end `c + e` is at most its drift weight 2 and `fallExtraB d e`. -/
theorem fallB_at (d e : ℕ) (other counted follows : Bool)
    (placed : follows = true → e + 3 ≤ d) :
    -weightB other counted + (1 + 2) * bit follows ≤ 2 + fallExtraB d e := by
  have bound := fallB_le other counted follows
  unfold fallExtraB
  cases follows
  · simp only [Bool.false_eq_true, ↓reduceIte] at bound
    split <;> push_cast <;> omega
  · simp only [↓reduceIte] at bound
    simp only [placed rfl, ↓reduceIte, Nat.cast_ofNat]
    exact bound

-- A consolidation is processed at the same end on both branches.
--
-- So its target's rise weighs A's and B's rise coefficients at that end together.
/-- A rise that both branches take at one end weighs at most `3 + 6`, at every depth.

It is the deep coefficient of `pinConsolidationInflow` (pq-orbit-swarm task 350). -/
theorem riseShared_le (prev cur next voter creditedA late other counted creditedB : Bool)
    (inCur : (!voter || cur) = true) (gone : (!creditedA || (!cur && !next)) = true)
    (early : (!(creditedA && !late) || !prev) = true)
    (last : (!(creditedA && late) || prev) = true) :
    weightA prev cur next voter + 3 * bit creditedA +
      (weightB other counted + 3 * bit creditedB) ≤ 3 + 6 := by
  have a := riseA_le prev cur next voter creditedA late inCur gone early last
  have b := riseB_le other counted creditedB
  split at a <;> split at b <;> omega

/-! ## The extras at depth `d`

They sum the per-end extras of `riseA_at`, `riseB_at`, `fallA_at` and `fallB_at`.

The sums run over A's `d - 2` ends and B's `d - 1` ends. -/

/-- The count of ends below a bound, as a sum of indicators. -/
private theorem sum_lt (n k : ℕ) (le : k ≤ n) :
    ∑ e ∈ Finset.range n, (if e < k then 1 else 0) = k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    simp [this]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases small : k ≤ n
    · rw [ih k small]
      simp [show ¬ n < k by omega]
    · have eq : k = n + 1 := by omega
      subst eq
      have all : ∑ e ∈ Finset.range n, (if e < n + 1 then 1 else 0) = n := by
        rw [Finset.sum_congr rfl (g := fun _ => 1) (fun e mem => by
          simp only [Finset.mem_range] at mem
          simp [show e < n + 1 by omega])]
        simp
      rw [all]
      simp

/-- `m` times the count of ends below a bound. -/
private theorem sum_lt_mul (n k m : ℕ) (le : k ≤ n) :
    ∑ e ∈ Finset.range n, m * (if e < k then 1 else 0) = m * k := by
  rw [← Finset.mul_sum, sum_lt n k le]

/-- **The rises extra at depth `d`, for every `d ≥ 5`: `4 * d - 10`.**

It sums `riseExtraA` over A's `d - 2` ends and `riseExtraB` over B's `d - 1` ends. -/
theorem risesExtra_eq (d : ℕ) (deep : 5 ≤ d) :
    ∑ e ∈ Finset.range (d - 2), riseExtraA d e + ∑ e ∈ Finset.range (d - 1), riseExtraB d e =
      4 * d - 10 := by
  have a : ∑ e ∈ Finset.range (d - 2), riseExtraA d e = 1 * (d - 4) := by
    rw [Finset.sum_congr rfl (g := fun e => 1 * (if e < d - 4 then 1 else 0))
      (fun e _ => by unfold riseExtraA; split_ifs <;> omega)]
    exact sum_lt_mul _ _ _ (by omega)
  have b : ∑ e ∈ Finset.range (d - 1), riseExtraB d e = 3 * (d - 2) := by
    rw [Finset.sum_congr rfl (g := fun e => 3 * (if e < d - 2 then 1 else 0))
      (fun e _ => by unfold riseExtraB; split_ifs <;> omega)]
    exact sum_lt_mul _ _ _ (by omega)
  omega

/-- **The falls extra at depth `d`, for every `d ≥ 5`: `6 * d - 15`.**

It sums `fallExtraA` over A's `d - 2` ends and `fallExtraB` over B's `d - 1` ends.

`keyBridge_le`'s fall runs from the split to an event's input, so it holds only earlier falls.

No admission or displacement follows A's last end `c + d - 3` or B's last end `c + d - 2`.

So neither end's fall is in that fall, and each adds 0. -/
theorem fallsExtra_eq (d : ℕ) (deep : 5 ≤ d) :
    ∑ e ∈ Finset.range (d - 2), fallExtraA d e + ∑ e ∈ Finset.range (d - 1), fallExtraB d e =
      6 * d - 15 := by
  have a : ∑ e ∈ Finset.range (d - 2), fallExtraA d e = 3 * (d - 3) := by
    rw [Finset.sum_congr rfl (g := fun e => 3 * (if e < d - 3 then 1 else 0))
      (fun e _ => by unfold fallExtraA; split_ifs <;> omega)]
    exact sum_lt_mul _ _ _ (by omega)
  have b : ∑ e ∈ Finset.range (d - 1), fallExtraB d e = 3 * (d - 2) := by
    rw [Finset.sum_congr rfl (g := fun e => 3 * (if e < d - 2 then 1 else 0))
      (fun e _ => by unfold fallExtraB; split_ifs <;> omega)]
    exact sum_lt_mul _ _ _ (by omega)
  omega

/-! ## The uplift of one key at every depth

A key priced above its split balance adds its uplift to the drift and the bridge together.

The drift weighs it by `-weightA - weightB`; the bridge's sets price it once each.

It adds the admission and displacement weights of each set it is in, and removes the credits. -/

/-- The uplift coefficient of one key at any depth. -/
def uplift (prev cur next voter other counted admA dispA remA admB dispB remB : Bool) : ℤ :=
  -weightA prev cur next voter - weightB other counted +
    2 * bit admA + bit dispA - 3 * bit remA + bit admB + 2 * bit dispB - 3 * bit remB

/-- A due key's uplift weighs at most 12, and a cohort key's, outside A's next core, at most 11.

Neither bound depends on the depth: each set prices the key once. -/
theorem uplift_le : ∀ prev cur next voter other counted admA dispA remA admB dispB remB : Bool,
    (!voter || cur) = true → (!other || !voter) = true →
    uplift prev cur next voter other counted admA dispA remA admB dispB remB ≤ 12 ∧
      (next = false →
        uplift prev cur next voter other counted admA dispA remA admB dispB remB ≤ 11) := by
  decide

/-- Both uplift bounds are reached. -/
theorem uplift_tight :
    uplift true false true false false true true true false true true false = 12 ∧
    uplift true false false false false true true true false true true false = 11 := by
  decide

end EthLib.Consensus.Models.Network.PinDeepGeneric
