module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJointCoefficients

/-!
# Proofs: the PQ pin past depth 4, on membership bits

Two finite separators show that the depth 4 laws do not extend to depth 5 (pq-orbit-swarm task 198).

The first: the counted branch keeps a split member that the call's branch displaced early.

No set that the landed laws name pays for it.

The second: a slashed credit comes from a core that only an intermediate state of the branch holds.

This file checks, by `decide`, that the deep laws handle both.

The call's branch also pays its removals once (`PinPq.turnover_le_ledgers_deep`).

Credits take their support from the states of the run (`PinRunCreditsClassified`).

It then checks the deep allowance's coefficients at depth 5 over every admissible membership.

An update at the end of epoch `e` reads the core of `e + 1` and writes the core of `e + 2`.

The split is in epoch `c`; at depth 5 the call is in `c + 3` and the counted state in `c + 4`.

The deep ledger's weights for admit, displace and credit are `2, 1, 3` on the call's branch A.

On the counted branch B they are `1, 2, 3`, as at depth 4.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.PinDeep

open PinJoint

/-! ## Separator 1: B keeps `0`, which A displaced before the call's previous core

`K`, the split's next core, is `{0, 2}`. A writes `{1, 2}` from `c + 2` on; B keeps `{0, 2}`.

The call and the counted state are both in `c + 3`. -/

/-- The split's next core. -/
def sepK : Finset ℕ := {0, 2}
/-- A's cores of `c + 2`, `c + 3` and `c + 4`. -/
def sepA2 : Finset ℕ := {1, 2}
/-- A's core of `c + 3`, the call's current core. -/
def sepA3 : Finset ℕ := {1, 2}
/-- A's core of `c + 4`, the call's next core. -/
def sepA4 : Finset ℕ := {1, 2}
/-- B's core of `c + 2`, the counted previous core. -/
def sepB2 : Finset ℕ := {0, 2}
/-- B's core of `c + 3`, the counted current core. -/
def sepB3 : Finset ℕ := {0, 2}
/-- A's admissions: each written core outside the core read before it. -/
def sepAdmA : Finset ℕ := (sepA2 \ sepK) ∪ (sepA3 \ sepA2)
/-- A's removals: each read core outside the core written after it. -/
def sepRemA : Finset ℕ := (sepK \ sepA2) ∪ (sepA2 \ sepA3)
/-- B's admissions. -/
def sepAdmB : Finset ℕ := (sepB2 \ sepK) ∪ (sepB3 \ sepB2)
/-- B's removals. -/
def sepRemB : Finset ℕ := (sepK \ sepB2) ∪ (sepB2 \ sepB3)

/-- The ledger facts that the membership laws read hold on these cores. -/
theorem separator1_ledger :
    (∀ v ∈ sepA3, v ∈ sepK ∨ v ∈ sepAdmA) ∧ (∀ v ∈ sepB3, v ∈ sepK ∨ v ∈ sepAdmB) ∧
    (∀ v ∈ sepK, v ∉ sepA3 → v ∈ sepRemA) ∧ (∀ v ∈ sepK, v ∉ sepB3 → v ∈ sepRemB) ∧
    (∀ v ∈ sepB2, v ∉ sepB3 → v ∈ sepRemB) := by
  decide

/-- The landed first membership conclusion fails: `0` is counted on B and in no set it names. -/
theorem separator1_landed_fails :
    ¬ ∀ v ∈ sepB3, v ∉ sepA3 → v ∈ sepAdmB ∨ v ∈ sepA4 \ sepA3 ∨ v ∈ sepA2 \ sepA3 := by
  decide

/-- With A's removals, the three deep membership conclusions hold. -/
theorem separator1_deep_holds :
    (∀ v ∈ sepB3, v ∉ sepA3 →
      v ∈ sepAdmB ∨ v ∈ sepRemA ∨ v ∈ sepA4 \ sepA3 ∨ v ∈ sepA2 \ sepA3) ∧
    (∀ v ∈ sepA3, v ∉ sepB3 → v ∈ sepAdmA ∨ v ∈ sepRemB ∨ v ∈ sepA3 \ sepA4) ∧
    (∀ v ∈ sepB2, v ∉ sepB3 ∧ v ∉ sepA3 →
      (v ∈ sepAdmB ∧ v ∈ sepRemB) ∨ (v ∈ sepRemA ∧ v ∈ sepRemB) ∨ v ∈ sepA2 \ sepA3) :=
  ⟨by decide, by decide, by decide⟩

/-! ## Separator 2: a slashed credit read only in an intermediate core

`3` is in no core of the split (`c − 1 … c + 1`) and in no core of the counted state at `c + 4`.

B admits it to the core of `c + 2`, which B's state in `c + 1` holds as its next core.

It is slashed before the update at the end of `c + 1`, which credits it. -/

/-- The cores the split holds. -/
def sepSplitHeld : Finset ℕ := {0, 2, 5}
/-- The cores the counted state at `c + 4` holds. -/
def sepLastHeld : Finset ℕ := {0, 2, 6}
/-- The cores B's state in `c + 1` holds. -/
def sepMidHeld : Finset ℕ := {0, 2, 3, 5}
/-- The credit of the update at the end of `c + 1`. -/
def sepCredited : Finset ℕ := {3}
/-- The validators slashed at the counted state. -/
def sepSlashed : Finset ℕ := {3}

/-- Support at the branch's two ends classifies the credit neither as departed nor as slashed.

A departure is unslashed at the last state; a slashed removal is held at one of the two ends. -/
theorem separator2_landed_fails :
    ¬ ∃ departed slashedOut : Finset ℕ,
      (∀ v ∈ sepCredited, v ∈ departed ∨ v ∈ slashedOut) ∧
      (∀ v ∈ departed, v ∈ sepSplitHeld ∪ sepLastHeld ∧ v ∉ sepSlashed) ∧
      ∀ v ∈ slashedOut, v ∈ sepSplitHeld ∪ sepLastHeld ∧ v ∈ sepSlashed := by
  rintro ⟨dep, out, cover, depOk, support⟩
  rcases cover 3 (by decide) with h | h
  · exact (depOk 3 h).2 (by decide)
  · have held := (support 3 h).1
    revert held
    decide

/-- Support along the run classifies the credit as a slashed removal. -/
theorem separator2_deep_holds :
    ∃ slashedOut : Finset ℕ, (∀ v ∈ sepCredited, v ∈ slashedOut) ∧
      ∀ v ∈ slashedOut, v ∈ sepSplitHeld ∪ sepMidHeld ∪ sepLastHeld ∧ v ∈ sepSlashed :=
  ⟨{3}, by decide, by decide⟩

/-! ## Every core pattern of one validator at depth 5

`k` is the split's next core; `aT` and `bT` are A's and B's cores of `c + T`. -/

/-- The three deep membership conclusions for one validator, at depth 5. -/
def member5 (k a2 a3 a4 b2 b3 b4 : Bool) : Bool :=
  let admA := (a2 && !k) || (a3 && !a2)
  let remA := (k && !a2) || (a2 && !a3)
  let admB := (b2 && !k) || (b3 && !b2) || (b4 && !b3)
  let remB := (k && !b2) || (b2 && !b3) || (b3 && !b4)
  (!(b4 && !a3) || admB || remA || (a4 && !a3) || (a2 && !a3)) &&
  (!(a3 && !b4) || admA || remB || (a3 && !a4)) &&
  (!(b3 && !b4 && !a3) || (admB && remB) || (remA && remB) || (a2 && !a3))

/-- The landed first membership conclusion for one validator, at depth 5. -/
def landed5 (k a2 a3 a4 b2 b3 b4 : Bool) : Bool :=
  let admB := (b2 && !k) || (b3 && !b2) || (b4 && !b3)
  !(b4 && !a3) || admB || (a4 && !a3) || (a2 && !a3)

/-- The deep conclusions hold on every core pattern of one validator at depth 5. -/
theorem member5_all : ∀ k a2 a3 a4 b2 b3 b4 : Bool, member5 k a2 a3 a4 b2 b3 b4 = true := by
  decide

/-- The landed conclusion fails on separator 1's pattern. -/
theorem landed5_fails : landed5 true false false false true true true = false := by
  decide

/-- The deep membership conclusions at depth 5 with the counted state in the call's epoch.

The counted state is then in `c + 3`, so B's current core is `b3` and its previous core `b2`. -/
def memberSame5 (k a2 a3 a4 b2 b3 : Bool) : Bool :=
  let admA := (a2 && !k) || (a3 && !a2)
  let remA := (k && !a2) || (a2 && !a3)
  let admB := (b2 && !k) || (b3 && !b2)
  let remB := (k && !b2) || (b2 && !b3)
  (!(b3 && !a3) || admB || remA || (a4 && !a3) || (a2 && !a3)) &&
  (!(a3 && !b3) || admA || remB || (a3 && !a4)) &&
  (!(b2 && !b3 && !a3) || (admB && remB) || (remA && remB) || (a2 && !a3))

/-- The deep conclusions hold on every core pattern with the counted state in the call's epoch. -/
theorem memberSame5_all : ∀ k a2 a3 a4 b2 b3 : Bool, memberSame5 k a2 a3 a4 b2 b3 = true := by
  decide

/-! ## The charge per validator -/

/-- The weight of one validator in the regions of the core change. -/
def region (curC prevC curP : Bool) : ℕ :=
  (if curC && !curP then 1 else 0) + 2 * (if curP && !curC then 1 else 0) +
    3 * (if prevC && !curC && !curP then 1 else 0)

/-- The deep charge of one validator: the ledgers' sets and the call's turnover. -/
def charge (admA admB remA remB t1 t2 t3 : Bool) : ℕ :=
  (if admB then 1 else 0) + 2 * (if admA then 1 else 0) + 2 * (if remB then 1 else 0) +
    (if remA then 1 else 0) +
    (3 * (if t3 then 1 else 0) + 2 * (if t2 then 1 else 0) + (if t1 then 1 else 0))

/-- Under the deep membership conclusions the charge covers every region. -/
theorem regions_deep : ∀ curC prevC curP admA admB remA remB t1 t2 t3 : Bool,
    (curC && !curP → admB || remA || t1 || t3) →
    (curP && !curC → admA || remB || t2) →
    (prevC && !curC && !curP → (admB && remB) || (remA && remB) || t3) →
    region curC prevC curP ≤ charge admA admB remA remB t1 t2 t3 := by
  decide

/-- Without A's removals separator 1's validator pays nothing for its weight. -/
theorem regions_landed_misses :
    region true false false = 1 ∧ charge false false false false false false false = 0 := by
  decide

/-! ## The deep allowance's coefficients at depth 5

A crosses the ends of `c`, `c + 1` and `c + 2`; its updates write `c + 2` and `c + 3`.

Its update at the end of `c + 2` writes the call's next core, outside its ledger.

B crosses the ends of `c` to `c + 3`; its three updates write `c + 2` to `c + 4`.

`lA1`, `lA2` and `lB1` to `lB3` mark a key that left the candidates at that update. -/

/-- The admissible memberships on branch A at depth 5. -/
def admissibleA5 (k a2 a3 a4 voter lA1 lA2 : Bool) : Bool :=
  (!voter || a3) && (!lA1 || (k && !a2 && !a3 && !a4)) && (!lA2 || (a2 && !a3 && !a4))

/-- The admissible memberships on branch B at depth 5. -/
def admissibleB5 (k b2 b3 b4 other lB1 lB2 lB3 : Bool) : Bool :=
  (!other || (b4 || b3)) && (!lB1 || (k && !b2 && !b3 && !b4)) &&
    (!lB2 || (b2 && !b3 && !b4)) && (!lB3 || (b3 && !b4))

/-- An event of A's ledger: admit, displace and credit at `2, 1, 3`. -/
def eventA (read written left : Bool) : ℤ := event 2 1 3 read written left

/-- An event of B's ledger: admit, displace and credit at `1, 2, 3`. -/
def eventB (read written left : Bool) : ℤ := event 1 2 3 read written left

/-- The per-end bounds on A at depth 5: `[−(4+3), 2+1]`, `[−(4+1), 2]` and `[−4, 2]`. -/
theorem endsA_depth5 : ∀ k a2 a3 a4 voter lA1 lA2 : Bool,
    admissibleA5 k a2 a3 a4 voter lA1 lA2 = true →
    let w := weightA a2 a3 a4 voter
    let e1 := eventA k a2 lA1
    let e2 := eventA a2 a3 lA2
    (-(4 + 3) ≤ w + e1 + e2 ∧ w + e1 + e2 ≤ 2 + 1) ∧ (-(4 + 1) ≤ w + e2 ∧ w + e2 ≤ 2) ∧
      (-4 ≤ w ∧ w ≤ 2) := by
  decide

/-- The per-end bounds on B at depth 5, from its first end to its last.

They are `[−(2+4), 3+3]`, `[−(2+3), 3+3]`, `[−(2+1), 3+3]` and `[−2, 3]`. -/
theorem endsB_depth5 : ∀ k b2 b3 b4 other lB1 lB2 lB3 : Bool,
    admissibleB5 k b2 b3 b4 other lB1 lB2 lB3 = true →
    let w := weightB other b4
    let e1 := eventB k b2 lB1
    let e2 := eventB b2 b3 lB2
    let e3 := eventB b3 b4 lB3
    (-(2 + 4) ≤ w + e1 + e2 + e3 ∧ w + e1 + e2 + e3 ≤ 3 + 3) ∧
      (-(2 + 3) ≤ w + e2 + e3 ∧ w + e2 + e3 ≤ 3 + 3) ∧
      (-(2 + 1) ≤ w + e3 ∧ w + e3 ≤ 3 + 3) ∧ (-2 ≤ w ∧ w ≤ 3) := by
  decide

/-- The extras over shape (a) at depth 5: falls `3 + 1 + 4 + 3 + 1`, rises `1 + 3 + 3 + 3`.

They are `pinDeepFalls 5` and `4 * 5 - 10`, and `pinDeepEnds 5 = 14` end reserves pay them. -/
theorem extras_depth5 :
    pinDeepFalls 5 = 3 + 1 + 4 + 3 + 1 ∧ 4 * 5 - 10 = 1 + 3 + 3 + 3 ∧ pinDeepEnds 5 = 14 ∧
      -- `28 * gain + 32 * loss ≤ 14 * (2 * gain + 3 * loss)`.
      --
      -- Shape (a) is `(5 - 2) * (2, 4) + (5 - 1) * (3, 2)`; the extras add to it.
      (5 - 2) * 2 + (5 - 1) * 3 + (4 * 5 - 10) ≤ 14 * 2 ∧
      (5 - 2) * 4 + (5 - 1) * 2 + pinDeepFalls 5 ≤ 14 * 3 := by
  decide

/-- A's coefficients at its ends of `c`, `c + 1` and `c + 2`. -/
def endsA5 (k a2 a3 a4 voter lA1 lA2 : Bool) : List ℤ :=
  let w := weightA a2 a3 a4 voter
  [w + eventA k a2 lA1 + eventA a2 a3 lA2, w + eventA a2 a3 lA2, w]

/-- B's coefficients at its ends of `c` to `c + 3`. -/
def endsB5 (k b2 b3 b4 other lB1 lB2 lB3 : Bool) : List ℤ :=
  let w := weightB other b4
  [w + eventB k b2 lB1 + eventB b2 b3 lB2 + eventB b3 b4 lB3,
    w + eventB b2 b3 lB2 + eventB b3 b4 lB3, w + eventB b3 b4 lB3, w]

/-- Every bound of `endsA_depth5` and `endsB_depth5` beyond shape (a)'s weights is reached. -/
theorem ends_depth5_tight :
    -- A's first end falls by `4 + 3`: admitted by its first update, displaced by its second.
    admissibleA5 false true false true false false false = true ∧
    (endsA5 false true false true false false false)[0]! = -(4 + 3) ∧
    -- A's first end rises by `2 + 1`: credited at its first update.
    admissibleA5 true false false false false true false = true ∧
    (endsA5 true false false false false true false)[0]! = 2 + 1 ∧
    -- A's second end falls by `4 + 1`: admitted by its second update, outside its next core.
    admissibleA5 false false true false false false false = true ∧
    (endsA5 false false true false false false false)[1]! = -(4 + 1) ∧
    -- B's first three ends fall by `2 + 4`, `2 + 3` and `2 + 1`.
    admissibleB5 false true false true false false false false = true ∧
    (endsB5 false true false true false false false false)[0]! = -(2 + 4) ∧
    (endsB5 false true false true false false false false)[1]! = -(2 + 3) ∧
    admissibleB5 false false false true false false false false = true ∧
    (endsB5 false false false true false false false false)[2]! = -(2 + 1) ∧
    -- B's first three ends rise by `3 + 3`: credited while a counted quorum voter.
    admissibleB5 true true true false true false false true = true ∧
    (endsB5 true true true false true false false true)[0]! = 3 + 3 ∧
    admissibleB5 false true true false true false false true = true ∧
    (endsB5 false true true false true false false true)[1]! = 3 + 3 ∧
    admissibleB5 false false true false true false false true = true ∧
    (endsB5 false false true false true false false true)[2]! = 3 + 3 := by
  decide

/-- The extras are the per-end excess of these bounds over shape (a)'s `[−4, 2]` and `[−2, 3]`.

Falls: `3 + 1 + 0` on A and `4 + 3 + 1 + 0` on B; rises: `1 + 0 + 0` on A, `3 + 3 + 3 + 0` on B. -/
theorem extras_of_ends_depth5 :
    pinDeepFalls 5 = ((7 - 4) + (5 - 4) + (4 - 4)) + ((6 - 2) + (5 - 2) + (3 - 2) + (2 - 2)) ∧
      4 * 5 - 10 = ((3 - 2) + (2 - 2) + (2 - 2)) + ((6 - 3) + (6 - 3) + (6 - 3) + (3 - 3)) := by
  decide

/-- The bridge's events of one key at depth 5: at most `3` on A and `5` on B, `8` in all.

Each admission and displacement prices the key at its update; a payment lowers all of them. -/
theorem bridge_depth5 :
    (∀ k a2 a3 : Bool,
      2 * (if a2 && !k then 1 else 0) + (if k && !a2 then 1 else 0) +
        2 * (if a3 && !a2 then 1 else 0) + (if a2 && !a3 then 1 else 0) ≤ 3) ∧
    (∀ k b2 b3 b4 : Bool,
      (if b2 && !k then 1 else 0) + 2 * (if k && !b2 then 1 else 0) +
        (if b3 && !b2 then 1 else 0) + 2 * (if b2 && !b3 then 1 else 0) +
        (if b4 && !b3 then 1 else 0) + 2 * (if b3 && !b4 then 1 else 0) ≤ 5) ∧
    (2 * 0 + 1 + 2 * 1 + 0 = 3) ∧ (0 + 2 * 1 + 1 + 0 + 0 + 2 * 1 = 5) := by
  decide

/-- The uplift coefficient at depth 5: the drift weights and the bridge's set terms. -/
def uplift5 (k a2 a3 a4 voter lA1 lA2 b2 b3 b4 other lB1 lB2 lB3 : Bool) : ℤ :=
  -weightA a2 a3 a4 voter - weightB other b4 +
    2 * bit ((a2 && !k) || (a3 && !a2)) +
    bit ((k && !a2 && !lA1) || (a2 && !a3 && !lA2)) -
    3 * bit ((k && !a2 && lA1) || (a2 && !a3 && lA2)) +
    bit ((b2 && !k) || (b3 && !b2) || (b4 && !b3)) +
    2 * bit ((k && !b2 && !lB1) || (b2 && !b3 && !lB2) || (b3 && !b4 && !lB3)) -
    3 * bit ((k && !b2 && lB1) || (b2 && !b3 && lB2) || (b3 && !b4 && lB3))

/-- A cohort key exits by the epoch after the call's, so A's next core lacks it: coefficient 11. -/
theorem cohort_depth5 : ∀ k a2 a3 voter lA1 lA2 b2 b3 b4 other lB1 lB2 lB3 : Bool,
    admissibleA5 k a2 a3 false voter lA1 lA2 = true →
    admissibleB5 k b2 b3 b4 other lB1 lB2 lB3 = true → (!other || !voter) = true →
    uplift5 k a2 a3 false voter lA1 lA2 b2 b3 b4 other lB1 lB2 lB3 ≤ 11 := by
  decide

/-- The cohort's coefficient is reached. -/
theorem cohort_depth5_tight :
    admissibleA5 false true false false false false false = true ∧
    admissibleB5 false true false true false false false false = true ∧
    uplift5 false true false false false false false true false true false false false false =
      11 := by
  decide

/-! ## The counted state in the call's epoch at depth 5

B is then in `c + 3`, and crosses the ends of `c` to `c + 2`.

Its two updates write `c + 2` and `c + 3`, and its counted core is `b3`. -/

/-- The admissible memberships on branch B with the counted state in the call's epoch. -/
def admissibleSame5 (k b2 b3 other lB1 lB2 : Bool) : Bool :=
  (!other || (b3 || b2)) && (!lB1 || (k && !b2 && !b3)) && (!lB2 || (b2 && !b3))

/-- The uplift coefficient at depth 5 with the counted state in the call's epoch. -/
def upliftSame5 (k a2 a3 a4 voter lA1 lA2 b2 b3 other lB1 lB2 : Bool) : ℤ :=
  -weightA a2 a3 a4 voter - weightB other b3 +
    2 * bit ((a2 && !k) || (a3 && !a2)) +
    bit ((k && !a2 && !lA1) || (a2 && !a3 && !lA2)) -
    3 * bit ((k && !a2 && lA1) || (a2 && !a3 && lA2)) +
    bit ((b2 && !k) || (b3 && !b2)) +
    2 * bit ((k && !b2 && !lB1) || (b2 && !b3 && !lB2)) -
    3 * bit ((k && !b2 && lB1) || (b2 && !b3 && lB2))

/-- With the counted state in the call's epoch, B's ends are inside the later reading's bounds.

They are `[−(2+3), 3+3]`, `[−(2+1), 3+3]` and `[−2, 3]`.

The uplift of a cohort key and of any other key is at most 11, inside the later reading's. -/
theorem coefficients_same5 :
    (∀ k b2 b3 other lB1 lB2 : Bool, admissibleSame5 k b2 b3 other lB1 lB2 = true →
      let w := weightB other b3
      let e1 := eventB k b2 lB1
      let e2 := eventB b2 b3 lB2
      (-(2 + 3) ≤ w + e1 + e2 ∧ w + e1 + e2 ≤ 3 + 3) ∧
        (-(2 + 1) ≤ w + e2 ∧ w + e2 ≤ 3 + 3) ∧ (-2 ≤ w ∧ w ≤ 3)) ∧
    (∀ k a2 a3 a4 voter lA1 lA2 b2 b3 other lB1 lB2 : Bool,
      admissibleA5 k a2 a3 a4 voter lA1 lA2 = true →
      admissibleSame5 k b2 b3 other lB1 lB2 = true → (!other || !voter) = true →
      upliftSame5 k a2 a3 a4 voter lA1 lA2 b2 b3 other lB1 lB2 ≤ 11) := by
  decide

end EthLib.Consensus.Models.Network.PinDeep
