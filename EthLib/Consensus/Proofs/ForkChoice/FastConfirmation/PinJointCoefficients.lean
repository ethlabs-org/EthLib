module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBridgeBound

/-!
# Proofs: the per-key joint coefficients of the PQ pin's drift and ledger bridge

The pin's drift weighs each key's effective balance at the branch ends (pq-orbit-swarm task 319).

The ledger bridge prices the same key again at the inputs of the branch's core updates.

So one key's change at one epoch end can enter both, and its coefficients add.

This file bounds the sum per key and per epoch end, over every admissible core membership.

The split is in epoch `S`; at depth `d` the call is in `S + d − 2`.

The counted state is in the call's epoch or one epoch after it, as `BridgeFits` allows.

The depth sections take it one epoch after the call; the last section takes the call's epoch.

An update at the end of epoch `e` reads the core of `e + 1` and writes the core of `e + 2`.

Cores up to `S + 1` are shared; later cores belong to one branch.

At depth 4 branch A has one update, at the end of `S`.

Branch B has two, at the ends of `S` and `S + 1`.

At depth 3 only branch B has an update, at the end of `S`; at depth 2 neither branch has one.

The bounds are the per-end weights of the shared `pinCallAllowance` (tasks 324 and 331).

The tasks are those of pq-orbit-swarm.

They also give the coefficient of each class of the uplift.

The classes are the near-exit cohort, and the keys outside it with a partial due at `fin`.

The bounds are statements about membership bits, decided by enumeration.

Tying the bits to reached states is the producer's work (pq-orbit-swarm task 324).

That producer owes the admissibility constraints as membership facts of reached runs.

A voter is in the call's current core.

A counted quorum voter outside the call's voters is in B's counted current or previous core.

A key that left the candidates at an update is in its read core and in no later written core.

A cohort key is outside the core that A writes for the epoch after the call's.

The split is in the finalized state's epoch here.

A later split shortens both branches to the structure of a smaller depth.

Each bound below is no larger at a smaller depth, so the nominal depth's value holds.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.PinJoint

/-- A bit as an integer. -/
def bit (x : Bool) : ℤ := if x then 1 else 0

/-- The drift weight of a key on branch A, at the call's previous, current and next cores.

`voter` is the call's voter bit, inside the current core (task 319's `A = 3V − [cur] − T`). -/
def weightA (prev cur next voter : Bool) : ℤ :=
  3 * bit voter - bit cur - (3 * bit (prev && !cur) + 2 * bit (cur && !next) + bit (next && !cur))

/-- The drift weight of a key on branch B (task 319's `B = 3O − 2C`).

`other` is a counted quorum voter outside the call's voters.

`counted` is the counted current core. -/
def weightB (other counted : Bool) : ℤ := 3 * bit other - 2 * bit counted

/-- The bridge's coefficient on one update's input, for a key it admits, displaces or credits.

`kAdmit`, `kDisplace` and `kCredit` are the branch's weights in `pinLedgerBridge`. -/
def event (kAdmit kDisplace kCredit : ℤ) (read written left : Bool) : ℤ :=
  -kAdmit * bit (written && !read) - kDisplace * bit (read && !written && !left) +
    kCredit * bit (read && !written && left)

/-! ## Depth 4

The bits: `prev` the core of `S + 1`; `cur` and `next` A's cores of `S + 2` and `S + 3`.

`atB` and `counted` are B's cores of `S + 2` and `S + 3`.

`leftA`, `leftB` and `leftB'` mark a key that left the candidates at that update.

They are A's update, B's first and B's second. -/

/-- The admissible memberships at depth 4. -/
def admissible4 (prev cur next voter atB counted other leftA leftB leftB' : Bool) : Bool :=
  (!voter || cur) && (!other || (!voter && (counted || atB))) &&
    (!leftA || (prev && !cur && !next)) && (!leftB || (prev && !atB && !counted)) &&
    (!leftB' || (atB && !counted))

/-- The coefficient on A's change at the end of `S`: its drift weight and its one update. -/
def endA4 (prev cur next voter leftA : Bool) : ℤ :=
  weightA prev cur next voter + event 2 0 2 prev cur leftA

/-- The coefficient on B's change at the end of `S + 1`: its drift weight and its second update. -/
def endB4Second (atB counted other leftB' : Bool) : ℤ :=
  weightB other counted + event 1 2 3 atB counted leftB'

/-- The coefficient on B's change at the end of `S`: its drift weight and both of its updates. -/
def endB4First (prev atB counted other leftB leftB' : Bool) : ℤ :=
  endB4Second atB counted other leftB' + event 1 2 3 prev atB leftB

-- A rise costs at most `2 · gain` on A and `(3 + 3) · gain` on B.
--
-- A fall costs `(4 + 1) · loss` on A, and `(2 + 3)`, then `(2 + 1)`, on B.
--
-- The later ends keep the drift weights `[−4, 2]` and `[−2, 3]`.
/-- Depth 4: every end's coefficient is within shape (a)'s weights plus task 331's extras. -/
theorem ends_depth4 : ∀ prev cur next voter atB counted other leftA leftB leftB' : Bool,
    admissible4 prev cur next voter atB counted other leftA leftB leftB' = true →
    -(4 + 1) ≤ endA4 prev cur next voter leftA ∧ endA4 prev cur next voter leftA ≤ 2 ∧
    -4 ≤ weightA prev cur next voter ∧ weightA prev cur next voter ≤ 2 ∧
    -(2 + 3) ≤ endB4First prev atB counted other leftB leftB' ∧
    endB4First prev atB counted other leftB leftB' ≤ 3 + 3 ∧
    -(2 + 1) ≤ endB4Second atB counted other leftB' ∧
    endB4Second atB counted other leftB' ≤ 3 + 3 ∧
    -2 ≤ weightB other counted ∧ weightB other counted ≤ 3 := by
  decide

/-- Depth 4: each extra weight is reached by an admissible membership. -/
theorem ends_depth4_tight :
    -- Admitted on A, not a voter, outside the call's next core.
    admissible4 false true false false false false false false false false = true ∧
    endA4 false true false false false = -(4 + 1) ∧
    -- Displaced at B's first update and admitted again at its second.
    admissible4 true false false false false true false false false false = true ∧
    endB4First true false true false false false = -(2 + 3) ∧
    endB4Second false true false false = -(2 + 1) ∧
    -- Credited at B's second update while a counted quorum voter outside the call's voters.
    admissible4 true false false false true false true false false true = true ∧
    endB4First true true false true false true = 3 + 3 ∧
    endB4Second true false true true = 3 + 3 := by
  decide

/-! ## Depth 3

The bits: `prev` and `cur` the shared cores of `S` and `S + 1`, which is also B's previous core.

`next` and `counted` are A's and B's cores of `S + 2`.

`leftB` marks a key that left the candidates at B's one update. -/

/-- The admissible memberships at depth 3. -/
def admissible3 (cur voter counted other leftB : Bool) : Bool :=
  (!voter || cur) && (!other || (!voter && (counted || cur))) && (!leftB || (cur && !counted))

/-- The coefficient on B's change at the end of `S`: its drift weight and its one update. -/
def endB3 (cur counted other leftB : Bool) : ℤ :=
  weightB other counted + event 1 2 3 cur counted leftB

/-- Depth 3: B's first end is within `(3 + 3) · gain` and `(2 + 1) · loss`.

B's second end and A's end keep the drift weights; A has no update. -/
theorem ends_depth3 : ∀ prev cur next voter counted other leftB : Bool,
    admissible3 cur voter counted other leftB = true →
    -(2 + 1) ≤ endB3 cur counted other leftB ∧ endB3 cur counted other leftB ≤ 3 + 3 ∧
    -2 ≤ weightB other counted ∧ weightB other counted ≤ 3 ∧
    -4 ≤ weightA prev cur next voter ∧ weightA prev cur next voter ≤ 2 := by
  decide

/-- Depth 3: both extra weights are reached. -/
theorem ends_depth3_tight :
    admissible3 false false true false false = true ∧
    endB3 false true false false = -(2 + 1) ∧
    admissible3 true false false true true = true ∧
    endB3 true false true true = 3 + 3 := by
  decide

/-! ## The uplift classes

A key priced above its split balance by `u` adds `u` times this coefficient.

It adds it to the drift and the bridge together.

The drift weighs `u` by `−A − B`.

The bridge adds its admission and displacement weights, once per set.

It subtracts its credit weights. -/

/-- The uplift coefficient at depth 4. -/
def uplift4 (prev cur next voter atB counted other leftA leftB leftB' : Bool) : ℤ :=
  -weightA prev cur next voter - weightB other counted +
    2 * bit (cur && !prev) - 2 * bit (prev && !cur && leftA) +
    bit ((atB && !prev) || (counted && !atB)) +
    2 * bit ((prev && !atB && !leftB) || (atB && !counted && !leftB')) -
    3 * bit ((prev && !atB && leftB) || (atB && !counted && leftB'))

/-- The uplift coefficient at depth 3. -/
def uplift3 (prev cur next voter counted other leftB : Bool) : ℤ :=
  -weightA prev cur next voter - weightB other counted +
    bit (counted && !cur) + 2 * bit (cur && !counted && !leftB) - 3 * bit (cur && !counted && leftB)

/-- The uplift coefficient at depth 2, where B's counted core is the call's next core. -/
def uplift2 (prev cur next voter other : Bool) : ℤ :=
  -weightA prev cur next voter - weightB other next

-- A cohort key exits by the epoch after the call's.
--
-- So branch A writes no core of that epoch with it.
/-- The near-exit cohort's coefficient with the counted state after the call: 8, 6 and 3. -/
theorem cohort_coefficients :
    (∀ prev cur voter atB counted other leftA leftB leftB' : Bool,
      admissible4 prev cur false voter atB counted other leftA leftB leftB' = true →
      uplift4 prev cur false voter atB counted other leftA leftB leftB' ≤ 8) ∧
    (∀ prev cur voter counted other leftB : Bool,
      admissible3 cur voter counted other leftB = true →
      uplift3 prev cur false voter counted other leftB ≤ 6) ∧
    (∀ prev cur voter other : Bool, (!voter || cur) = true →
      (!other || (!voter && cur)) = true → uplift2 prev cur false voter other ≤ 3) := by
  decide

/-- The cohort's coefficients are reached. -/
theorem cohort_coefficients_tight :
    admissible4 false true false false false true false false false false = true ∧
    uplift4 false true false false false true false false false false = 8 ∧
    admissible3 false false true false false = true ∧
    uplift3 true false false false true false false = 6 ∧
    uplift2 true false false false false = 3 := by
  decide

-- A key outside the cohort may stay in every core, so no membership is excluded.
/-- The coefficient of the keys with a partial due at `fin`, counted state after the call: 9, 7, 6.
-/
theorem due_coefficients :
    (∀ prev cur next voter atB counted other leftA leftB leftB' : Bool,
      admissible4 prev cur next voter atB counted other leftA leftB leftB' = true →
      uplift4 prev cur next voter atB counted other leftA leftB leftB' ≤ 9) ∧
    (∀ prev cur next voter counted other leftB : Bool,
      admissible3 cur voter counted other leftB = true →
      uplift3 prev cur next voter counted other leftB ≤ 7) ∧
    (∀ prev cur next voter other : Bool, (!voter || cur) = true →
      (!other || (!voter && (next || cur))) = true → uplift2 prev cur next voter other ≤ 6) := by
  decide

/-- The due class's coefficients are reached. -/
theorem due_coefficients_tight :
    admissible4 true false true false false true false false false false = true ∧
    uplift4 true false true false false true false false false false = 9 ∧
    admissible3 false false true false false = true ∧
    uplift3 true false true false true false false = 7 ∧
    uplift2 true false true false false = 6 := by
  decide

/-! ## The counted state in the call's epoch

Then branch B crosses as many ends as branch A.

B's counted current core is then its core of the call's epoch.

At depth 4 B's one update reads `prev`, the core of `S + 1`.

It writes `counted`, B's core of `S + 2`.

At depths 3 and 2 neither branch has an update, and B's counted core is the call's current core.

Over both readings the coefficient by depth is: cohort 8, 6 and 5; due class 9, 7 and 6. -/

/-- The admissible memberships at depth 4 with the counted state in the call's epoch. -/
def admissibleSame4 (prev cur next voter counted other leftA leftB : Bool) : Bool :=
  (!voter || cur) && (!other || (!voter && (counted || prev))) &&
    (!leftA || (prev && !cur && !next)) && (!leftB || (prev && !counted))

/-- The uplift coefficient at depth 4 with the counted state in the call's epoch. -/
def upliftSame4 (prev cur next voter counted other leftA leftB : Bool) : ℤ :=
  -weightA prev cur next voter - weightB other counted +
    2 * bit (cur && !prev) - 2 * bit (prev && !cur && leftA) + bit (counted && !prev) +
    2 * bit (prev && !counted && !leftB) - 3 * bit (prev && !counted && leftB)

/-- The uplift coefficient at depths 3 and 2 with the counted state in the call's epoch. -/
def upliftSame (prev cur next voter other : Bool) : ℤ :=
  -weightA prev cur next voter - weightB other cur

/-- The counted state in the call's epoch: B's end before its update, and both uplift classes.

The end is within `(3 + 3) · gain` and `(2 + 1) · loss`.

The classes are within 8 at depth 4 and 5 below. -/
theorem coefficients_same :
    (∀ prev cur next voter counted other leftA leftB : Bool,
      admissibleSame4 prev cur next voter counted other leftA leftB = true →
      -(2 + 1) ≤ endB3 prev counted other leftB ∧ endB3 prev counted other leftB ≤ 3 + 3 ∧
      upliftSame4 prev cur next voter counted other leftA leftB ≤ 8) ∧
    (∀ prev cur next voter other : Bool, (!voter || cur) = true →
      (!other || (!voter && (cur || prev))) = true → upliftSame prev cur next voter other ≤ 5) := by
  decide

/-- The cohort at depth 2 reaches 5 with the counted state in the call's epoch, above its 3. -/
theorem coefficients_same_tight :
    admissibleSame4 false true false false true false false false = true ∧
    upliftSame4 false true false false true false false false = 8 ∧
    -- A cohort key in the call's current core, outside its next core, not a voter.
    upliftSame false true false false false = 5 := by
  decide

end EthLib.Consensus.Models.Network.PinJoint

namespace EthLib.Consensus.Models.Network.PinBridge

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The timing guard: within depth 4 a branch ends at most three epochs after the split. -/
theorem short_of_depth {fin split pulled last : BeaconState preset fork}
    (toSplit : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (depth : pinDepth pulled fin ≤ 4)
    (ends : (getCurrentEpoch last).toNat ≤ (getCurrentEpoch pulled).toNat + 1) :
    (getCurrentEpoch last).toNat ≤ (getCurrentEpoch split).toNat + 3 := by
  have before := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toSplit.chainSteps)
  dsimp only at before
  unfold pinDepth at depth
  omega

end EthLib.Consensus.Models.Network.PinBridge
