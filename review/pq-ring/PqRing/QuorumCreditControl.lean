import EthLib.Consensus.Proofs.Models.Stake

/-!
# Controls for the quorum credit of pq-orbit-swarm task 479

`Models.stake_le_accountable_add_change_credited` credits each quorum's voters for their falls.

A non-accountable voter takes three times its fall, and an accountable voter once.

- `uniform_fall`: every key falls by one third on each branch, and each quorum holds two thirds.
  This abstract stake control charges no loss to accountable keys.
  In it the drift on each branch is positive, the credited drift is zero, and the bound is equal.
  At the state level the same fall leaves a credited drift of 20.
  There `stateDrift` also charges the unslashed accountable key 1: it is 60, and the credit 40.
- `quorum_tight`: voters keep their weight, non-voters fall by half, each quorum is two thirds.
  The non-voters' stake `N` and the reference stake `C` then meet `N·(3 − 2ℓ) = C`.
  `Models.three_mul_nonvoters_le` holds with equality there.
- `credit_four_fails`: credit 4 on a non-accountable voter exceeds the right side.
- `credit_two_both_fails`: credit 2 on an accountable voter of both quorums exceeds it.
- `formB_tight`, a stake-model control at `quorum_tight`'s figures and ℓ = 1/2.
  Its drift, quorum and safety premises and its conclusion are equalities there.
  The rate guard is strict, `2 < 6`, so it shows tightness at ℓ = 1/2, not at the guard's bound.
-/

namespace EthLib.Consensus.QuorumCreditControl

open Models

/-- A weight read from a list, zero past its end. -/
def weights (values : List ℕ) (k : ℕ) : ℕ := values.getD k 0

/-- The drift of one branch: twice the loss, the gain, twice the stake outside the active set. -/
def drift (reference accountable s active : Finset ℕ) (old w : ℕ → ℕ) : ℕ :=
  2 * (∑ k ∈ reference \ accountable, (old k - supported s w k)) +
    (∑ k ∈ s, (w k - supported reference old k)) + 2 * stake w (s \ active)

/-- The credit of a branch's quorum `q`: `c` per non-accountable voter, `a` per accountable one. -/
def credit (c a : ℕ) (reference accountable q : Finset ℕ) (old w : ℕ → ℕ) : ℕ :=
  c * (∑ k ∈ (reference ∩ q) \ accountable, (old k - w k)) +
    a * ∑ k ∈ reference ∩ q ∩ accountable, (old k - w k)

/-- Every key falls from 30 to 20 on both branches.

The quorums `{0, 1}` and `{1, 2}` share the accountable key 1. -/
theorem uniform_fall :
    let reference : Finset ℕ := {0, 1, 2}
    let accountable : Finset ℕ := {1}
    let old := weights [30, 30, 30]
    let w := weights [20, 20, 20]
    -- Each quorum holds exactly two thirds of its branch.
    2 * stake w reference = 3 * stake w {0, 1} ∧ 2 * stake w reference = 3 * stake w {1, 2} ∧
    -- The drift is positive on each branch.
    drift reference accountable reference reference old w = 40 ∧
    -- In this control the credit takes it to zero on each branch.
    credit 3 1 reference accountable {0, 1} old w = 40 ∧
    credit 3 1 reference accountable {1, 2} old w = 40 ∧
    -- The credited bound holds with equality.
    stake old reference + credit 3 1 reference accountable {0, 1} old w +
        credit 3 1 reference accountable {1, 2} old w =
      3 * stake old (reference ∩ accountable) +
        drift reference accountable reference reference old w +
        drift reference accountable reference reference old w := by
  decide

/-- Voter 0 keeps 30, non-voter 1 falls from 30 to 15 (ℓ = 1/2), and `{0}` is two thirds.

Then `N·(3·2 − 2·1) = 2·C`, with `N = 30` and `C = 60`. -/
theorem quorum_tight :
    let reference : Finset ℕ := {0, 1}
    let old := weights [30, 30]
    let w := weights [30, 15]
    2 * stake w reference = 3 * stake w {0} ∧
    stake old (reference \ {0}) * (3 * 2 - 2 * 1) = 2 * stake old reference ∧
    -- `three_mul_nonvoters_le` holds with equality: 3·30 = 60 + 2·15 + 0 + 0.
    3 * stake old ((reference ∩ reference) \ {0}) =
      stake old reference + 2 * (∑ k ∈ (reference ∩ reference) \ {0}, (old k - w k)) +
        (∑ k ∈ ({0} : Finset ℕ) ∩ reference, (w k - supported reference old k)) +
        3 * stake w (({0} : Finset ℕ) \ reference) := by
  decide

/-- Credit 4 on a non-accountable voter is unsound.

The quorums `{1}` and `{0, 2}` meet the lemma's premises, and the left side exceeds the right. -/
theorem credit_four_fails :
    let reference : Finset ℕ := {0}
    let accountable : Finset ℕ := ∅
    let all : Finset ℕ := {0, 1, 2}
    let old := weights [4, 0, 0]
    let w₁ := weights [2, 4, 0]
    let w₂ := weights [0, 0, 2]
    2 * stake w₁ all ≤ 3 * stake w₁ {1} ∧ 2 * stake w₂ all ≤ 3 * stake w₂ {0, 2} ∧
    stake old reference + credit 4 1 reference accountable {1} old w₁ +
        credit 4 1 reference accountable {0, 2} old w₂ >
      3 * stake old (reference ∩ accountable) + drift reference accountable all all old w₁ +
        drift reference accountable all all old w₂ := by
  decide

/-- Credit 2 on an accountable voter of both quorums is unsound: key 0 is in `{0}` and `{0, 1}`. -/
theorem credit_two_both_fails :
    let reference : Finset ℕ := {0}
    let accountable : Finset ℕ := {0}
    let all : Finset ℕ := {0, 1, 2}
    let old := weights [4, 0, 0]
    let w₁ := weights [2, 0, 0]
    let w₂ := weights [0, 2, 0]
    2 * stake w₁ all ≤ 3 * stake w₁ {0} ∧ 2 * stake w₂ all ≤ 3 * stake w₂ {0, 1} ∧
    stake old reference + credit 3 2 reference accountable {0} old w₁ +
        credit 3 2 reference accountable {0, 1} old w₂ >
      3 * stake old (reference ∩ accountable) + drift reference accountable all all old w₁ +
        drift reference accountable all all old w₂ := by
  decide

/-- **A stake-model control: form B's arithmetic step is tight at ℓ = 1/2.**

It reads `quorum_tight`'s figures: `C = 60` and the non-voter's stake `N = 30` falls by half.

The rate is `a / d = 1 / 2`, no key is accountable, and nothing is left over (`R = G = 0`).

The quorum step, accountable safety at `D = 30`, the drift step and the conclusion are equal.

The rate guard `2a ≤ 3d` is strict here, `2 < 6`. -/
theorem formB_tight :
    let reference : Finset ℕ := {0, 1}
    let old := weights [30, 30]
    let C := stake old reference
    let N := stake old (reference \ {0})
    let a := 1
    let d := 2
    let D := 30
    2 * a ≤ 3 * d ∧
    3 * d * N = d * C + 2 * a * N ∧
    C = 3 * 0 + 2 * D ∧
    d * D = 2 * a * N + a * 0 ∧
    3 * d * d * C + 4 * a * a * 0 = 9 * d * d * 0 + 6 * a * d * C := by
  decide

end EthLib.Consensus.QuorumCreditControl
