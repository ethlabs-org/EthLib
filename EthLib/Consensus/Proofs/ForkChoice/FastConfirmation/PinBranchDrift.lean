module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBalanceDrift

/-!
# The PQ pin's branch drift from run facts

The drift of `PinBranchDriftWithin` splits into one term per key (pq-orbit-swarm task 324).

Each key's term is at most its rise and fall on each branch, at fixed weights, and its uplift.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.PinBranchDrift

/-- A bit as an integer. -/
def bit (x : Bool) : ℤ := if x then 1 else 0

/-- The weight of a key's change on branch A in the drift.

It is three for a voter, less one in the call's current core, less its turnover weight. -/
def weightA (prev cur next voter : Bool) : ℤ :=
  3 * bit voter - bit cur - (3 * bit (prev && !cur) + 2 * bit (cur && !next) + bit (next && !cur))

/-- The weight of a key's change on branch B in the drift.

It is three for a counted quorum voter outside the call's voters, less two in the counted core. -/
def weightB (other counted : Bool) : ℤ := 3 * bit other - 2 * bit counted

/-- One key's drift is at most its weighted rises and falls on both branches and its uplift.

The key is priced at `s + u`, its split balance `s` and its uplift `u`.

Its balances are `bP` at the call's state and `bQ` at the counted state.

A voter is in the call's current core.

A cohort key exits by the call's next epoch, so it is outside the call's next core.

A key outside the cohort has no uplift. -/
theorem key_le (prev cur next voter other counted cohort : Bool) (bP bQ s u : ℕ)
    (voterCur : voter = true → cur = true) (cohortNext : cohort = true → next = false)
    (flat : cohort = false → u = 0) :
    weightB other counted * ((bQ : ℤ) - (s + u)) +
        weightA prev cur next voter * ((bP : ℤ) - (s + u)) ≤
      2 * bit voter * ((bP - s : ℕ) : ℤ) + 4 * bit (prev || cur || next) * ((s - bP : ℕ) : ℤ) +
        3 * bit other * ((bQ - s : ℕ) : ℤ) + 2 * bit counted * ((s - bQ : ℕ) : ℤ) + 5 * u := by
  cases voter <;> cases cur <;> cases prev <;> cases next <;> cases other <;> cases counted <;>
    cases cohort <;> simp_all [weightA, weightB, bit] <;> omega

/-- A key in the call's previous and next cores, not in its current core, weighs `-4` on branch A.

So a fall on branch A costs it four times, not three (the review of EthLib PR 72). -/
theorem weightA_prev_next : weightA true false true false = -4 := by decide

/-- An unslashed counted quorum voter outside the call's voters and the counted core weighs `3`.

So a rise on branch B costs it three times, not once: the quorum spans two epochs. -/
theorem weightB_other : weightB true false = 3 := by decide

end EthLib.Consensus.Models.Network.PinBranchDrift
