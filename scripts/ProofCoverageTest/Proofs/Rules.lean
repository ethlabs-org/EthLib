module

public import ProofCoverageTest.Rules

/-!
# Property theorems of the fixtures, each with the pairs it touches
-/

@[expose] public section

namespace ProofCoverageTest

open EthLib.Base

/-- No fork variable, so every fork of the rule. -/
theorem eligible_iff (n : Nat) : eligible n = true ↔ n = 0 := by
  simp [eligible]

/-- Altair bounds a comparison and no fork is named, so every fork: `.altair` is no pinned fork. -/
theorem gated_split (fork : Nat → Fork) (n : Nat) :
    gated (if .altair ≤ fork n then n else 0) ≤ n := by
  unfold gated
  split <;> omega

/-- A premise bounds the fork of a value, from Altair to before PQ, so neither Phase 0 nor PQ. -/
theorem tagged_bounded {t : Tagged} (_altair : .altair ≤ t.fork) (_before : t.fork < .pq) :
    tagged 0 = 0 := rfl

/-- A disequality on the fork of a value is unread, as `sync_odd` is, so it touches nothing. -/
theorem shielded_ne {t : Tagged} (_after : .altair ≤ t.fork) (_h : t.fork ≠ .pq) :
    shielded 0 = 0 := rfl

/-- An independent fork variable does not make the disequality on the value's fork readable. -/
theorem shielded_mixed {fork : Fork} {t : Tagged} (_f : .altair ≤ fork) (_after : .altair ≤ t.fork)
    (_h : t.fork ≠ .pq) : shieldedMixed 0 = 0 := rfl

/-- An equality in the guard of a conditional picks a branch: the statement holds at every fork. -/
theorem guarded_split (t : Tagged) (n : Nat) : guarded (if t.fork = .pq then n else 0) ≤ n := by
  unfold guarded
  split <;> omega

/-- An equality premise on the fork of a value is no guard: PQ only. -/
theorem pinnedEq_pq {t : Tagged} (_h : t.fork = .pq) : pinnedEq 0 = 0 := rfl

/-- A bound in a conjunction with a number still bounds the fork: Phase 0 to Heze, not PQ. -/
theorem conjoined_bounded {t : Tagged} {n : Nat} (_h : t.fork < .pq ∧ 0 < n) :
    conjoined n = n := rfl

/-- The same for a fork variable. -/
theorem conjoinedVar_bounded {fork : Fork} {n : Nat} (_h : fork < .pq ∧ 0 < n) :
    conjoinedVar n = n := rfl

/-- The branch of `dite` takes the proof of its guard: still a threshold, so every fork. -/
theorem guardedDep_split (t : Tagged) (n : Nat) :
    guardedDep (if h : t.fork = .pq then whenPq t h n else 0) ≤ n := by
  unfold guardedDep whenPq
  split <;> omega

/-- A generic helper takes the guard as its implicit proposition: still a threshold. -/
theorem guardedAudit_split (t : Tagged) (n : Nat) :
    guardedAudit (if h : t.fork = .pq then auditUse h n else 0) ≤ n := by
  unfold guardedAudit auditUse
  split <;> omega

/-- The same with a disequality as the guard. -/
theorem guardedAuditNe_split (t : Tagged) (n : Nat) :
    guardedAuditNe (if h : t.fork ≠ .pq then auditUse h n else 0) ≤ n := by
  unfold guardedAuditNe auditUse
  split <;> omega

/-- A fork constructor that a branch names is a real pin: Glamsterdam only. -/
theorem forkTag_branch (t : Tagged) (n : Nat) :
    (if _h : t.fork = .pq then forkTag .glamsterdam n else n) = n := by
  split <;> rfl

/-- A negated bound on a fork variable is the complementary bound: Altair to PQ. -/
theorem negatedVar_bounded {fork : Fork} {n : Nat} (_h : ¬ fork < .altair ∧ 0 < n) :
    negatedVar n = n := rfl

/-- The same on the fork of a value. -/
theorem negated_bounded {t : Tagged} {n : Nat} (_h : ¬ t.fork < .altair ∧ 0 < n) :
    negated n = n := rfl

/-- A negated equality is a disequality, so the theorem is unread. -/
theorem negatedEq_unread {t : Tagged} {n : Nat} (_h : ¬ t.fork = .altair ∧ 0 < n) :
    negatedEq n = n := rfl

/-- A trivial conjunct does not hide the bound: Phase 0 to Heze. -/
theorem conjoinedTrue_bounded {fork : Fork} (_h : fork < .pq ∧ True) : conjoinedTrue 0 = 0 := rfl

/-- A bound from PQ, so PQ only. -/
theorem late_zero {fork : Fork} (pq : .pq ≤ fork) : late fork pq = 0 := rfl

/-- From Altair, below Dencun: Altair, Bellatrix and Shapella. -/
theorem sync_bounded {fork : Fork} (altair : .altair ≤ fork) (_before : fork < .dencun)
    (n : Nat) : sync fork altair n = n := rfl

/-- With the bound written the other way, from Altair on. -/
theorem sync_eq {fork : Fork} (altair : fork ≥ .altair) (n : Nat) : sync fork altair n = n :=
  rfl

/-- A constructor in place of the fork: Glamsterdam only. -/
theorem payload_glamsterdam : payload .glamsterdam (Nat.le_refl _) = 0 := rfl

/-- A bound below Altair, so Phase 0, at which the rule holds. -/
theorem early_eq {fork : Fork} (_before : fork < .altair) (phase0 : fork = .phase0) :
    early fork phase0 = 0 := rfl

/-- Another hypothesis on the fork, so it touches nothing. -/
theorem sync_odd {fork : Fork} (altair : .altair ≤ fork) (_h : fork ≠ .bellatrix) :
    sync fork altair 0 = 0 := rfl

/-- A private theorem touches nothing. -/
private theorem payload_private : payload .hegota (by decide) = 0 := rfl

end ProofCoverageTest
