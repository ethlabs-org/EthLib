module

public import EthLib.Base.Fork

/-!
# Rules of the fixtures, each with a window
-/

@[expose] public section

namespace ProofCoverageTest

open EthLib.Base

/-- No fork binder, so every beacon fork. -/
def eligible (n : Nat) : Bool := n == 0

/-- No fork binder, so every beacon fork. A conditional on a fork is its only theorem. -/
def gated (n : Nat) : Nat := n

/-- A value that holds a fork, so that a bound on its fork is no bound on a fork variable. -/
structure Tagged where
  fork : Fork

/-- No fork binder, so every beacon fork. Its only theorem bounds the fork of a value. -/
def tagged (n : Nat) : Nat := n

/-- No fork binder. Its only theorem has a disequality on the fork of a value, so it is unread. -/
def shielded (n : Nat) : Nat := n

/-- No fork binder. Its only theorem also has a fork variable, so it is unread too. -/
def shieldedMixed (n : Nat) : Nat := n

/-- No fork binder. Its theorem has a conditional on the equality of the fork of a value. -/
def guarded (n : Nat) : Nat := n

/-- No fork binder. Its theorem has an equality premise on the fork of a value, so PQ only. -/
def pinnedEq (n : Nat) : Nat := n

/-- No fork binder. Its theorem bounds the fork of a value, conjoined with a bound on a number. -/
def conjoined (n : Nat) : Nat := n

/-- No fork binder. Its theorem bounds a fork variable, conjoined with a bound on a number. -/
def conjoinedVar (n : Nat) : Nat := n

/-- A rule with a fork argument and no bound, so every beacon fork. -/
def forkTag (_fork : Fork) (n : Nat) : Nat := n

/-- The value of the then-branch of a guard on the fork of a value, which takes its proof. -/
def whenPq (_t : Tagged) (_h : _t.fork = .pq) (n : Nat) : Nat := n

/-- No fork binder. Its theorem has a proof-dependent conditional on the fork of a value. -/
def guardedDep (n : Nat) : Nat := n

/-- No fork binder. Its theorem negates a bound on a fork variable, with a number. -/
def negatedVar (n : Nat) : Nat := n

/-- No fork binder. Its theorem negates a bound on the fork of a value. -/
def negated (n : Nat) : Nat := n

/-- No fork binder. Its theorem negates an equality on the fork of a value, so it is unread. -/
def negatedEq (n : Nat) : Nat := n

/-- No fork binder. Its theorem bounds a fork variable, conjoined with a trivial proposition. -/
def conjoinedTrue (n : Nat) : Nat := n

/-- A generic helper that takes a proposition as an implicit argument, as a proof does. -/
def auditUse {p : Prop} (_ : p) (n : Nat) : Nat := n

/-- No fork binder. Its theorem passes the proof of the guard to a generic helper. -/
def guardedAudit (n : Nat) : Nat := n

/-- No fork binder. The same with a disequality as the guard. -/
def guardedAuditNe (n : Nat) : Nat := n

/-- From PQ on, the last column. -/
def late (fork : Fork) (_pq : .pq ≤ fork) : Nat := 0

/-- From Altair on. -/
def sync (fork : Fork) (_altair : .altair ≤ fork) (n : Nat) : Nat := n

/-- From Glamsterdam on. -/
def payload (fork : Fork) (_gloas : .glamsterdam ≤ fork) : Nat := 0

/-- Phase 0 only, by an equality. -/
def early (fork : Fork) (_phase0 : fork = .phase0) : Nat := 0

/-- The two forks that its type names, Fusaka and Glamsterdam. -/
def upgrade (x : Since .fusaka .fusaka Nat) : Since .glamsterdam .glamsterdam Nat :=
  fun _ => x (Nat.le_refl _)

/-- From Altair to Bellatrix, by a conjunction of two bounds. -/
def ranged (fork : Fork) (_during : .altair ≤ fork ∧ fork < .shapella) : Nat := 0

/-- Another hypothesis on the fork, so no window can be read. -/
def odd (fork : Fork) (_h : fork ≠ .altair) : Nat := 0

/-- A structure, whose projection is no rule. -/
structure Pair where
  left : Nat
  right : Nat

/-- An instance is no rule. -/
instance : Inhabited Pair := ⟨⟨0, 0⟩⟩

/-- A private definition is no rule. -/
private def hidden : Nat := 0

/-- A theorem of a specification module touches nothing. -/
theorem eligible_zero : eligible 0 = true := rfl

end ProofCoverageTest
