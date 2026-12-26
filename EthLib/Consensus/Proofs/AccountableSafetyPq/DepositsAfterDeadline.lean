module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.TailChargesPricing
public import EthLib.Consensus.Proofs.Transition.RegistrationDeadline
-- The proofs read what a run past the deadline has at its last state, which is private there.
import all EthLib.Consensus.Proofs.Transition.RegistrationDeadline

/-!
# Proofs: no new deposits after the late registration deadline

From the deadline on, the blocks of a run queue no ether.

So the deposits that reach new positions were queued before.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- After the deadline the blocks of a run queue no ether. -/
theorem Run.queuedDeposits_eq_zero_of_deadline {deadline : Epoch}
    {x y : ForkedBeaconState preset}
    -- A run goes from `x` to `y`, and `x` is at Izar or later.
    (run : Run config checks x y) (pq : .pq ≤ x.fork)
    -- At `x` every unslashed validator with a derived key is withdrawable by the deadline.
    (ends : DerivedKeysWithdrawableBy deadline x.state)
    -- The current epoch of `x` has reached the deadline.
    (past : deadline ≤ getCurrentEpoch x.state)
    -- No registration queued at `x` names a Keccak-256 digest.
    (queued : QueuedKeysPossessed x.state) :
    -- The blocks add nothing to the queue.
    run.queuedDeposits = 0 := by
  induction run with
  | nil => rfl
  | @snoc middle last pre step ih =>
    have whole : (pre.snoc step).queuedDeposits = pre.queuedDeposits + step.queuedDeposits := rfl
    rw [whole, ih, Nat.zero_add]
    have reached := pre.pastDeadline pq ends past queued
    cases step with
    | slot _ => rfl
    | @block _ before _ engine signed due computed =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
      have load := loadKept_processBlock_of_deadline reached.late reached.ends reached.past
        blockRun.processedOk
      have same : pendingDepositSum blockRun.result = pendingDepositSum before := by
        unfold pendingDepositSum
        rw [load.2]
      simp only [Step.queuedDeposits]
      exact Nat.sub_eq_zero_of_le (Nat.le_of_eq same)

open DirectSafety in
/-- **After the deadline, the deposits of new positions are at most what was still queued.**

Before it, `Run.newDepositCredits_le` also counts what the blocks of the tail queue. -/
theorem Run.newDepositCredits_le_of_deadline {deadline : Epoch}
    {g x y : ForkedBeaconState preset}
    -- The state `g` is a genesis state, and a run goes from `g` to `x`.
    (genesis : Genesis config checks g) (history : Run config checks g x)
    -- A tail goes from `x` to `y`, and `x` is at Izar or later.
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) {high : Nat}
    -- The current epoch of `y` is at most `high + 1`.
    (within : (getCurrentEpoch y.state).toNat ≤ high + 1)
    -- The tail replays to the balance events `events`.
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    -- At `x` every unslashed validator with a derived key is withdrawable by the deadline.
    (ends : DerivedKeysWithdrawableBy deadline x.state)
    -- The current epoch of `x` has reached the deadline.
    (past : deadline ≤ getCurrentEpoch x.state)
    -- No registration queued at `x` names a Keccak-256 digest.
    (queued : QueuedKeysPossessed x.state)
    -- The set `P` holds any positions.
    (P : Finset Nat) :
    -- The new deposits of `P` and the queue at `y` are at most the queue at `x`.
    newDepositCredits x P events + pendingDepositSum y.state ≤ pendingDepositSum x.state := by
  have bound := Run.newDepositCredits_le genesis history tail pq within replayed P
  rwa [tail.queuedDeposits_eq_zero_of_deadline pq ends past queued, Nat.add_zero] at bound

end EthLib.Consensus
