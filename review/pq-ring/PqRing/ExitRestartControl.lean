import EthLib.Consensus.Proofs.Transition.DepartureQueue.Trace
import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# The PQ upgrade breaks the exit-queue chain (R3, r833 control)

A departure-queue trace is a chain: each call starts where the one before it ended, and no call
moves the open queue epoch backwards. So every call of a trace starts no earlier than the trace's
first open epoch (`earliest_le_of_trace`).

The PQ upgrade restarts the exit queue at `first = compute_activation_exit_epoch(F)`
(`upgradeToPq_departureQueues`). If the Heze state's exit queue is open past `first`, a backlog, no
trace from that queue continues with a call that starts at the restarted queue
(`no_trace_across_restart`).

This is a conditional obstruction, not a run counterexample: it holds for any Heze state with a
successful upgrade and a backlog, and does not show that a run from genesis reaches such a state.
It is why `Run.departureCallTraces_seats` cuts the exit trace at the run's upgrade to PQ.
-/

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset}

/-- Every call of a trace starts at or after the trace's first open epoch. -/
theorem earliest_le_of_trace {earliest epoch : Epoch} {available left : Gwei}
    {calls : List DepartureQueueCall}
    (trace : DepartureQueueTrace earliest available calls epoch left) :
    ∀ call ∈ calls, earliest.toNat ≤ call.earliest.toNat := by
  induction trace with
  | nil => simp
  | cons call tail ih =>
    intro c member
    rcases List.mem_cons.mp member with rfl | later
    · exact Nat.le_refl _
    · have placed := UInt64.le_iff_toNat_le.mp (churnQueue_spend call.computed).1
      rw [UInt64.toNat_max] at placed
      exact Nat.le_trans (by omega) (ih c later)

/-- With a backlog past the restart epoch, no trace from the Heze exit queue reaches a call that
starts at the PQ state's restarted exit queue. -/
theorem no_trace_across_restart {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    {first : Epoch}
    (firstOk : computeActivationExitEpoch preset (getCurrentEpoch pre) = .ok first)
    (backlog : first.toNat < (pre.earliestExitEpoch (by decide)).toNat)
    {calls : List DepartureQueueCall} {epoch : Epoch} {left : Gwei}
    (call : DepartureQueueCall) (member : call ∈ calls)
    (restarted : call.earliest = post.earliestExitEpoch (by decide)) :
    ¬ DepartureQueueTrace (pre.earliestExitEpoch (by decide)) (pre.exitBalanceToConsume (by decide))
      calls epoch left := by
  intro trace
  obtain ⟨first', _, firstOk', postEarliest, -⟩ := upgradeToPq_departureQueues ok
  rw [firstOk] at firstOk'
  cases firstOk'
  have := earliest_le_of_trace trace call member
  rw [restarted, postEarliest] at this
  omega

end EthLib.Consensus.DirectSafety
