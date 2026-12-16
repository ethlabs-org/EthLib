module

public import EthLib.Consensus.Proofs.DirectSafety.BalanceSources
public import EthLib.Consensus.Proofs.AccountableSafetyPq.QueueBound
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.PqConsolidations

/-!
# Proofs: a pass of the pending consolidations moves at most each entry's cap

pq-orbit-swarm task 495, part 2, option (a′) of the consolidation ruling.

A pass moves `min(balance, effective balance)` from each source it reads.

So it moves at most each entry's cap, whatever the source booked when it requested.

Its credits and debits are each at most the entries it reads, times a cap on their sources.

The cap holds at the pass, so a source that a chain has raised counts at its raised balance.

A run appends one entry for each call of its consolidation trace.

The calls book at least `p` each, except those below `p`, which the run counts itself (`cheap`).

So a run's entries are at most the queue at its start and the carry and the churn over `p`.

Its bookings below `p` add one each.

No floor on `p` follows from the ejection rule, so the bookings below `p` stay a term of their own.

`CandidateDecay.lean` keeps the same term for exits.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **What a pass of the pending consolidations consumes is at most each read entry's cap.**

`cap i` bounds the effective balance of position `i` at the pass's input.

The read entries are those the pass removes from the front of the queue. -/
theorem consumedConsolidations_le_caps {fork : Fork} (s t : BeaconState preset fork)
    (electra : .pectra ≤ fork) (cap : Nat → Nat)
    (capped : ∀ i v, s.validators.data[i]? = some v → v.effectiveBalance.toNat ≤ cap i) :
    consumedConsolidations s t electra ≤
      (((s.pendingConsolidations electra).data.toList.take
        ((s.pendingConsolidations electra).data.size -
          (t.pendingConsolidations electra).data.size)).map
            fun c => cap c.sourceIndex.toNat).sum := by
  unfold consumedConsolidations
  refine List.sum_le_sum fun c _ => ?_
  split
  · exact Nat.zero_le _
  · rename_i v found
    split
    · exact Nat.zero_le _
    · exact capped _ v found

/-- **A pass of the pending consolidations credits and debits at most its entries times a cap.**

`cap` bounds every effective balance at the pass's input, such as `MAX_EFFECTIVE_BALANCE_ELECTRA`.

The entries are those the pass removes from the queue. -/
theorem consolidationPass_le_entries_cap {fork : Fork} {s t : BeaconState preset fork}
    (electra : .pectra ≤ fork) (ok : processPendingConsolidations s electra = .ok t)
    (cap : Nat) (capped : ∀ v ∈ s.validators.data, v.effectiveBalance.toNat ≤ cap) :
    balanceCredits s t ≤ ((s.pendingConsolidations electra).data.size -
        (t.pendingConsolidations electra).data.size) * cap ∧
      balanceDebits s t ≤ ((s.pendingConsolidations electra).data.size -
        (t.pendingConsolidations electra).data.size) * cap := by
  obtain ⟨credits, debits⟩ := consolidation_transfer_bound s t electra ok
  have caps := consumedConsolidations_le_caps s t electra (fun _ => cap) fun i v found =>
    capped v (Array.mem_of_getElem? found)
  have sum : (((s.pendingConsolidations electra).data.toList.take
      ((s.pendingConsolidations electra).data.size -
        (t.pendingConsolidations electra).data.size)).map fun _ => cap).sum ≤
      ((s.pendingConsolidations electra).data.size -
        (t.pendingConsolidations electra).data.size) * cap := by
    simp only [List.map_const', List.sum_replicate, List.length_take]
    exact Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
  exact ⟨by omega, by omega⟩

/-- Calls of at least `p` each, and the rest, cover the calls at `p` each. -/
private theorem length_mul_le_sum (calls : List DepartureQueueCall) (p : Nat) :
    calls.length * p ≤ (calls.map (·.amount.toNat)).sum +
      (calls.filter fun call => call.amount.toNat < p).length * p := by
  induction calls with
  | nil => simp
  | cons call rest ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.filter_cons]
    by_cases cheap : call.amount.toNat < p
    · simp only [cheap, decide_true, ↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · simp only [cheap, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_mul, Nat.one_mul]
      omega

/-- **A queue trace's calls through `high` are at most its budget over `p`, plus those below `p`.**

The budget is the carry and `cap` for each epoch from `lower` through `high`. -/
theorem DepartureQueueTrace.count_le_floor {earliest epoch : Epoch} {available left : Gwei}
    {calls : List DepartureQueueCall}
    (trace : DepartureQueueTrace earliest available calls epoch left) (lower high cap p : Nat)
    (positive : 0 < p) (starts : ∀ call ∈ calls, lower ≤ call.first.toNat)
    (rates : ∀ call ∈ calls, call.rate.toNat ≤ cap) :
    (calls.filter fun call => call.epoch.toNat ≤ high).length ≤
      (available.toNat + (high + 1 - lower) * cap) / p +
        ((calls.filter fun call => call.epoch.toNat ≤ high).filter
          fun call => call.amount.toNat < p).length := by
  have spent := trace_window_envelope_from trace (fun _ => cap) lower high starts
    fun call member _ _ _ _ => rates call member
  have budget : ((calls.filter fun call => call.epoch.toNat ≤ high).map
      (·.amount.toNat)).sum ≤ available.toNat + (high + 1 - lower) * cap := by
    refine spent.trans ?_
    split
    · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right cap (by omega)) _
    · exact Nat.zero_le _
  have covered := length_mul_le_sum (calls.filter fun call => call.epoch.toNat ≤ high) p
  have net : ((calls.filter fun call => call.epoch.toNat ≤ high).length -
      ((calls.filter fun call => call.epoch.toNat ≤ high).filter
        fun call => call.amount.toNat < p).length) * p ≤
      available.toNat + (high + 1 - lower) * cap := by
    rw [Nat.sub_mul]
    omega
  have quotient := (Nat.le_div_iff_mul_le positive).mpr net
  omega

/-- **From PQ, the entries a run removes from the consolidation queue are bounded by `p`.**

Take the entries the run removes, then the queue at `y`.

They are the queue at `x`, then the entries the run appends (`Run.consolidationQueue_pq`).

The removed entries are at most the queue at `x` and a budget over `p`.

The budget is the carry at `x`, and `cap` for each epoch from `epoch(x) + 1 + MAX_SEED_LOOKAHEAD`.

The epochs run through the queue's open epoch at `y`.

The run's own bookings below `p` add one each.

`cap` bounds the consolidation churn at every step's input. -/
theorem _root_.EthLib.Consensus.Run.consolidationEntries_le_pq {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (cap p : Nat) (positive : 0 < p)
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      tail.Contains step → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ cap) :
    ∃ (removed added : List PendingConsolidation)
      (cons : List (IndexedDepartureCall preset config)),
      removed ++ (y.state.pendingConsolidations (Nat.le_trans (Nat.le_trans (by decide) pq)
          (fork_le_of_chainSteps tail.chainSteps))).data.toList =
        (x.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList ++ added ∧
      cons.map (·.index) = added.map (fun c => some c.sourceIndex.toNat) ∧
      removed.length ≤ (x.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.size +
        ((x.state.consolidationBalanceToConsume (Nat.le_trans (by decide) pq)).toNat +
          ((y.state.earliestConsolidationEpoch (Nat.le_trans (Nat.le_trans (by decide) pq)
              (fork_le_of_chainSteps tail.chainSteps))).toNat + 1 -
            ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)) * cap) / p +
        ((cons.map (·.call)).filter fun call => call.amount.toNat < p).length := by
  obtain ⟨removed, added, cons, queue, index, trace, firsts, bounded⟩ :=
    tail.consolidationQueue_pq pq cap rates
  refine ⟨removed, added, cons, queue, index, ?_⟩
  have lengths := congrArg List.length queue
  have sameLength := congrArg List.length index
  simp only [List.length_append, List.length_map, Array.length_toList] at lengths sameLength
  have count := trace.count_le_floor
    ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
    (y.state.earliestConsolidationEpoch (Nat.le_trans (Nat.le_trans (by decide) pq)
      (fork_le_of_chainSteps tail.chainSteps))).toNat cap p positive
    (by
      intro call member
      obtain ⟨called, inCons, rfl⟩ := List.mem_map.mp member
      exact firsts called inCons)
    (by
      intro call member
      obtain ⟨called, inCons, rfl⟩ := List.mem_map.mp member
      exact bounded called inCons)
  rw [List.filter_eq_self.mpr fun call member => decide_eq_true (trace.epoch_le_last call member),
    List.length_map] at count
  omega

end EthLib.Consensus.DirectSafety
