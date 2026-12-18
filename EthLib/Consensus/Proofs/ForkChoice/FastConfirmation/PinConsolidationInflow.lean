module

public import EthLib.Consensus.Proofs.Transition.FfgStake
public import EthLib.Consensus.Credentials

/-!
# The pin's consolidation inflow: stake that lands on a key before the call's parts see it

A consolidation in the finalized state's queue can land at a branch end before the call's epoch end.

The call's parts read the call's own queue, so they no longer hold that source.

Its target's rise is then in the branches' drift and bridge, and the call's parts do not pay it.

`pinConsolidationInflow c` charges those sources at `pinInflowMass` at `fin`, `c` times.

Each producer chooses `c` for its depth; this file states the charge for any `c`.

`pinInflowEntries` chooses the charged entries, and `pinInflowCutoff` is their one boundary.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base

variable {preset : Preset} {fork : Fork}

/-- The last withdrawable epoch of a source that the inflow charges: the call's epoch.

An end at epoch `e` processes every source withdrawable by `e + 1`.

The ends before the call's epoch end are at most the epoch before the call's.

This is the only place that fixes the boundary. -/
def pinInflowCutoff (state : BeaconState preset fork) : Epoch :=
  getCurrentEpoch state

/-- Whether an entry of the finalized state's queue is charged.

Its source is unslashed at `fin` and withdrawable by `pinInflowCutoff` of the call's state.

A slashed source is dropped without a transfer, so it moves nothing. -/
def pinInflowDue (state finalizedState : BeaconState preset fork) (c : PendingConsolidation) :
    Bool :=
  (finalizedState.validators.data[c.sourceIndex.toNat]?).any fun v =>
    !v.slashed && decide (v.withdrawableEpoch ≤ pinInflowCutoff state)

/-- What a charged source can move, read at `fin`: its effective or actual balance, up to its cap.

The cap is `withdrawalMaxEffectiveBalance`, which an exited source keeps until its transfer.

A source moves at most its effective balance when the pass reaches it, which is at most its cap.

An exited source gets no rewards and its deposits wait, so only inflow from other sources lifts it.

The actual balance at `fin` covers the effective update that such inflow can trigger.

This is the one place that fixes the measure (pq-orbit-swarm task 349). -/
def pinInflowMass (finalizedState : BeaconState preset fork) (i : ℕ) : ℕ :=
  min (max (balanceAt finalizedState i) (((finalizedState.balances.data[i]?).map (·.toNat)).getD 0))
    (((finalizedState.validators.data[i]?).map fun v =>
      (withdrawalMaxEffectiveBalance preset fork v).toNat).getD 0)

/-- Whether the pass over the queue reads an entry and goes on, at `fin`'s registry.

It drops a slashed source, and it moves a source withdrawable by `pinInflowCutoff`.

It stops at the first other source, as `passPendingConsolidations` does.

`pinInflowEntries` does not read it yet: charging only the prefix needs the queue's order. -/
def pinInflowRead (state finalizedState : BeaconState preset fork) (c : PendingConsolidation) :
    Bool :=
  (finalizedState.validators.data[c.sourceIndex.toNat]?).any fun v =>
    v.slashed || decide (v.withdrawableEpoch ≤ pinInflowCutoff state)

/-- The charged entries of a queue: every entry whose source `pinInflowDue` selects.

This is the one place that chooses them.

The due prefix would filter `queue.takeWhile (pinInflowRead state finalizedState)` instead. -/
def pinInflowEntries (state finalizedState : BeaconState preset fork)
    (queue : List PendingConsolidation) : List PendingConsolidation :=
  queue.filter (pinInflowDue state finalizedState)

/-- The charged entries' sources at `pinInflowMass`, summed, times `coeff`.

Before Electra there is no queue, and the charge is `0`. -/
def pinConsolidationInflow (coeff : ℕ) (state finalizedState : BeaconState preset fork) : ℕ :=
  if electra : .pectra ≤ fork then
    coeff * ((pinInflowEntries state finalizedState
      (finalizedState.pendingConsolidations electra).data.toList).map
        fun c => pinInflowMass finalizedState c.sourceIndex.toNat).sum
  else 0

/-- The number of charged entries of `finalizedState`'s queue, the ones `pinInflowEntries` chooses.

Each has one target, whose effective balance can round up by one upward band besides its gain.

Before Electra there is no queue, and the count is `0`. -/
def pinInflowEntryCount (state finalizedState : BeaconState preset fork) : ℕ :=
  if electra : .pectra ≤ fork then
    (pinInflowEntries state finalizedState
      (finalizedState.pendingConsolidations electra).data.toList).length
  else 0

/-- Whether an entry's source is unslashed at `fin` and withdrawable by an explicit `cutoff`. -/
def pinInflowDueAt (cutoff : Epoch) (finalizedState : BeaconState preset fork)
    (c : PendingConsolidation) : Bool :=
  (finalizedState.validators.data[c.sourceIndex.toNat]?).any fun v =>
    !v.slashed && decide (v.withdrawableEpoch ≤ cutoff)

/-- `pinConsolidationInflow` at an explicit `cutoff` in place of the call's epoch. -/
def pinConsolidationInflowAt (cutoff : Epoch) (coeff : ℕ)
    (finalizedState : BeaconState preset fork) : ℕ :=
  if electra : .pectra ≤ fork then
    coeff * (((finalizedState.pendingConsolidations electra).data.toList.filter
      (pinInflowDueAt cutoff finalizedState)).map
        fun c => pinInflowMass finalizedState c.sourceIndex.toNat).sum
  else 0

/-- `pinInflowEntryCount` at an explicit `cutoff` in place of the call's epoch. -/
def pinInflowEntryCountAt (cutoff : Epoch) (finalizedState : BeaconState preset fork) : ℕ :=
  if electra : .pectra ≤ fork then
    ((finalizedState.pendingConsolidations electra).data.toList.filter
      (pinInflowDueAt cutoff finalizedState)).length
  else 0

/-- The charge at the call's state is the charge at the call's epoch. -/
theorem pinConsolidationInflow_eq_at (coeff : ℕ) (state finalizedState : BeaconState preset fork) :
    pinConsolidationInflow coeff state finalizedState =
      pinConsolidationInflowAt (getCurrentEpoch state) coeff finalizedState := rfl

/-- The count at the call's state is the count at the call's epoch. -/
theorem pinInflowEntryCount_eq_at (state finalizedState : BeaconState preset fork) :
    pinInflowEntryCount state finalizedState =
      pinInflowEntryCountAt (getCurrentEpoch state) finalizedState := rfl

/-- A later cutoff charges at least the entries of an earlier one. -/
private theorem filter_due_sublist {a b : Epoch} (le : a ≤ b)
    (finalizedState : BeaconState preset fork) (queue : List PendingConsolidation) :
    (queue.filter (pinInflowDueAt a finalizedState)).Sublist
      (queue.filter (pinInflowDueAt b finalizedState)) :=
  List.monotone_filter_right _ fun c due => by
    simp only [pinInflowDueAt, Option.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at due ⊢
    obtain ⟨v, found, clean, early⟩ := due
    exact ⟨v, found, clean, UInt64.le_trans early le⟩

/-- A later cutoff charges at least as much. -/
theorem pinConsolidationInflowAt_mono {a b : Epoch} (le : a ≤ b) (coeff : ℕ)
    (finalizedState : BeaconState preset fork) :
    pinConsolidationInflowAt a coeff finalizedState ≤
      pinConsolidationInflowAt b coeff finalizedState := by
  unfold pinConsolidationInflowAt
  split
  · exact Nat.mul_le_mul_left _
      (((filter_due_sublist le finalizedState _).map _).sum_le_sum fun _ _ => Nat.zero_le _)
  · exact le_rfl

/-- A later cutoff counts at least as many entries. -/
theorem pinInflowEntryCountAt_mono {a b : Epoch} (le : a ≤ b)
    (finalizedState : BeaconState preset fork) :
    pinInflowEntryCountAt a finalizedState ≤ pinInflowEntryCountAt b finalizedState := by
  unfold pinInflowEntryCountAt
  split
  · exact (filter_due_sublist le finalizedState _).length_le
  · exact le_rfl

/-- The charge at coefficient `0` is `0`: the shallow pin at depth 2 charges nothing. -/
theorem pinConsolidationInflow_zero (state finalizedState : BeaconState preset fork) :
    pinConsolidationInflow 0 state finalizedState = 0 := by
  unfold pinConsolidationInflow
  split <;> simp

/-- A larger coefficient charges at least as much. -/
theorem pinConsolidationInflow_mono {a b : ℕ} (le : a ≤ b)
    (state finalizedState : BeaconState preset fork) :
    pinConsolidationInflow a state finalizedState ≤
      pinConsolidationInflow b state finalizedState := by
  unfold pinConsolidationInflow
  split
  · exact Nat.mul_le_mul_right _ le
  · exact le_rfl

end EthLib.Consensus.Models.Network
