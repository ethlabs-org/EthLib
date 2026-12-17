module

public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Bridge
public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Deposits
public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Exit
public import EthLib.Consensus.Proofs.Transition.MassConsolidation.Queue
import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts

/-!
# The consolidation queue after the upgrade

The upgrade clears the old queue. The epoch pass below acts on new bookings.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base

variable {preset : Preset} {fork : Fork}

/-- The balance at a validator index as a natural number, or zero past the balances.

At Heze it is Bridge's `balanceOf`. -/
def balanceAt (s : BeaconState preset fork) (i : ValidatorIndex) : Nat :=
  ((s.balances.data[i.toNat]?).getD 0).toNat

/-! ## The upgrade -/

/-- The PQ upgrade consumes the entire pending queue, including skipped entries. -/
theorem upgradeToPq_pendingConsolidations {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    (post.pendingConsolidations (by decide)).data = #[] :=
  (upgradeToPq_pendingQueues ok).2
/-! ## The pass over the queue -/

/-- A slashed source at the head is read and dropped: the pass goes on with the rest. -/
theorem passPendingConsolidations_cons_of_slashed {nextEpoch : Epoch}
    {state : BeaconState preset fork} {p : PendingConsolidation} (rest : List PendingConsolidation)
    {v : Validator} (found : state.validators.data[p.sourceIndex.toNat]? = some v)
    (slashed : v.slashed = true) :
    passPendingConsolidations nextEpoch state (p :: rest) =
      (passPendingConsolidations nextEpoch state rest).map fun r => (r.1, r.2 + 1) := by
  have read : getValidator state p.sourceIndex = .ok v := getValidator_eq_ok_iff.mpr found
  simp only [passPendingConsolidations, read, liftAccessor, Except.mapError, bind, Except.bind,
    slashed, ↓reduceIte, pure, Except.pure]
  cases passPendingConsolidations nextEpoch state rest <;> rfl

/-- An unslashed source at the head that cannot withdraw by `nextEpoch` stops the pass. -/
theorem passPendingConsolidations_cons_of_lt {nextEpoch : Epoch}
    {state : BeaconState preset fork} {p : PendingConsolidation} (rest : List PendingConsolidation)
    {v : Validator} (found : state.validators.data[p.sourceIndex.toNat]? = some v)
    (unslashed : v.slashed = false) (early : nextEpoch < v.withdrawableEpoch) :
    passPendingConsolidations nextEpoch state (p :: rest) = .ok (state, 0) := by
  have read : getValidator state p.sourceIndex = .ok v := getValidator_eq_ok_iff.mpr found
  simp [passPendingConsolidations, read, liftAccessor, Except.mapError, bind, Except.bind,
    unslashed, early, pure, Except.pure]

/-- An unslashed source at the head that can withdraw moves `m = min(balance, effective)`.

The source loses `m` and its target gains `m`, with no other balance and no other field changed.

The pass then goes on with the rest. -/
theorem passPendingConsolidations_cons_of_mature {nextEpoch : Epoch}
    {state after : BeaconState preset fork} {p : PendingConsolidation}
    {rest : List PendingConsolidation} {read : Nat}
    (ok : passPendingConsolidations nextEpoch state (p :: rest) = .ok (after, read))
    {v : Validator} (found : state.validators.data[p.sourceIndex.toNat]? = some v)
    (unslashed : v.slashed = false) (mature : v.withdrawableEpoch ≤ nextEpoch) :
    ∃ mid read', passPendingConsolidations nextEpoch mid rest = .ok (after, read') ∧
      read = read' + 1 ∧ mid = { state with balances := mid.balances } ∧
      ∀ i, balanceAt mid i +
          (if i = p.sourceIndex then min (balanceAt state p.sourceIndex) v.effectiveBalance.toNat
          else 0) =
        balanceAt state i +
          (if i = p.targetIndex then min (balanceAt state p.sourceIndex) v.effectiveBalance.toNat
          else 0) := by
  have readV : getValidator state p.sourceIndex = .ok v := getValidator_eq_ok_iff.mpr found
  have notLt : ¬ nextEpoch < v.withdrawableEpoch := fun lt =>
    absurd mature (UInt64.not_le.mpr lt)
  simp only [passPendingConsolidations, readV, liftAccessor, Except.mapError, bind, Except.bind,
    unslashed, notLt, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at ok
  -- The balance of the source is read, lowered, and the target's raised.
  cases hb : getBalance state p.sourceIndex with
  | error => simp [hb] at ok
  | ok b =>
  cases hl : decreaseBalance state p.sourceIndex (min b v.effectiveBalance) with
  | error => simp [hb, hl] at ok
  | ok lowered =>
  cases hr : increaseBalance lowered p.targetIndex (min b v.effectiveBalance) with
  | error => simp [hb, hl, hr] at ok
  | ok raised =>
  cases hp : passPendingConsolidations nextEpoch raised rest with
  | error => simp [hb, hl, hr, hp] at ok
  | ok result =>
  obtain ⟨afterState, read'⟩ := result
  simp [hb, hl, hr, hp] at ok
  obtain ⟨rfl, rfl⟩ := ok
  have bRead := getBalance_eq_ok_iff.mp hb
  obtain ⟨inSource, rfl⟩ := decreaseBalance_eq_ok_iff.mp hl
  obtain ⟨inTarget, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp hr
  refine ⟨_, read', hp, rfl, rfl, fun i => ?_⟩
  have sourceRead : state.balances.data[p.sourceIndex.toNat] = b := by
    simpa [Array.getElem?_eq_getElem inSource] using bRead
  have balance : balanceAt state p.sourceIndex = b.toNat := by simp [balanceAt, bRead]
  have moved : (min b v.effectiveBalance).toNat = min b.toNat v.effectiveBalance.toNat := by
    rw [UInt64.min_def]
    split <;> simp_all [UInt64.le_iff_toNat_le]; omega
  have low : (min b v.effectiveBalance).toNat ≤ b.toNat := by rw [moved]; exact Nat.min_le_left ..
  rw [balance, ← moved]
  simp only [balanceAt, BeaconState.putBalance, Array.getElem?_set, Array.getElem_set,
    sourceRead] at fits ⊢
  have sub := Uint64.toNat_saturatingSub b (min b v.effectiveBalance)
  by_cases hs : i = p.sourceIndex <;> by_cases ht : i = p.targetIndex
  · -- The source is its own target: lowered, then raised back.
    subst hs
    simp only [← ht, ↓reduceIte] at fits ⊢
    have sum : (Uint64.saturatingSub b (min b v.effectiveBalance) +
        min b v.effectiveBalance).toNat = b.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits, sub]
      omega
    simp [sum, bRead]
  · subst hs
    have away : p.targetIndex.toNat ≠ p.sourceIndex.toNat := fun same =>
      ht (UInt64.toNat_inj.mp same).symm
    simp only [away, ↓reduceIte, Option.getD_some, sub, bRead, ht]
    omega
  · subst ht
    have away : p.sourceIndex.toNat ≠ p.targetIndex.toNat := fun same =>
      hs (UInt64.toNat_inj.mp same).symm
    have inT : p.targetIndex.toNat < state.balances.data.size := by
      simpa [BeaconState.putBalance] using inTarget
    simp only [away, ↓reduceIte] at fits ⊢
    have sum : (state.balances.data[p.targetIndex.toNat] + min b v.effectiveBalance).toNat =
        state.balances.data[p.targetIndex.toNat].toNat + (min b v.effectiveBalance).toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]
    simp [sum, hs, Array.getElem?_eq_getElem inT]
  · have away : p.sourceIndex.toNat ≠ i.toNat := fun same => hs (UInt64.toNat_inj.mp same).symm
    have off : p.targetIndex.toNat ≠ i.toNat := fun same => ht (UInt64.toNat_inj.mp same).symm
    simp [away, off, hs, ht]

end EthLib.Consensus.MassConsolidation.Ranked
