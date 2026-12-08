module

public import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
public import EthLib.Consensus.Proofs.Transition.PqDeposits
import Batteries.Data.UInt

/-!
# Totality of the queue shared by PQ refill and pending deposits
-/

@[expose] public section

namespace EthLib.Consensus.PqDeposits

open Base Uint64

/-- Booking a validator consumes at most its amount in churns plus one epoch of room.

The remaining room is available to the next booking, whatever balance the queue carried. -/
theorem moveToActiveValidator_total {state : BeaconState preset fork} {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {first perEpoch amount forkEpoch : UInt64} {remaining : Nat}
    (start : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    (inside : index.toNat < state.validators.data.size) (positive : 0 < perEpoch.toNat)
    (room : (max (state.earliestConsolidationEpoch electra) first).toNat +
      amount.toNat / perEpoch.toNat + 1 + remaining < 2 ^ 64)
    (balanceRoom : amount.toNat + perEpoch.toNat ≤ 2 ^ 64) :
    ∃ after epoch, moveToActiveValidator perEpoch state electra index amount forkEpoch =
        .ok (after, epoch) ∧ after.earliestConsolidationEpoch electra = epoch ∧
      first ≤ epoch ∧ epoch.toNat + remaining < 2 ^ 64 ∧ after.slot = state.slot := by
  obtain ⟨epoch, left, booked⟩ := churnQueue_exists_ok
    (churnLeft := state.consolidationBalanceToConsume electra) positive (by omega :
      (max (state.earliestConsolidationEpoch electra) first).toNat +
        amount.toNat / perEpoch.toNat + 1 < 2 ^ 64) balanceRoom
  obtain ⟨placed, spent, last⟩ := churnQueue_spend booked
  have placedNat := UInt64.le_iff_toNat_le.mp placed
  have nonneg := Nat.zero_le (amount.toNat / perEpoch.toNat)
  have fits : epoch.toNat + remaining < 2 ^ 64 := by
    rcases last with same | below
    · rw [same]; omega
    · have step := epochs_le_div_add_one positive (Nat.le_refl perEpoch.toNat)
          (epochs := epoch.toNat - (max (state.earliestConsolidationEpoch electra) first).toNat)
          (amount := amount.toNat) (by omega) below
      omega
  unfold moveToActiveValidator
  simp only [start, booked, liftArith, Except.mapError, bind, Except.bind]
  simp only [getValidator, Array.getElem?_eq_getElem inside, BeaconState.setValidator, inside,
    ↓reduceDIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
  refine ⟨_, epoch, ⟨rfl, rfl⟩, rfl, ?_, fits, rfl⟩
  rw [UInt64.toNat_max] at placedNat
  exact UInt64.le_iff_toNat_le.mpr (by omega)

/-- Refill spends at most the sum of the selected entries' booking bounds.

The caller can reserve room for pending deposits later in the epoch. -/
theorem refill_total {config : Config} {state : BeaconState preset fork} {electra : .pectra ≤ fork}
    {first perEpoch : UInt64} {remaining : Nat}
    (start : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    (small : state.validators.data.size < 2 ^ 64)
    (room : (max (state.earliestConsolidationEpoch electra) first).toNat +
      ((refillEntries config state).map fun e =>
        e.1.effectiveBalance.toNat / perEpoch.toNat + 1).sum + remaining < 2 ^ 64)
    (balances : ∀ e ∈ refillEntries config state, e.1.effectiveBalance.toNat + perEpoch.toNat ≤
      2 ^ 64) :
    ∃ after, refill config perEpoch state electra = .ok after ∧
      (max (after.earliestConsolidationEpoch electra) first).toNat + remaining < 2 ^ 64 := by
  unfold refill
  split
  · exact ⟨_, rfl, by omega⟩
  rename_i enabled
  have positive : 0 < perEpoch.toNat := by
    rw [UInt64.le_iff_toNat_le] at enabled
    omega
  have members : ∀ e ∈ refillEntries config state, e.2 < state.validators.data.size := by
    intro ⟨v, i⟩ member
    dsimp only [refillEntries] at member
    split at member
    · cases member
    have mem := (List.mem_filter.mp (List.mem_mergeSort.mp (List.mem_of_mem_take member))).1
    have entry := List.mk_mem_zipIdx_iff_getElem?.mp mem
    exact List.getElem?_eq_some_iff.mp entry |>.1
  generalize h : refillEntries config state = entries at room balances members ⊢
  clear h
  induction entries generalizing state with
  | nil => exact ⟨_, rfl, by simpa using room⟩
  | cons e rest ih =>
    have i := members e List.mem_cons_self
    have index := toNat_toUInt64 (n := e.2) (by omega)
    simp only [List.map_cons, List.sum_cons] at room
    obtain ⟨next, epoch, moved, booked, later, budget, slot⟩ := moveToActiveValidator_total
      (forkEpoch := config.PQ_FORK_EPOCH) (amount := e.1.effectiveBalance) start
      (index := e.2.toUInt64) (by simpa only [index] using i) positive
      (remaining := (rest.map fun e => e.1.effectiveBalance.toNat / perEpoch.toNat + 1).sum +
        remaining) (by omega) (balances _ List.mem_cons_self)
    have size := (moveToActiveValidator_frame moved).1
    have same : getCurrentEpoch next = getCurrentEpoch state := by simp only [getCurrentEpoch, slot]
    obtain ⟨after, pass, bound⟩ := ih (state := next) (same ▸ start) (by omega)
      (by rw [booked, UInt64.toNat_max, Nat.max_eq_left (UInt64.le_iff_toNat_le.mp later)]; omega)
      (fun a ha => balances a (List.mem_cons_of_mem _ ha))
      (fun a ha => size ▸ members a (List.mem_cons_of_mem _ ha))
    refine ⟨after, ?_, bound⟩
    simpa only [List.foldlM_cons, ofNatChecked_of_lt (by omega : e.2 < 2 ^ 64), liftArith,
      Except.mapError, bind, Except.bind, moved, pure, Except.pure] using pass

/-- A bound on the number and size of refill bids leaves room for later deposits. -/
theorem refill_total_of_input {config : Config} {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {first perEpoch : UInt64} {cap remaining : Nat}
    (start : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    (small : state.validators.data.size < 2 ^ 64)
    (held : (max (state.earliestConsolidationEpoch electra) first).toNat + remaining < 2 ^ 64)
    (book : preset.MIN_ACTIVATION_BALANCE < perEpoch →
      (max (state.earliestConsolidationEpoch electra) first).toNat +
        min config.MAX_ACTIVE_VALIDATORS.toNat state.validators.data.size *
          (cap / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1) + remaining < 2 ^ 64 ∧
      ∀ e ∈ refillEntries config state, e.1.effectiveBalance.toNat ≤ cap ∧
        e.1.effectiveBalance.toNat + perEpoch.toNat ≤ 2 ^ 64) :
    ∃ after, refill config perEpoch state electra = .ok after ∧
      (max (after.earliestConsolidationEpoch electra) first).toNat + remaining < 2 ^ 64 := by
  by_cases off : perEpoch ≤ preset.MIN_ACTIVATION_BALANCE
  · exact ⟨_, by simp [refill, off, pure, Except.pure], held⟩
  have on : preset.MIN_ACTIVATION_BALANCE < perEpoch := by
    rw [UInt64.le_iff_toNat_le] at off; rw [UInt64.lt_iff_toNat_lt]; omega
  obtain ⟨room, bids⟩ := book on
  apply refill_total start small _ (fun e mem => (bids e mem).2)
  let k := cap / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1
  let entries := refillEntries config state
  have cost : ∀ l : List (Validator × Nat), (∀ e ∈ l, e.1.effectiveBalance.toNat ≤ cap) →
      (l.map fun e => e.1.effectiveBalance.toNat / perEpoch.toNat + 1).sum ≤ l.length * k := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih =>
      intro bounded
      have tail := ih (fun a ha => bounded a (List.mem_cons_of_mem _ ha))
      have one := Nat.div_le_div_right (c := perEpoch.toNat) (bounded e List.mem_cons_self)
      have rate := UInt64.lt_iff_toNat_lt.mp on
      have high := Nat.div_le_div_left (a := cap) (show preset.MIN_ACTIVATION_BALANCE.toNat + 1 ≤
        perEpoch.toNat by omega) (by omega)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      dsimp only [k] at *; omega
  have count : entries.length ≤ min config.MAX_ACTIVE_VALIDATORS.toNat state.validators.data.size := by
    dsimp only [entries]
    rw [refillEntries_length]
    apply min_le_min (Nat.sub_le ..)
    exact (List.length_filter_le ..).trans_eq (by simp)
  have bound := (cost entries (fun e mem => (bids e mem).1)).trans (Nat.mul_le_mul_right k count)
  dsimp only [entries, k] at bound; omega

end EthLib.Consensus.PqDeposits
