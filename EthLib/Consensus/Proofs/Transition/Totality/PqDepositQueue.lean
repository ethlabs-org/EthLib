module

public import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
public import EthLib.Consensus.Proofs.Transition.PqDeposits
public import EthLib.Consensus.Proofs.Transition.FfgStake
import Batteries.Data.UInt

/-!
# Totality of the queue shared by PQ refill and pending deposits
-/

@[expose] public section

namespace EthLib.Consensus.PqDeposits

open Base Uint64

/-- Bound the current active total by the input registry, not by the sum of an enlarged registry.
Only indices that actually contribute to the current draw need their original balance bound. -/
theorem activeTotal_le_input {s input : BeaconState preset fork} {total : Gwei}
    (active : getTotalActiveBalance s = .ok total)
    (kept : ∀ i ∈ getActiveValidatorIndices s (getCurrentEpoch s),
      balanceAt s i.toNat ≤ balanceAt input i.toNat) :
    total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum input) := by
  obtain ⟨_, fits, rfl⟩ := getTotalBalance_ok_iff.mp (getTotalActiveBalance_ok active)
  rw [UInt64.toNat_max, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]
  apply max_le_max le_rfl
  let indices := getActiveValidatorIndices s (getCurrentEpoch s)
  have compare : Models.stake (fun i : UInt64 => balanceAt s i.toNat) indices.toFinset ≤
      Models.stake (fun i : UInt64 => balanceAt input i.toNat) indices.toFinset :=
    Finset.sum_le_sum fun i hi => kept i (List.mem_toFinset.mp hi)
  rw [sumMarked_markIndices_eq_stake]
  apply compare.trans
  rw [← sumMarked_markIndices_eq_stake, sumMarked_eq_sum, effectiveBalanceSum_eq_sum_range]
  apply sum_map_le_sum_map
  intro j _
  split <;> omega

/-- PQ consolidation churn is at most the active total, including the floor of one increment. -/
theorem consolidationChurn_total {config : Config} {state : BeaconState preset fork}
    (pq : .pq ≤ fork) (quotient : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0)
    (within : state.RegistryWithinLimit) (summed : effectiveBalanceSum state < 2 ^ 64) :
    ∃ churn total, getConsolidationChurnLimit config state = .ok churn ∧
      getTotalActiveBalance state = .ok total ∧ churn.toNat ≤ total.toNat := by
  obtain ⟨total, totalOk, -⟩ := getTotalActiveBalance_exists_ok within summed
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  refine ⟨roundToIncrement preset (total / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT),
    total, ?_, totalOk, ?_⟩
  · simp only [getConsolidationChurnLimit, gloas, ↓reduceIte, totalOk, liftArith, divChecked,
      quotient, Except.mapError, bind, Except.bind, pure, Except.pure]
  · rw [toNat_roundToIncrement, UInt64.toNat_div]
    exact Nat.le_trans (Nat.sub_le ..) (Nat.div_le_self ..)

/-- The original supply bounds pay the bid and one churn when active positions still draw
no more effective balance than they held at the epoch input. -/
theorem bid_add_churn_fits {config : Config} {state input : BeaconState preset fork}
    {bid rate : Gwei}
    (pq : .pq ≤ fork) (quotient : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0)
    (within : state.RegistryWithinLimit) (summed : effectiveBalanceSum state < 2 ^ 64)
    (kept : ∀ i ∈ getActiveValidatorIndices state (getCurrentEpoch state),
      balanceAt state i.toNat ≤ balanceAt input i.toNat)
    (tripled : 3 * (preset.EFFECTIVE_BALANCE_INCREMENT.toNat + effectiveBalanceSum input) < 2 ^ 64)
    (smallBid : bid.toNat < 2 ^ 63) (computed : getConsolidationChurnLimit config state = .ok rate) :
    bid.toNat + rate.toNat ≤ 2 ^ 64 := by
  obtain ⟨_, total, rateOk, totalOk, bound⟩ := consolidationChurn_total pq quotient within summed
  rw [computed] at rateOk
  cases rateOk
  have := activeTotal_le_input totalOk kept
  omega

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

/-- A replacement needs room for a booking only if churn permits it and a target exists. -/
theorem replaceSmallest_total {state : BeaconState preset fork} {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {first perEpoch amount forkEpoch : UInt64} {remaining : Nat}
    (path : Admission) (inside : index.toNat < state.validators.data.size)
    (reserve : (max (state.earliestConsolidationEpoch electra) first).toNat + remaining < 2 ^ 64)
    (booking : preset.MIN_ACTIVATION_BALANCE < perEpoch →
      (replacementTarget state.validators.data (getCurrentEpoch state) amount).isSome →
      computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first ∧
      (max (state.earliestConsolidationEpoch electra) first).toNat + amount.toNat / perEpoch.toNat
        + 1 + remaining < 2 ^ 64 ∧ amount.toNat + perEpoch.toNat ≤ 2 ^ 64) :
    ∃ after won, replaceSmallest perEpoch state electra index amount path forkEpoch =
      .ok (after, won) ∧
      (max (after.earliestConsolidationEpoch electra) first).toNat + remaining < 2 ^ 64 := by
  unfold replaceSmallest
  split
  · exact ⟨_, _, rfl, reserve⟩
  rename_i enabled
  split <;> try exact ⟨_, _, rfl, reserve⟩
  rename_i old i target
  rw [UInt64.le_iff_toNat_le] at enabled
  obtain ⟨start, room, balanceRoom⟩ := booking (UInt64.lt_iff_toNat_lt.mpr (by omega))
    (by simp [target])
  have size := Array.getElem?_eq_some_iff.mp (replacementTarget_best target).1 |>.1
  obtain ⟨moved, epoch, ok, booked, later, fits, -⟩ := moveToActiveValidator_total
    (forkEpoch := forkEpoch) start inside (by omega) room balanceRoom
  have len := (moveToActiveValidator_frame ok).1
  have bound : (max (moved.earliestConsolidationEpoch electra) first).toNat + remaining <
      2 ^ 64 := by rwa [booked, UInt64.toNat_max, Nat.max_eq_left (UInt64.le_iff_toNat_le.mp later)]
  have next := (computeActivationExitEpoch_ok_iff.mp start).1
  cases path <;> simp only [schedule, ok, bind, Except.bind, pure, Except.pure]
  · have read : index.toNat < moved.validators.data.size := len ▸ inside
    simp only [getValidator, Array.getElem?_eq_getElem read, liftArith, Except.mapError,
      addChecked_of_lt (by simp; omega : (getCurrentEpoch state).toNat + (1 : UInt64).toNat <
        2 ^ 64), BeaconState.setValidator, read, ↓reduceDIte]
    simp only [BeaconState.setValidatorAt, BeaconState.putValidator,
      Serialization.Ssz.RootedForkList.data_set,
      Array.size_set, show i < moved.validators.data.size by omega, ↓reduceDIte]
    exact ⟨_, _, rfl, bound⟩
  · simp only [BeaconState.setValidatorAt, show i < moved.validators.data.size by omega,
      ↓reduceDIte]
    exact ⟨_, _, rfl, bound⟩

/-- A top-up bids the capped balance after credit, including the balance before the deposit. -/
theorem applyTopUp_total {config : Config} {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {first amount : UInt64} {remaining : Nat}
    (pq : .pq ≤ fork) (quotient : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0)
    (within : state.RegistryWithinLimit) (summed : effectiveBalanceSum state < 2 ^ 64)
    (idx : index.toNat < state.validators.data.size) (bal : index.toNat < state.balances.data.size)
    (funded : state.balances.data[index.toNat].toNat + amount.toNat < 2 ^ 64)
    (reserve : (max (state.earliestConsolidationEpoch electra) first).toNat + remaining < 2 ^ 64)
    (booking :
      let bid := min (roundToIncrement preset (state.balances.data[index.toNat] + amount))
        (getMaxEffectiveBalance preset state.validators.data[index.toNat])
      refillCandidate config.PQ_FORK_EPOCH state state.validators.data[index.toNat] →
      ∀ rate, getConsolidationChurnLimit config state = .ok rate →
        preset.MIN_ACTIVATION_BALANCE < rate →
        (replacementTarget state.validators.data (getCurrentEpoch state) bid).isSome →
        computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first ∧
        (max (state.earliestConsolidationEpoch electra) first).toNat + bid.toNat / rate.toNat +
          1 + remaining < 2 ^ 64 ∧ bid.toNat + rate.toNat ≤ 2 ^ 64) :
    ∃ after, applyTopUp config.PQ_FORK_EPOCH (getConsolidationChurnLimit config) state electra
      index amount = .ok after ∧
      (max (after.earliestConsolidationEpoch electra) first).toNat + remaining < 2 ^ 64 := by
  let balance := state.balances.data[index.toNat] + amount
  let credited := state.putBalance index.toNat bal balance
  have credit : increaseBalance state index amount = .ok credited :=
    increaseBalance_eq_ok_iff.mpr ⟨bal, funded, rfl⟩
  have read : getValidator credited index = .ok state.validators.data[index.toNat] := by
    simp [getValidator, credited, BeaconState.putBalance, idx]
  unfold applyTopUp
  simp only [credit, read, bind, Except.bind]
  split
  · rename_i candidate
    have readBalance : getBalance credited index = .ok balance := by
      simp [getBalance, credited, BeaconState.putBalance]
    obtain ⟨rate, _, rateOk, -⟩ := consolidationChurn_total (config := config) pq quotient
      within summed
    have rateCredit : getConsolidationChurnLimit config credited = .ok rate := rateOk
    obtain ⟨after, won, replaced, bound⟩ := replaceSmallest_total (state := credited)
      (forkEpoch := config.PQ_FORK_EPOCH) .fromReserve idx reserve (booking candidate rate rateOk)
    exact ⟨after, by simp only [readBalance, balance, rateCredit, replaced, pure, Except.pure],
      bound⟩
  · exact ⟨_, rfl, reserve⟩

/-- A reserve top-up consumes at most one capped bid's allowance out of the remaining entries. -/
theorem applyTopUp_total_of_input {config : Config} {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {first amount : UInt64} {n : Nat}
    (pq : .pq ≤ fork) (quotient : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0)
    (within : state.RegistryWithinLimit) (summed : effectiveBalanceSum state < 2 ^ 64)
    (idx : index.toNat < state.validators.data.size) (bal : index.toNat < state.balances.data.size)
    (funded : state.balances.data[index.toNat].toNat + amount.toNat < 2 ^ 64)
    {k : Nat}
    (allowance : (getMaxEffectiveBalance preset state.validators.data[index.toNat]).toNat /
      (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1 ≤ k)
    (room : (max (state.earliestConsolidationEpoch electra) first).toNat + (n+1)*k < 2^64)
    (book :
      let bid := min (roundToIncrement preset (state.balances.data[index.toNat] + amount))
        (getMaxEffectiveBalance preset state.validators.data[index.toNat])
      refillCandidate config.PQ_FORK_EPOCH state state.validators.data[index.toNat] →
      (replacementTarget state.validators.data (getCurrentEpoch state) bid).isSome →
      computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first ∧
        bid.toNat + max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (effectiveBalanceSum state) /
          config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat ≤ 2^64) :
    ∃ after, applyTopUp config.PQ_FORK_EPOCH (getConsolidationChurnLimit config) state electra
      index amount = .ok after ∧
      (max (after.earliestConsolidationEpoch electra) first).toNat + n*k < 2^64 := by
  rw [Nat.succ_mul] at room
  apply applyTopUp_total pq quotient within summed idx bal funded (by omega)
  dsimp only
  intro candidate rate computed enabled target
  obtain ⟨start, fits⟩ := book candidate target
  obtain ⟨total, totalOk, _, floor⟩ := getTotalActiveBalance_exists_ok within summed
  have upper : total.toNat ≤ max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
      (effectiveBalanceSum state) := by rcases floor with rfl | le <;> omega
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  simp only [getConsolidationChurnLimit, gloas, ↓reduceIte, totalOk, liftArith, divChecked,
    quotient, Except.mapError, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at computed
  subst rate
  let bid := min (roundToIncrement preset (state.balances.data[index.toNat] + amount))
      (getMaxEffectiveBalance preset state.validators.data[index.toNat])
  have cap := UInt64.le_iff_toNat_le.mp (show bid ≤ _ from Std.min_le_right ..)
  have enabledNat := UInt64.lt_iff_toNat_lt.mp enabled
  have cost := (Nat.div_le_div_right (c := (roundToIncrement preset
      (total / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT)).toNat) cap).trans
    (Nat.div_le_div_left (show preset.MIN_ACTIVATION_BALANCE.toNat + 1 ≤ _ by omega) (by omega))
  have rateBound := Nat.div_le_div_right (c := config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat) upper
  refine ⟨start, ?_, ?_⟩
  · change _ + bid.toNat / _ + 1 + n*k < _; omega
  · rw [toNat_roundToIncrement, UInt64.toNat_div]
    exact (Nat.add_le_add_left ((Nat.sub_le ..).trans rateBound) _).trans fits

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
