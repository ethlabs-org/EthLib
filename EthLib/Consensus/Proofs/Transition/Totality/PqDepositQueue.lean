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

/-- A seat books its balance on the consolidation churn, with room for later bookings.

The validator joins at the epoch of the booking, which the queue then holds as its earliest. -/
theorem moveToAttestingSet_total {config : Config} {state : BeaconState preset fork}
    (pq : .pq ≤ fork) {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {first churn amount : UInt64} {remaining : Nat}
    (start : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    (churnOk : getConsolidationChurnLimit config state = .ok churn)
    (inside : index.toNat < state.validators.data.size) (positive : 0 < churn.toNat)
    (room : (max (state.earliestConsolidationEpoch electra) first).toNat +
      amount.toNat / churn.toNat + 1 + remaining < 2 ^ 64)
    (balanceRoom : amount.toNat + churn.toNat ≤ 2 ^ 64) :
    ∃ after epoch, moveToAttestingSet config state pq index amount = .ok (after, epoch) ∧
      after.earliestConsolidationEpoch electra = epoch ∧ first ≤ epoch ∧
      epoch.toNat + remaining < 2 ^ 64 := by
  obtain ⟨epoch, left, booked⟩ := churnQueue_exists_ok
    (churnLeft := state.consolidationBalanceToConsume electra) positive (by omega :
      (max (state.earliestConsolidationEpoch electra) first).toNat +
        amount.toNat / churn.toNat + 1 < 2 ^ 64) balanceRoom
  obtain ⟨placed, spent, last⟩ := churnQueue_spend booked
  have placedNat := UInt64.le_iff_toNat_le.mp placed
  have nonneg := Nat.zero_le (amount.toNat / churn.toNat)
  have fits : epoch.toNat + remaining < 2 ^ 64 := by
    rcases last with same | below
    · rw [same]; omega
    · have step := epochs_le_div_add_one positive (Nat.le_refl churn.toNat)
          (epochs := epoch.toNat - (max (state.earliestConsolidationEpoch electra) first).toNat)
          (amount := amount.toNat) (by omega) below
      omega
  have later : first ≤ epoch := by
    rw [UInt64.toNat_max] at placedNat
    exact UInt64.le_iff_toNat_le.mpr (by omega)
  unfold moveToAttestingSet computeConsolidationEpochAndUpdateChurn
  simp only [start, churnOk, booked, liftArith, Except.mapError, bind, Except.bind, pure,
    Except.pure]
  simp only [getValidator, Array.getElem?_eq_getElem inside]
  split
  · simp only [BeaconState.setValidator, inside, ↓reduceDIte]
    exact ⟨_, epoch, rfl, rfl, later, fits⟩
  · exact ⟨_, epoch, rfl, rfl, later, fits⟩

/-- A replacement books the entering balance as a seat does, and ends a record of a seated
validator, which therefore has one. -/
theorem replaceAttestingValidator_total {config : Config} {state : BeaconState preset fork}
    (pq : .pq ≤ fork) {electra : .pectra ≤ fork} {replaced index : ValidatorIndex}
    {first churn amount : UInt64} {remaining : Nat}
    (seated : hasSeat state pq replaced = true)
    (start : computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first)
    (churnOk : getConsolidationChurnLimit config state = .ok churn)
    (inside : index.toNat < state.validators.data.size) (positive : 0 < churn.toNat)
    (room : (max (state.earliestConsolidationEpoch electra) first).toNat +
      amount.toNat / churn.toNat + 1 + remaining < 2 ^ 64)
    (balanceRoom : amount.toNat + churn.toNat ≤ 2 ^ 64) :
    ∃ after, replaceAttestingValidator config state pq replaced index amount = .ok after ∧
      (max (after.earliestConsolidationEpoch electra) first).toNat + remaining < 2 ^ 64 := by
  obtain ⟨moved, epoch, movedOk, booked, later, fits⟩ :=
    moveToAttestingSet_total pq (electra := electra) start churnOk inside positive room balanceRoom
  have records := (moveToAttestingSet_writes movedOk).2
  -- The replaced validator has a record, which the booking keeps.
  have held : ∃ r ∈ (state.attesterRecords pq).data, (r.validatorIndex == replaced) = true := by
    unfold hasSeat getAttesterRecord? at seated
    split at seated
    · rename_i r _ found _
      exact ⟨r, Array.mem_of_find?_eq_some found,
        Array.find?_some (p := fun x : AttesterRecord => x.validatorIndex == replaced) found⟩
    · cases seated
  obtain ⟨r, member, named⟩ := held
  have exists_ : ((moved.attesterRecords pq).data.findIdx?
      (·.validatorIndex == replaced)).isSome := by
    rw [Array.findIdx?_isSome, Array.any_eq_true]
    obtain ⟨i, bound, eq⟩ := Array.mem_iff_getElem.mp member
    refine ⟨i, by rw [records, Array.size_push]; omega, ?_⟩
    simp only [records, Array.getElem_push_lt bound, eq, named]
  obtain ⟨position, located⟩ := Option.isSome_iff_exists.mp exists_
  obtain ⟨entering, found⟩ : ∃ entering,
      getAttesterRecord? moved pq index = some entering := by
    unfold getAttesterRecord?
    apply Option.isSome_iff_exists.mp
    rw [Array.find?_isSome]
    exact ⟨_, by rw [records]; exact Array.mem_push_self, by simp⟩
  rw [replaceAttestingValidator_eq]
  simp only [movedOk, found, located, bind, Except.bind, pure, Except.pure]
  refine ⟨_, rfl, ?_⟩
  change (max (moved.earliestConsolidationEpoch electra) first).toNat + remaining < 2 ^ 64
  rw [booked, UInt64.toNat_max, Nat.max_eq_left (UInt64.le_iff_toNat_le.mp later)]
  exact fits
