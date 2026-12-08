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
  unfold replaceAttestingValidator
  simp only [movedOk, found, located, bind, Except.bind, pure, Except.pure]
  refine ⟨_, rfl, ?_⟩
  change (max (moved.earliestConsolidationEpoch electra) first).toNat + remaining < 2 ^ 64
  rw [booked, UInt64.toNat_max, Nat.max_eq_left (UInt64.le_iff_toNat_le.mp later)]
  exact fits

/-- The smallest choice keeps one of the entries that it reads, or its start. -/
private theorem foldl_smallest_mem :
    ∀ (entries : List (ValidatorIndex × Gwei)) (init : Option (ValidatorIndex × Gwei))
      (result : ValidatorIndex × Gwei),
      entries.foldl (fun best entry =>
        match best with
        | none => some entry
        | some old =>
          if entry.2 < old.2 || (entry.2 == old.2 && old.1 < entry.1) then some entry else best)
        init = some result →
      result ∈ entries ∨ init = some result
  | [], _, _, done => .inr done
  | e :: rest, init, result, done => by
    rcases foldl_smallest_mem rest _ result done with member | start
    · exact .inl (List.mem_cons_of_mem _ member)
    · cases init with
      | none => cases start; exact .inl List.mem_cons_self
      | some old =>
        dsimp only at start
        split at start
        · cases start; exact .inl List.mem_cons_self
        · exact .inr start

/-- A replacement needs room for a booking only if the churn of consolidations passes the
activation balance. -/
theorem replaceSmallestAttestingValidator_total {config : Config}
    {state : BeaconState preset fork} (pq : .pq ≤ fork) {electra : .pectra ≤ fork}
    {index : ValidatorIndex} {first churn amount : UInt64} {remaining : Nat}
    (churnOk : getConsolidationChurnLimit config state = .ok churn)
    (inside : index.toNat < state.validators.data.size)
    (reserve : (max (state.earliestConsolidationEpoch electra) first).toNat + remaining < 2 ^ 64)
    (booking : preset.MIN_ACTIVATION_BALANCE < churn →
      computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first ∧
      (max (state.earliestConsolidationEpoch electra) first).toNat + amount.toNat / churn.toNat
        + 1 + remaining < 2 ^ 64 ∧ amount.toNat + churn.toNat ≤ 2 ^ 64) :
    ∃ after won,
      replaceSmallestAttestingValidator config state pq index amount = .ok (after, won) ∧
      (max (after.earliestConsolidationEpoch electra) first).toNat + remaining < 2 ^ 64 := by
  -- Each replaceable validator is in the registry, so the balances of all of them read.
  obtain ⟨pairs, mapped⟩ := mapM_exists_ok (xs := getReplaceableValidatorIndices state pq)
    (f := fun holder : ValidatorIndex => (do
      return (holder, (← getValidator state holder).effectiveBalance) :
        Except AccessorError (ValidatorIndex × Gwei))) (fun holder member => by
      obtain ⟨-, -, v, found, -⟩ := mem_getReplaceableValidatorIndices member
      exact ⟨(holder, v.effectiveBalance), by
        simp [getValidator, found, bind, Except.bind, pure, Except.pure]⟩)
  unfold replaceSmallestAttestingValidator
  simp only [churnOk, bind, Except.bind]
  split
  · exact ⟨_, _, rfl, reserve⟩
  rename_i enabled
  have mapped' := mapped
  simp only [bind, Except.bind] at mapped'
  simp only [mapped']
  split
  · rename_i smallest smallestBalance chosen
    split
    · exact ⟨_, _, rfl, reserve⟩
    -- The chosen entry belongs to a seated validator.
    have member := (foldl_smallest_mem pairs none _ chosen).resolve_right (by simp)
    obtain ⟨holder, held, made⟩ := mapM_ok_mem mapped _ member
    obtain ⟨v, -, made⟩ := bind_ok_iff.mp made
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at made
    obtain ⟨rfl, -⟩ := made
    have seated := (mem_getReplaceableValidatorIndices held).2.1
    have open_ := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp enabled)
    obtain ⟨start, room, balanceRoom⟩ := booking (UInt64.not_le.mp enabled)
    obtain ⟨after, replacedOk, bound⟩ := replaceAttestingValidator_total pq
      (electra := electra) seated start churnOk inside (by omega) room balanceRoom
    exact ⟨after, true, by simp only [replacedOk, pure, Except.pure], bound⟩
  · exact ⟨_, _, rfl, reserve⟩

/-- A top-up consumes at most one seat's allowance out of the remaining entries.

The seat balance is the larger of the effective balance and the capped balance after credit.

The active total, and so the churn that it reads, is bounded by a given number. -/
theorem applyTopUp_total_of_active {config : Config} {state : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {first amount : UInt64} {n : Nat}
    (pq : .pq ≤ fork) (quotient : config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT ≠ 0)
    (within : state.RegistryWithinLimit) (summed : effectiveBalanceSum state < 2 ^ 64)
    (idx : index.toNat < state.validators.data.size) (bal : index.toNat < state.balances.data.size)
    (funded : state.balances.data[index.toNat].toNat + amount.toNat < 2 ^ 64)
    {k : Nat} {R : Nat}
    -- The active total of the registry is at most `R`.
    (active : ∀ total, getTotalActiveBalance state = .ok total → total.toNat ≤ R)
    (allowance :
      let v := state.validators.data[index.toNat]
      (max v.effectiveBalance (min (roundToIncrement preset
        (state.balances.data[index.toNat] + amount)) (getMaxEffectiveBalance preset v))).toNat /
        (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1 ≤ k)
    (room : (max (state.earliestConsolidationEpoch electra) first).toNat + (n + 1) * k < 2 ^ 64)
    (book :
      let v := state.validators.data[index.toNat]
      computeActivationExitEpoch preset (getCurrentEpoch state) = .ok first ∧
        (max v.effectiveBalance (min (roundToIncrement preset
          (state.balances.data[index.toNat] + amount)) (getMaxEffectiveBalance preset v))).toNat +
          R / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat ≤ 2 ^ 64) :
    ∃ after, applyTopUp config state pq index amount = .ok after ∧
      (max (after.earliestConsolidationEpoch electra) first).toNat + n * k < 2 ^ 64 := by
  rw [Nat.succ_mul] at room
  let v := state.validators.data[index.toNat]
  let balance := state.balances.data[index.toNat] + amount
  let credited := state.putBalance index.toNat bal balance
  let seat := max v.effectiveBalance (min (roundToIncrement preset balance)
    (getMaxEffectiveBalance preset v))
  have credit : increaseBalance state index amount = .ok credited :=
    increaseBalance_eq_ok_iff.mpr ⟨bal, funded, rfl⟩
  have seatOk : getSeatEffectiveBalance credited index = .ok seat := by
    simp [getSeatEffectiveBalance, getValidator, getBalance, credited, BeaconState.putBalance,
      idx, seat, v, balance, roundToIncrement, bind, Except.bind, pure, Except.pure]
  obtain ⟨rate, total, rateOk, -⟩ := consolidationChurn_total (config := config) pq quotient
    within summed
  have rateCredit : getConsolidationChurnLimit config credited = .ok rate := rateOk
  unfold applyTopUp
  simp only [credit, bind, Except.bind]
  split
  swap
  · refine ⟨_, rfl, ?_⟩
    change (max (state.earliestConsolidationEpoch electra) first).toNat + _ < _
    omega
  simp only [seatOk]
  obtain ⟨after, won, replaced, bound⟩ := replaceSmallestAttestingValidator_total
    (state := credited) (amount := seat) (remaining := n * k) pq (electra := electra) rateCredit
    idx (by change (max (state.earliestConsolidationEpoch electra) first).toNat + _ < _; omega)
    (by
      intro enabled
      obtain ⟨start, fits⟩ := book
      obtain ⟨total, totalOk, _, _⟩ := getTotalActiveBalance_exists_ok within summed
      have upper : total.toNat ≤ R := active total totalOk
      have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
      have computed := rateOk
      simp only [getConsolidationChurnLimit, gloas, ↓reduceIte, totalOk, liftArith, divChecked,
        quotient, Except.mapError, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at computed
      subst rate
      have enabledNat := UInt64.lt_iff_toNat_lt.mp enabled
      have cost := Nat.div_le_div_left (a := seat.toNat) (show
        preset.MIN_ACTIVATION_BALANCE.toNat + 1 ≤ (roundToIncrement preset
          (total / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT)).toNat by omega) (by omega)
      have rateBound :=
        Nat.div_le_div_right (c := config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat) upper
      refine ⟨start, ?_, ?_⟩
      · change (max (state.earliestConsolidationEpoch electra) first).toNat + seat.toNat / _ + 1 +
          n * k < _
        have charge : seat.toNat / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1 ≤ k :=
          allowance
        omega
      · rw [toNat_roundToIncrement, UInt64.toNat_div]
        exact (Nat.add_le_add_left ((Nat.sub_le ..).trans rateBound) _).trans fits)
  exact ⟨after, by simp only [replaced, pure, Except.pure], bound⟩
