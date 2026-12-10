module

public import EthLib.Consensus.Proofs.Transition.EpochUpdates
public import EthLib.Consensus.Transition.Withdrawals

/-!
# Proofs: the update of the effective balances succeeds

The update succeeds when each balance and each effective balance is below 2^63 Gwei.

The two bands of the preset must also be below 2^63 Gwei, as they are on mainnet and minimal.

The update leaves the balances unchanged.

Each validator keeps every field except its effective balance.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-- The cap of the update of one effective balance at a registry position, as the update reads it.

It is the largest effective balance of the validator.

From PQ an active validator without a seat has its own effective balance as its cap instead. -/
abbrev effectiveBalanceUpdateCap (state : BeaconState preset fork) (index : Nat)
    (validator : Validator) : Gwei :=
  if pq : .pq ≤ fork then effectiveBalanceCapOf state pq index.toUInt64 validator
  else withdrawalMaxEffectiveBalance preset fork validator

/-- The cap of an update is the effective balance of the validator or its largest one.

Before PQ it is the largest one. -/
theorem effectiveBalanceUpdateCap_cases (state : BeaconState preset fork) (index : Nat)
    (validator : Validator) :
    (effectiveBalanceUpdateCap state index validator = validator.effectiveBalance ∨
      effectiveBalanceUpdateCap state index validator =
        withdrawalMaxEffectiveBalance preset fork validator) ∧
    (fork < .pq → effectiveBalanceUpdateCap state index validator =
      withdrawalMaxEffectiveBalance preset fork validator) := by
  unfold effectiveBalanceUpdateCap
  refine ⟨?_, fun early => ?_⟩
  · split
    · rename_i pq
      have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
      unfold effectiveBalanceCapOf
      split
      · exact .inl rfl
      · exact .inr (by simp [withdrawalMaxEffectiveBalance, electra])
    · exact .inr rfl
  · exact dite_eq_right_of_eq_false (eq_false (Nat.not_le_of_lt early))

/-- What the cap of an update reads: the slot, the attester records and the exit epochs. -/
structure CapReads {fork : Fork} (s t : BeaconState preset fork) : Prop where
  slot : t.slot = s.slot
  records : t.attesterRecords = s.attesterRecords
  exits : ∀ k : Nat, (t.validators.data[k]?).map (fun v : Validator => v.exitEpoch) =
    (s.validators.data[k]?).map (fun v : Validator => v.exitEpoch)

/-- Two states with the same reads give every update the same cap. -/
theorem effectiveBalanceUpdateCap_congr {s t : BeaconState preset fork}
    (reads : CapReads s t) (index : Nat) (v : Validator) :
    effectiveBalanceUpdateCap t index v = effectiveBalanceUpdateCap s index v := by
  unfold effectiveBalanceUpdateCap
  split
  · rename_i pq
    have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp only [getCurrentEpoch, reads.slot]
    have seat : hasSeat t pq index.toUInt64 = hasSeat s pq index.toUInt64 := by
      have exit := reads.exits index.toUInt64.toNat
      unfold hasSeat getAttesterRecord?
      rw [reads.records, epoch]
      cases ht : t.validators.data[index.toUInt64.toNat]? <;>
        cases hs : s.validators.data[index.toUInt64.toNat]? <;>
        simp only [ht, hs, Option.map_none, Option.map_some, reduceCtorEq,
          Option.some.injEq] at exit ⊢
      cases Array.find? (fun x => x.validatorIndex == index.toUInt64)
        (s.attesterRecords pq).data <;> simp only [exit]
    simp only [effectiveBalanceCapOf, epoch, seat]
  · rfl

/-- The two bands of hysteresis of a preset are each below 2^63 Gwei.

A zero quotient or a zero increment also passes, though the division by it is undefined. -/
abbrev Preset.HysteresisBandsBelow (preset : Preset) : Prop :=
  (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT).toNat *
      preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat < 2 ^ 63 ∧
    (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT).toNat *
      preset.HYSTERESIS_UPWARD_MULTIPLIER.toNat < 2 ^ 63

/-- The bands of hysteresis of the mainnet preset are below 2^63 Gwei. -/
theorem Preset.hysteresisBandsBelow_mainnet : Preset.mainnet.HysteresisBandsBelow := by
  decide

/-- The bands of hysteresis of the minimal preset are below 2^63 Gwei. -/
theorem Preset.hysteresisBandsBelow_minimal : Preset.minimal.HysteresisBandsBelow := by
  decide

/-- An updated effective balance succeeds when each amount is below 2^63 Gwei. -/
private theorem updatedEffectiveBalance_exists_ok {largest balance effectiveBalance : Gwei}
    (bands : preset.HysteresisBandsBelow) (low : balance.toNat < 2 ^ 63)
    (old : effectiveBalance.toNat < 2 ^ 63) :
    ∃ result, updatedEffectiveBalance preset largest balance effectiveBalance = .ok result := by
  -- The update adds a band of hysteresis to each balance and to each effective balance.
  --
  -- Each sum is checked, so an amount near 2^64 Gwei can make the update fail.
  obtain ⟨down, up⟩ := bands
  have downOk := mulChecked_of_lt (Nat.lt_trans down (by decide))
  have upOk := mulChecked_of_lt (Nat.lt_trans up (by decide))
  have downNat := (mulChecked_ok_iff.mp downOk).2
  have upNat := (mulChecked_ok_iff.mp upOk).2
  have sumDown := addChecked_of_lt (a := balance)
    (b := preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT *
      preset.HYSTERESIS_DOWNWARD_MULTIPLIER) (by omega)
  have sumUp := addChecked_of_lt (a := effectiveBalance)
    (b := preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT *
      preset.HYSTERESIS_UPWARD_MULTIPLIER) (by omega)
  simp only [updatedEffectiveBalance, leavesBand, liftAccessor, liftArith, downOk, upOk, sumDown,
    sumUp, Except.mapError, bind, Except.bind, pure, Except.pure]
  split <;> rename_i heq <;> split at heq <;> simp_all

/-- An updated effective balance stays below 2^63 Gwei when the old one and the balance are. -/
private theorem updatedEffectiveBalance_lt {largest balance effectiveBalance result : Gwei}
    (low : balance.toNat < 2 ^ 63) (old : effectiveBalance.toNat < 2 ^ 63)
    (computed : updatedEffectiveBalance preset largest balance effectiveBalance = .ok result) :
    result.toNat < 2 ^ 63 :=
  Nat.lt_of_le_of_lt (updatedEffectiveBalance_le_max computed) (Nat.max_lt.mpr ⟨old, low⟩)

/-- The update of one effective balance keeps the balances, and the bound on effective balances.

The balances and the effective balances must be below 2^63 Gwei before. -/
private theorem updateEffectiveBalance_keeps {index : Nat}
    (balances : ∀ balance ∈ state.balances.data, balance.toNat < 2 ^ 63)
    (effective : ∀ validator ∈ state.validators.data, validator.effectiveBalance.toNat < 2 ^ 63)
    (computed : updateEffectiveBalance state index = .ok after) :
    after.balances = state.balances ∧
      ∀ validator ∈ after.validators.data, validator.effectiveBalance.toNat < 2 ^ 63 := by
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, balance, read, effectiveBalance, updated, set⟩ := computed
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨rfl, fun other member => ?_⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set (w := inside) member with old | rfl
  · exact effective other old
  · exact updatedEffectiveBalance_lt
      (balances _ (Array.mem_of_getElem? (getBalanceAt_eq_ok_iff.mp read)))
      (effective _ (Array.mem_of_getElem? (getValidatorAt_eq_ok_iff.mp found))) updated

/-- The update of one effective balance keeps the balances, and replaces one validator.

The new validator is the old one at the position, with its updated effective balance. -/
private theorem updateEffectiveBalance_ok {index : Nat}
    (computed : updateEffectiveBalance state index = .ok after) :
    after.balances = state.balances ∧ ∃ validator balance effectiveBalance,
      state.validators.data[index]? = some validator ∧
        state.balances.data[index]? = some balance ∧
        updatedEffectiveBalance preset (effectiveBalanceUpdateCap state index validator)
          balance validator.effectiveBalance = .ok effectiveBalance ∧
        ∀ j, after.validators.data[j]? = if index = j
          then some { validator with effectiveBalance } else state.validators.data[j]? := by
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, balance, read, effectiveBalance, updated, set⟩ := computed
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  refine ⟨rfl, validator, balance, effectiveBalance, getValidatorAt_eq_ok_iff.mp found,
    getBalanceAt_eq_ok_iff.mp read, updated, fun j => ?_⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set]

/-- One update keeps what the cap of every update reads. -/
private theorem updateEffectiveBalance_capReads {index : Nat}
    (computed : updateEffectiveBalance state index = .ok after) : CapReads state after := by
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨validator, found, balance, read, effectiveBalance, updated, set⟩ := computed
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldAt : state.validators.data[index]? = some validator := getValidatorAt_eq_ok_iff.mp found
  refine ⟨rfl, rfl, fun k => ?_⟩
  by_cases same : k = index
  · subst k
    simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, oldAt]
  · simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, Ne.symm same]

/-- The update of one effective balance succeeds at a position of the registry.

Every amount must be below 2^63 Gwei, and the registry must hold one balance per validator. -/
private theorem updateEffectiveBalance_exists_ok {index : Nat} (bands : preset.HysteresisBandsBelow)
    (matched : BalancesMatch state)
    (lt : index < state.validators.data.size)
    (balances : ∀ balance ∈ state.balances.data, balance.toNat < 2 ^ 63)
    (effective : ∀ validator ∈ state.validators.data, validator.effectiveBalance.toNat < 2 ^ 63) :
    ∃ after, updateEffectiveBalance state index = .ok after := by
  have balanceLt : index < state.balances.data.size := by
    unfold BalancesMatch at matched
    omega
  have found : getValidatorAt state index = .ok state.validators.data[index] := by
    rw [getValidatorAt_eq_ok_iff, Array.getElem?_eq_getElem lt]
  have read : getBalanceAt state index = .ok state.balances.data[index] := by
    rw [getBalanceAt_eq_ok_iff, Array.getElem?_eq_getElem balanceLt]
  obtain ⟨effectiveBalance, updated⟩ := updatedEffectiveBalance_exists_ok
    (largest := effectiveBalanceUpdateCap state index state.validators.data[index]) bands
    (balances _ (Array.getElem_mem balanceLt)) (effective _ (Array.getElem_mem lt))
  have set : state.setValidatorAt index
      { state.validators.data[index] with effectiveBalance } =
        .ok (state.putValidator index lt
          { state.validators.data[index] with effectiveBalance }) := by
    unfold BeaconState.setValidatorAt
    rw [dite_eq_left_of_eq_true (eq_true lt)]
  refine ⟨state.putValidator index lt
    { state.validators.data[index] with effectiveBalance }, ?_⟩
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok]
  exact ⟨_, found, _, read, _, updated, set⟩

/-- The update of the effective balances succeeds when every amount is below 2^63 Gwei.

The amounts are the balances, the effective balances and the two bands of the preset.

The registry must hold one balance for each validator. -/
theorem processEffectiveBalanceUpdates_total (bands : preset.HysteresisBandsBelow)
    (matched : BalancesMatch state)
    (balances : ∀ balance ∈ state.balances.data, balance.toNat < 2 ^ 63)
    (effective : ∀ validator ∈ state.validators.data, validator.effectiveBalance.toNat < 2 ^ 63) :
    ∃ after, processEffectiveBalanceUpdates state = .ok after := by
  unfold processEffectiveBalanceUpdates
  refine foldlM_exists_ok_of_invariant (fun current : BeaconState preset fork =>
      SameSizes state current ∧ current.balances = state.balances ∧
        ∀ validator ∈ current.validators.data, validator.effectiveBalance.toNat < 2 ^ 63)
    ?_ state ⟨SameSizes.refl state, rfl, effective⟩
  rintro current index member ⟨sizes, kept, bounded⟩
  have currentBalances : ∀ balance ∈ current.balances.data, balance.toNat < 2 ^ 63 :=
    kept ▸ balances
  obtain ⟨next, computed⟩ := updateEffectiveBalance_exists_ok bands
    (balancesMatch_of_sameSizes sizes matched)
    (by rw [sizes.1]; exact List.mem_range.mp member) currentBalances bounded
  obtain ⟨same, below⟩ := updateEffectiveBalance_keeps currentBalances bounded computed
  exact ⟨next, computed, sizes.trans (sameSizes_updateEffectiveBalance computed),
    same.trans kept, below⟩

/-- The update of the effective balances leaves the balances unchanged. -/
theorem processEffectiveBalanceUpdates_balances
    (computed : processEffectiveBalanceUpdates state = .ok after) :
    after.balances = state.balances := by
  unfold processEffectiveBalanceUpdates at computed
  exact foldlM_ok_rel (fun a b : BeaconState preset fork => b.balances = a.balances)
    (fun _ => rfl) (fun one two => two.trans one)
    (fun _ _ _ step => (updateEffectiveBalance_ok step).1) computed

/-- A successful pass finds a balance at each position of the registry. -/
theorem processEffectiveBalanceUpdates_owned
    (computed : processEffectiveBalanceUpdates state = .ok after) {index : Nat}
    {validator : Validator} (found : state.validators.data[index]? = some validator) :
    ∃ balance : Gwei, state.balances.data[index]? = some balance := by
  unfold processEffectiveBalanceUpdates at computed
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨middle, next, prefixOk, atIndex, -⟩ :=
    (foldlM_ok_steps (fun _ _ => True) (fun _ => trivial) (fun _ _ => trivial)
      (fun _ _ _ _ => trivial) computed).2 index (by simpa using inside)
  simp only [List.getElem_range] at atIndex
  have balances : middle.balances = state.balances :=
    foldlM_ok_rel (fun a b : BeaconState preset fork => b.balances = a.balances)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ step => (updateEffectiveBalance_ok step).1) prefixOk
  obtain ⟨-, -, amount, -, -, amountAt, -, -⟩ := updateEffectiveBalance_ok atIndex
  rw [balances] at amountAt
  exact ⟨amount, amountAt⟩

/-- A successful pass applies the scalar effective-balance update at each validator's index.

Its cap is the one that the pass reads at the fork, which at PQ can freeze the effective balance. -/
private theorem processEffectiveBalanceUpdates_effectiveBalance_eq_capped
    (computed : processEffectiveBalanceUpdates state = .ok after) {index : Nat}
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    {balance : Gwei} (owned : state.balances.data[index]? = some balance) :
    ∃ effectiveBalance : Gwei,
      after.validators.data[index]? = some { validator with effectiveBalance } ∧
        updatedEffectiveBalance preset (effectiveBalanceUpdateCap state index validator)
          balance validator.effectiveBalance = .ok effectiveBalance := by
  unfold processEffectiveBalanceUpdates at computed
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  -- The pass reaches this index after steps at different indices only.
  obtain ⟨middle, next, prefixOk, atIndex, -⟩ :=
    (foldlM_ok_steps (fun _ _ => True) (fun _ => trivial) (fun _ _ => trivial)
      (fun _ _ _ _ => trivial) computed).2 index (by simpa using inside)
  simp only [List.getElem_range] at atIndex
  have balances : middle.balances = state.balances :=
    foldlM_ok_rel (fun a b : BeaconState preset fork => b.balances = a.balances)
      (fun _ => rfl) (fun one two => two.trans one)
      (fun _ _ _ step => (updateEffectiveBalance_ok step).1) prefixOk
  -- The steps before keep what the cap reads.
  have middleReads : CapReads state middle :=
    foldlM_ok_rel (fun a b : BeaconState preset fork => CapReads a b)
      (fun _ => ⟨rfl, rfl, fun _ => rfl⟩)
      (fun one two => ⟨two.slot.trans one.slot, two.records.trans one.records,
        fun k => (two.exits k).trans (one.exits k)⟩)
      (fun _ _ _ step => updateEffectiveBalance_capReads step) prefixOk
  have notEarlier : ∀ j ∈ (List.range state.validators.data.size).take index, j ≠ index := by
    intro j member
    simp only [List.take_range, List.mem_range] at member
    omega
  have distinct : (((List.range state.validators.data.size).take index).map id).Nodup := by
    simpa only [List.map_id, List.take_range] using
      (List.nodup_range (n := min index state.validators.data.size))
  obtain ⟨-, untouched, -⟩ := foldlM_ok_pointwise (fun _ : BeaconState preset fork => True)
    (fun current => current.validators.data[index]?) id index (fun _ old => old) distinct
    (fun _ _ _ _ _ _ => trivial)
    (fun j _ current later _ step different => by
      obtain ⟨-, _, _, _, _, _, _, view⟩ := updateEffectiveBalance_ok step
      change j ≠ index at different
      simp only [view, different, ite_false])
    (fun j member _ _ _ _ same => absurd same (notEarlier j member)) trivial prefixOk
  obtain ⟨-, original, amount, effectiveBalance, originalAt, amountAt, scalar, -⟩ :=
    updateEffectiveBalance_ok atIndex
  rw [untouched notEarlier, found, Option.some.injEq] at originalAt
  subst original
  rw [balances, owned, Option.some.injEq] at amountAt
  subst amount
  rw [effectiveBalanceUpdateCap_congr middleReads] at scalar
  -- Distinct indices keep this result from being overwritten by a later step.
  let H : Nat → Option Validator → Option Validator := fun _ current => current.map fun old =>
    match updatedEffectiveBalance preset (effectiveBalanceUpdateCap state index old) balance
        old.effectiveBalance with
    | .ok effectiveBalance => { old with effectiveBalance }
    | .error _ => old
  obtain ⟨-, -, changed⟩ := foldlM_ok_pointwise
    (fun current => SameSizes state current ∧ current.balances = state.balances ∧
      CapReads state current)
    (fun current => current.validators.data[index]?) id index H
    (by simpa using List.nodup_range)
    (fun _ _ _ _ ⟨sizes, kept, reads⟩ step =>
      ⟨sizes.trans (sameSizes_updateEffectiveBalance step),
        (updateEffectiveBalance_ok step).1.trans kept,
        have two := updateEffectiveBalance_capReads step
        ⟨two.slot.trans reads.slot, two.records.trans reads.records,
          fun k => (two.exits k).trans (reads.exits k)⟩⟩)
    (fun j member current _ ⟨sizes, _⟩ step other => by
      obtain ⟨-, _, _, _, _, _, _, view⟩ := updateEffectiveBalance_ok step
      simp only [view, show j ≠ index from other, ite_false])
    (fun j member current _ ⟨sizes, kept, reads⟩ step same => by
      obtain ⟨-, old, read, _, located, owner, updated, view⟩ := updateEffectiveBalance_ok step
      rw [id] at same
      subst same
      rw [kept, owned, Option.some.injEq] at owner
      subst owner
      rw [effectiveBalanceUpdateCap_congr reads] at updated
      simp only [view, ite_true, located, H, Option.map_some, updated])
    ⟨SameSizes.refl state, rfl, ⟨rfl, rfl, fun _ => rfl⟩⟩ computed
  rw [changed index (List.mem_range.mpr inside) rfl, found]
  exact ⟨effectiveBalance, by simp only [H, Option.map_some, scalar], scalar⟩

/-- Before PQ, a successful pass applies the scalar effective-balance update at each index.

It uses the original validator and balance, and keeps every other field of that validator.

At PQ the cap of the update can freeze the effective balance, so this cap does not hold there. -/
theorem processEffectiveBalanceUpdates_effectiveBalance_eq (beforePq : fork < .pq)
    (computed : processEffectiveBalanceUpdates state = .ok after) {index : Nat}
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    {balance : Gwei} (owned : state.balances.data[index]? = some balance) :
    ∃ effectiveBalance : Gwei,
      after.validators.data[index]? = some { validator with effectiveBalance } ∧
        updatedEffectiveBalance preset (withdrawalMaxEffectiveBalance preset fork validator)
          balance validator.effectiveBalance = .ok effectiveBalance := by
  rw [← (effectiveBalanceUpdateCap_cases state index validator).2 beforePq]
  exact processEffectiveBalanceUpdates_effectiveBalance_eq_capped computed found owned

/-- A successful pass applies the scalar effective-balance update at each validator's index.

The cap is the one the update reads for the validator at the input of the pass.

From PQ an active validator without a seat has its own effective balance as its cap; otherwise
the cap is the largest effective balance of the fork. -/
theorem processEffectiveBalanceUpdates_effectiveBalance_eq_sweepCap
    (computed : processEffectiveBalanceUpdates state = .ok after) {index : Nat}
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    {balance : Gwei} (owned : state.balances.data[index]? = some balance) :
    ∃ effectiveBalance : Gwei,
      after.validators.data[index]? = some { validator with effectiveBalance } ∧
        updatedEffectiveBalance preset (effectiveBalanceUpdateCap state index validator)
          balance validator.effectiveBalance = .ok effectiveBalance :=
  processEffectiveBalanceUpdates_effectiveBalance_eq_capped computed found owned

/-- A successful pass applies the scalar effective-balance update at each validator's index.

Its cap is the largest effective balance of the validator, or from PQ, for an active validator
without a seat, its own effective balance. -/
theorem processEffectiveBalanceUpdates_effectiveBalance_eq_cap {fork : Fork}
    {state after : BeaconState preset fork}
    (computed : processEffectiveBalanceUpdates state = .ok after) {index : Nat}
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    {balance : Gwei} (owned : state.balances.data[index]? = some balance) :
    ∃ cap effectiveBalance : Gwei,
      (cap = validator.effectiveBalance ∨
        cap = withdrawalMaxEffectiveBalance preset fork validator) ∧
      (fork < .pq → cap = withdrawalMaxEffectiveBalance preset fork validator) ∧
      after.validators.data[index]? = some { validator with effectiveBalance } ∧
      updatedEffectiveBalance preset cap balance validator.effectiveBalance =
        .ok effectiveBalance := by
  obtain ⟨effectiveBalance, read, updated⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance_eq_sweepCap computed found owned
  have cases := effectiveBalanceUpdateCap_cases state index validator
  exact ⟨_, effectiveBalance, cases.1, cases.2, read, updated⟩

/-- After the update, each validator keeps every field except its effective balance.

The new effective balance is the old one, or at most the balance.

In the second case it is also at most the largest effective balance of the validator.

The largest value is that of the fork, which from Electra depends on the credentials.

The theorem holds before PQ, where no cap freezes the effective balance. -/
theorem processEffectiveBalanceUpdates_effectiveBalance (beforePq : fork < .pq)
    (computed : processEffectiveBalanceUpdates state = .ok after) {index : Nat}
    {validator : Validator} (found : state.validators.data[index]? = some validator)
    {balance : Gwei} (owned : state.balances.data[index]? = some balance) :
    ∃ effectiveBalance : Gwei,
      after.validators.data[index]? = some { validator with effectiveBalance } ∧
        (effectiveBalance = validator.effectiveBalance ∨
          effectiveBalance ≤ balance ∧
            effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork validator) := by
  obtain ⟨effectiveBalance, updated, computed⟩ :=
    processEffectiveBalanceUpdates_effectiveBalance_eq beforePq computed found owned
  exact ⟨effectiveBalance, updated, updatedEffectiveBalance_eq_or_le computed⟩

/-! ## The update reads only the registry and the balances -/

/-- The update of one effective balance reads the registry and the balances.

From PQ its cap also reads the slot and the attester records.

It writes only the registry.

So it runs the same on any state that carries the same registry and balances, slot and records. -/
theorem updateEffectiveBalance_transplant {index : Nat} (other : BeaconState preset fork)
    (reads : .pq ≤ fork → other.slot = state.slot ∧ other.attesterRecords = state.attesterRecords)
    (computed : updateEffectiveBalance state index = .ok after) :
    updateEffectiveBalance
        { other with validators := state.validators, balances := state.balances } index =
      .ok { other with validators := after.validators, balances := after.balances } := by
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at computed ⊢
  obtain ⟨validator, found, balance, read, effectiveBalance, updated, set⟩ := computed
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  -- The cap reads the same slot, records and exit epochs on both states.
  have same : effectiveBalanceUpdateCap
      { other with validators := state.validators, balances := state.balances } index validator =
        effectiveBalanceUpdateCap state index validator := by
    by_cases pq : .pq ≤ fork
    · obtain ⟨slot, records⟩ := reads pq
      exact effectiveBalanceUpdateCap_congr (s := state)
        (t := { other with validators := state.validators, balances := state.balances })
        ⟨slot, records, fun _ => rfl⟩ index validator
    · simp only [effectiveBalanceUpdateCap, pq, ↓reduceDIte]
  simp only [effectiveBalanceUpdateCap] at same
  rw [← same] at updated
  refine ⟨validator, getValidatorAt_eq_ok_iff.mpr (getValidatorAt_eq_ok_iff.mp found), balance,
    getBalanceAt_eq_ok_iff.mpr (getBalanceAt_eq_ok_iff.mp read), effectiveBalance, updated, ?_⟩
  simp only [BeaconState.setValidatorAt, inside, ↓reduceDIte, BeaconState.putValidator]

private theorem foldlM_updateEffectiveBalance_transplant (other : BeaconState preset fork) :
    ∀ {indices : List Nat} {state after : BeaconState preset fork},
      (.pq ≤ fork → other.slot = state.slot ∧ other.attesterRecords = state.attesterRecords) →
      indices.foldlM updateEffectiveBalance state = .ok after →
      indices.foldlM updateEffectiveBalance
          { other with validators := state.validators, balances := state.balances } =
        .ok { other with validators := after.validators, balances := after.balances } := by
  intro indices
  induction indices with
  | nil =>
    intro state after _ computed
    cases computed
    rfl
  | cons index rest ih =>
    intro state after same computed
    rw [List.foldlM_cons] at computed ⊢
    obtain ⟨middle, step, folded⟩ := bind_ok_iff.mp computed
    rw [updateEffectiveBalance_transplant other same step]
    have reads := updateEffectiveBalance_capReads step
    exact ih (fun pq => ⟨(same pq).1.trans reads.slot.symm,
      (same pq).2.trans reads.records.symm⟩) folded

/-- The update of the effective balances runs alike on states with equal registries and balances.

From PQ the states must also have the same slot and attester records, which the cap reads;
before PQ that premise holds by the fork.

On the second state it changes only the registry, to the registry of the first result. -/
theorem processEffectiveBalanceUpdates_congr {other : BeaconState preset fork}
    (validators : other.validators = state.validators) (balances : other.balances = state.balances)
    (reads : .pq ≤ fork → other.slot = state.slot ∧ other.attesterRecords = state.attesterRecords)
    (computed : processEffectiveBalanceUpdates state = .ok after) :
    processEffectiveBalanceUpdates other = .ok { other with validators := after.validators } := by
  have same : other =
      { other with validators := state.validators, balances := state.balances } := by
    rw [← validators, ← balances]
  have kept : { other with validators := after.validators } =
      { other with validators := after.validators, balances := after.balances } := by
    rw [processEffectiveBalanceUpdates_balances computed, ← balances]
  unfold processEffectiveBalanceUpdates at computed ⊢
  rw [kept, same]
  exact foldlM_updateEffectiveBalance_transplant other reads computed

end EthLib.Consensus
