module

public import EthLib.Consensus.Proofs.Transition.Requests
public import EthLib.Consensus.Proofs.Transition.Totality.Bound

/-!
# Proofs: pending consolidations succeed under bounds

Each consolidation debits at most its source balance before it credits the target.

The sum of all balances below `2^64` therefore leaves room for that credit.

This also covers a source and target with the same index.

The queue indices must be in the registry, with one balance per validator.

Room for the next epoch then excludes every error of the pending-consolidation step.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-- Each balance is at most the sum of the balances. -/
theorem balance_le_balanceSum (state : BeaconState preset fork) {i : Nat}
    (inside : i < state.balances.data.size) :
    (state.balances.data[i]).toNat ≤ balanceSum state := by
  apply List.single_le_sum (fun _ _ => Nat.zero_le _)
  exact List.mem_map.mpr ⟨state.balances.data[i], by simp, rfl⟩

private theorem moveBalance_exists_ok (state : BeaconState preset fork)
    (source target : ValidatorIndex) (amount balance : Gwei)
    (sourceRead : getBalance state source = .ok balance) (bounded : amount ≤ balance)
    (targetInside : target.toNat < state.balances.data.size)
    (budget : balanceSum state < 2 ^ 64) :
    ∃ after, (do
      let lowered ← decreaseBalance state source amount
      increaseBalance lowered target amount) = .ok after ∧
      SameSizes state after ∧ after.validators = state.validators ∧
      balanceSum after = balanceSum state := by
  obtain ⟨sourceInside, -⟩ :=
    Array.getElem?_eq_some_iff.mp (getBalance_eq_ok_iff.mp sourceRead)
  let lowered := state.putBalance source.toNat sourceInside
    (saturatingSub state.balances.data[source.toNat] amount)
  have down : decreaseBalance state source amount = .ok lowered :=
    decreaseBalance_eq_ok_iff.mpr ⟨sourceInside, rfl⟩
  have size := sameSizes_decreaseBalance down
  have targetLowered : target.toNat < lowered.balances.data.size := by
    rw [size.2]
    exact targetInside
  have taken := balanceSum_decreaseBalance sourceRead bounded down
  have targetBound := balance_le_balanceSum lowered targetLowered
  -- After the debit, any target balance plus the moved amount fits the original sum.
  have fits : lowered.balances.data[target.toNat].toNat + amount.toNat < 2 ^ 64 := by omega
  let after := lowered.putBalance target.toNat targetLowered
    (lowered.balances.data[target.toNat] + amount)
  have up : increaseBalance lowered target amount = .ok after :=
    increaseBalance_eq_ok_iff.mpr ⟨targetLowered, fits, rfl⟩
  have given := balanceSum_increaseBalance up
  refine ⟨after, ?_, size.trans (sameSizes_increaseBalance up),
    (increaseBalance_validators up).trans (decreaseBalance_validators down), ?_⟩
  · simp only [down, up, bind, Except.bind]
  · omega

/-- From PQ each effective balance is within its cap law, and that bound fits beside the sum.

The frozen raise of a target then has room. -/
private def FrozenRoom (state : BeaconState preset fork) : Prop :=
  .pq ≤ fork → ∀ v ∈ state.validators.data,
    v.effectiveBalance ≤ capBoundAt preset fork v ∧
      (capBoundAt preset fork v).toNat + balanceSum state < 2 ^ 64

/-- From PQ the frozen raise succeeds with room, and keeps the balances, the size of the registry
and the room. -/
private theorem increaseFrozen_exists_ok (pq : .pq ≤ fork) (state : BeaconState preset fork)
    (target : ValidatorIndex) (amount : Gwei)
    (inside : target.toNat < state.validators.data.size)
    (enough : amount.toNat ≤ balanceSum state) (room : FrozenRoom state) :
    ∃ after, increaseFrozenEffectiveBalance state pq target amount = .ok after ∧
      after.balances = state.balances ∧
      after.validators.data.size = state.validators.data.size ∧ FrozenRoom after := by
  let v := state.validators.data[target.toNat]
  have found : getValidator state target = .ok v := by
    simp [getValidator, Array.getElem?_eq_getElem inside, v]
  obtain ⟨capped, fitsMax⟩ := room pq v (Array.getElem_mem inside)
  have fits : v.effectiveBalance.toNat + amount.toNat < 2 ^ 64 := by
    have := UInt64.le_iff_toNat_le.mp capped
    omega
  unfold increaseFrozenEffectiveBalance
  simp only [found, bind, Except.bind, pure, Except.pure]
  split
  · exact ⟨state, rfl, rfl, rfl, room⟩
  split
  · exact ⟨state, rfl, rfl, rfl, room⟩
  simp only [liftArith, addChecked_of_lt fits, Except.mapError]
  rw [setValidator_eq_setValidatorAt]
  unfold BeaconState.setValidatorAt
  simp only [inside, ↓reduceDIte]
  refine ⟨_, rfl, rfl, by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set], ?_⟩
  intro _ u member
  have sum : balanceSum (state.putValidator target.toNat inside
      { v with effectiveBalance :=
          (min (v.effectiveBalance + amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT)
            (withdrawalMaxEffectiveBalance preset fork v)) }) =
      balanceSum state := rfl
  rw [sum]
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set member with old | rfl
  · exact room pq u old
  · -- The raise writes only the effective balance, so the bound is that of `v`.
    rw [capBoundAt_congr (w := { v with effectiveBalance := _ }) rfl rfl]
    exact ⟨UInt64.le_trans Std.min_le_right (withdrawalMaxEffectiveBalance_le_capBoundAt v),
      fitsMax⟩

private theorem passPendingConsolidations_exists_ok (nextEpoch : Epoch)
    (consolidations : List PendingConsolidation) :
    ∀ (state : BeaconState preset fork), BalancesMatch state →
      balanceSum state < 2 ^ 64 →
      (∀ consolidation ∈ consolidations,
        consolidation.sourceIndex.toNat < state.validators.data.size ∧
          consolidation.targetIndex.toNat < state.validators.data.size) →
      FrozenRoom state →
      ∃ result, passPendingConsolidations nextEpoch state consolidations = .ok result := by
  induction consolidations with
  | nil => intro state _ _ _ _; exact ⟨(state, 0), rfl⟩
  | cons consolidation rest ih =>
    intro state matched budget inside room
    have indices := inside consolidation List.mem_cons_self
    let source := state.validators.data[consolidation.sourceIndex.toNat]
    have found : getValidator state consolidation.sourceIndex = .ok source := by
      simp [getValidator, Array.getElem?_eq_getElem indices.1, source]
    have restInside : ∀ consolidation ∈ rest,
        consolidation.sourceIndex.toNat < state.validators.data.size ∧
          consolidation.targetIndex.toNat < state.validators.data.size :=
      fun c member => inside c (List.mem_cons_of_mem _ member)
    by_cases slashed : source.slashed = true
    · obtain ⟨result, passed⟩ := ih state matched budget restInside room
      refine ⟨(result.1, result.2 + 1), ?_⟩
      simp [passPendingConsolidations, found, slashed, liftAccessor, Except.mapError,
        bind, Except.bind, pure, Except.pure, passed]
    · have notSlashed : source.slashed = false := by simpa using slashed
      by_cases early : nextEpoch < source.withdrawableEpoch
      · exact ⟨(state, 0), by simp [passPendingConsolidations, found, notSlashed,
          early, liftAccessor, Except.mapError, bind, Except.bind, pure, Except.pure]⟩
      · have sourceInside : consolidation.sourceIndex.toNat < state.balances.data.size := by
          unfold BalancesMatch at matched
          omega
        let balance := state.balances.data[consolidation.sourceIndex.toNat]
        have read : getBalance state consolidation.sourceIndex = .ok balance := by
          simp [getBalance, Array.getElem?_eq_getElem sourceInside, balance]
        obtain ⟨after, moved, sizes, validators, total⟩ := moveBalance_exists_ok state
          consolidation.sourceIndex consolidation.targetIndex (min balance source.effectiveBalance)
          balance read Std.min_le_left (by unfold BalancesMatch at matched; omega) budget
        -- The transfer keeps the registry and the balance sum, so it keeps the room.
        have roomAfter : FrozenRoom after := by
          intro pq u member
          rw [total]
          exact room pq u (by rwa [validators] at member)
        have enough : (min balance source.effectiveBalance).toNat ≤ balanceSum after := by
          rw [total]
          exact Nat.le_trans (UInt64.le_iff_toNat_le.mp Std.min_le_left)
            (balance_le_balanceSum state sourceInside)
        have targetInside : consolidation.targetIndex.toNat < after.validators.data.size := by
          rw [validators]
          exact indices.2
        -- From PQ the frozen raise of the target follows, and it has room.
        obtain ⟨stepped, steppedOk, steppedSame, steppedMatched, steppedSum, steppedSize,
            steppedRoom⟩ :
            ∃ stepped, (∀ pq : .pq ≤ fork, increaseFrozenEffectiveBalance after pq
              consolidation.targetIndex (min balance source.effectiveBalance) = .ok stepped) ∧
              (¬ .pq ≤ fork → stepped = after) ∧ BalancesMatch stepped ∧
              balanceSum stepped = balanceSum state ∧
              stepped.validators.data.size = state.validators.data.size ∧ FrozenRoom stepped := by
          by_cases pq : .pq ≤ fork
          · obtain ⟨stepped, ok, balances, size, kept⟩ := increaseFrozen_exists_ok pq after
              consolidation.targetIndex _ targetInside enough roomAfter
            refine ⟨stepped, fun _ => ok, fun early => absurd pq early, ?_, ?_, ?_, kept⟩
            · have := balancesMatch_of_sameSizes sizes matched
              unfold BalancesMatch at this ⊢
              rw [balances, size, this]
            · simp only [balanceSum, balances]
              exact total
            · rw [size, validators]
          · exact ⟨after, fun late => absurd late pq, fun _ => rfl,
              balancesMatch_of_sameSizes sizes matched, total, by rw [validators], roomAfter⟩
        obtain ⟨result, passed⟩ := ih stepped steppedMatched (by rwa [steppedSum])
          (by simpa only [steppedSize] using restInside) steppedRoom
        refine ⟨(result.1, result.2 + 1), ?_⟩
        simp only [passPendingConsolidations, found, liftAccessor, Except.mapError,
          bind, Except.bind, notSlashed, Bool.false_eq_true, ↓reduceIte, early, read]
        cases lowered : decreaseBalance state consolidation.sourceIndex
            (min balance source.effectiveBalance) with
        | error error => simp [lowered, bind, Except.bind] at moved
        | ok lower =>
          have raised : increaseBalance lower consolidation.targetIndex
              (min balance source.effectiveBalance) = .ok after := by
            simpa [lowered, bind, Except.bind] using moved
          by_cases pq : .pq ≤ fork
          · simp [raised, pq, steppedOk pq, passed, pure, Except.pure]
          · obtain rfl := steppedSame pq
            simp [raised, pq, passed, pure, Except.pure]

/-- From Electra, pending consolidations succeed under index and balance bounds.

The registry has one balance per validator, and the sum of those balances is below `2^64`.

Both indices of every queued consolidation must be in that registry.

The current epoch plus one must fit in 64 bits.

From PQ the pass raises the effective balance of a target without a seat (spec 42111688b).

Each effective balance must then be within its cap law `capBoundAt`.

That bound must fit beside the balance sum. -/
theorem processPendingConsolidations_total (state : BeaconState preset fork)
    (electra : .pectra ≤ fork) (matched : BalancesMatch state)
    (budget : balanceSum state < 2 ^ 64)
    (inside : ∀ consolidation ∈ (state.pendingConsolidations electra).data,
      consolidation.sourceIndex.toNat < state.validators.data.size ∧
        consolidation.targetIndex.toNat < state.validators.data.size)
    (fits : (getCurrentEpoch state).toNat + 1 < 2 ^ 64)
    (room : .pq ≤ fork → ∀ v ∈ state.validators.data,
      v.effectiveBalance ≤ capBoundAt preset fork v ∧
        (capBoundAt preset fork v).toNat + balanceSum state < 2 ^ 64) :
    ∃ after, processPendingConsolidations state electra = .ok after := by
  have next : addChecked (getCurrentEpoch state) 1 = .ok (getCurrentEpoch state + 1) :=
    addChecked_of_lt (by simpa using fits)
  obtain ⟨⟨after, read⟩, passed⟩ := passPendingConsolidations_exists_ok
    (getCurrentEpoch state + 1) (state.pendingConsolidations electra).data.toList state matched
    budget (by simpa using inside) room
  simp only [processPendingConsolidations, next, liftAccessor, liftArith, Except.mapError,
    bind, Except.bind, passed]
  exact ⟨_, rfl⟩

/-! ## The effective balances of a pass -/

/-- The amounts that a pass over pending consolidations moves, replayed beside the pass.

Each is `min(b, e)` of its source, read when the pass reaches that consolidation. A chain of
consolidations can move one balance twice, and then counts it twice. -/
def passMoved (nextEpoch : Epoch) (state : BeaconState preset fork) :
    List PendingConsolidation → Except TransitionError Nat
  | [] => pure 0
  | consolidation :: rest => do
    let source ← liftAccessor (getValidator state consolidation.sourceIndex)
    if source.slashed then passMoved nextEpoch state rest
    else if nextEpoch < source.withdrawableEpoch then pure 0
    else
      let balance ← liftAccessor (getBalance state consolidation.sourceIndex)
      let moved := min balance source.effectiveBalance
      let lowered ← liftAccessor (decreaseBalance state consolidation.sourceIndex moved)
      let raised ← liftAccessor (increaseBalance lowered consolidation.targetIndex moved)
      let stepped ← if pq : .pq ≤ fork then
          liftAccessor (increaseFrozenEffectiveBalance raised pq consolidation.targetIndex moved)
        else pure raised
      return moved.toNat + (← passMoved nextEpoch stepped rest)

private theorem sum_set_add' : ∀ {l : List Nat} {i : Nat}, i < l.length → ∀ x : Nat,
    (l.set i x).sum + l[i]! = l.sum + x
  | [], _, inside, _ => absurd inside (Nat.not_lt_zero _)
  | a :: l, 0, _, x => by simp; omega
  | a :: l, i + 1, inside, x => by
    have := sum_set_add' (l := l) (i := i) (by simpa using inside) x
    simp at this ⊢
    omega

/-- From PQ the frozen raise lifts the sum of the effective balances by at most its amount. -/
private theorem increaseFrozen_effectiveBalanceSum_le {pq : .pq ≤ fork} {index : ValidatorIndex}
    {amount : Gwei} {state after : BeaconState preset fork}
    (computed : increaseFrozenEffectiveBalance state pq index amount = .ok after) :
    effectiveBalanceSum after ≤ effectiveBalanceSum state + amount.toNat := by
  unfold increaseFrozenEffectiveBalance at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  split at computed
  · cases computed
  rename_i v found
  split at computed
  · cases computed
    omega
  split at computed
  · cases computed
    omega
  split at computed
  · cases computed
  rename_i sum summed
  rw [liftArith, mapError_ok_iff, addChecked_ok_iff] at summed
  obtain ⟨inside, rfl⟩ := setValidator_ok computed
  have read := getValidator_eq_ok_iff.mp found
  have stored : state.validators.data[index.toNat] = v := by
    rw [Array.getElem?_eq_getElem inside] at read
    exact Option.some.inj read
  -- The new effective balance is at most the old one plus the amount.
  have raisedLe : (min (sum - amount % preset.EFFECTIVE_BALANCE_INCREMENT)
      (withdrawalMaxEffectiveBalance preset fork v)).toNat ≤
        v.effectiveBalance.toNat + amount.toNat := by
    have small : (amount % preset.EFFECTIVE_BALANCE_INCREMENT).toNat ≤ sum.toNat := by
      rw [UInt64.toNat_mod, summed.2]
      exact Nat.le_trans (Nat.mod_le _ _) (Nat.le_add_left _ _)
    have below := UInt64.le_iff_toNat_le.mp
      (Std.min_le_left (a := sum - amount % preset.EFFECTIVE_BALANCE_INCREMENT)
        (b := withdrawalMaxEffectiveBalance preset fork v))
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr small), summed.2] at below
    omega
  have changed := sum_set_add' (l := state.validators.data.toList.map (·.effectiveBalance.toNat))
    (i := index.toNat) (by simpa using inside)
    (min (sum - amount % preset.EFFECTIVE_BALANCE_INCREMENT)
      (withdrawalMaxEffectiveBalance preset fork v)).toNat
  unfold effectiveBalanceSum BeaconState.putValidator
  simp only [Serialization.Ssz.RootedForkList.data_set, Array.toList_set, List.map_set]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
    Array.getElem?_eq_getElem inside, stored, Option.map_some, Option.getD_some] at changed
  omega

/-- A successful pass raises the sum of the effective balances by at most the amounts it moves.

Before PQ it keeps the sum. From PQ each frozen raise of a target is at most the amount that its
consolidation moves, read from its source at that step. -/
theorem passPendingConsolidations_effectiveBalanceSum_le {nextEpoch : Epoch} :
    ∀ {consolidations : List PendingConsolidation} {state : BeaconState preset fork}
      {result : BeaconState preset fork × Nat},
      passPendingConsolidations nextEpoch state consolidations = .ok result →
      ∃ moved, passMoved nextEpoch state consolidations = .ok moved ∧
        effectiveBalanceSum result.1 ≤ effectiveBalanceSum state + moved
  | [], _, _, computed => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨0, rfl, Nat.le_add_right _ _⟩
  | consolidation :: rest, state, result, computed => by
    unfold passPendingConsolidations at computed
    simp only [bind, Except.bind, pure, Except.pure] at computed
    split at computed
    · cases computed
    rename_i source looked
    split at computed
    · rename_i slashed
      split at computed
      · cases computed
      rename_i recur
      cases computed
      obtain ⟨moved, movedOk, bound⟩ := passPendingConsolidations_effectiveBalanceSum_le recur
      refine ⟨moved, ?_, bound⟩
      simp only [passMoved, looked, slashed, bind, Except.bind, ↓reduceIte, movedOk]
    rename_i unslashed
    split at computed
    · rename_i waiting
      cases computed
      refine ⟨0, ?_, Nat.le_add_right _ _⟩
      simp only [passMoved, looked, unslashed, waiting, bind, Except.bind, ↓reduceIte, pure,
        Except.pure, Bool.false_eq_true]
    rename_i ready
    split at computed
    · cases computed
    rename_i balance found
    split at computed
    · cases computed
    rename_i lowered loweredOk
    split at computed
    · cases computed
    rename_i raised raisedOk
    have same : effectiveBalanceSum raised = effectiveBalanceSum state := by
      unfold effectiveBalanceSum
      rw [increaseBalance_validators (liftAccessor_ok.mp raisedOk),
        decreaseBalance_validators (liftAccessor_ok.mp loweredOk)]
    -- From PQ the frozen raise of the target follows the credit.
    obtain ⟨stepped, steppedOk, r, recur, rfl⟩ : ∃ stepped,
        (if pq : .pq ≤ fork then liftAccessor (increaseFrozenEffectiveBalance raised pq
          consolidation.targetIndex (min balance source.effectiveBalance)) else pure raised) =
          .ok stepped ∧ ∃ r, passPendingConsolidations nextEpoch stepped rest = .ok r ∧
          result = (r.1, r.2 + 1) := by
      split at computed
      · rename_i pq
        split at computed
        · cases computed
        rename_i stepped steppedOk
        split at computed
        · cases computed
        rename_i r recur
        cases computed
        exact ⟨stepped, by simp only [pq, ↓reduceDIte]; exact steppedOk, r, recur, rfl⟩
      · rename_i early
        split at computed
        · cases computed
        rename_i r recur
        cases computed
        exact ⟨raised, by simp only [early, ↓reduceDIte]; rfl, r, recur, rfl⟩
    have raise : effectiveBalanceSum stepped ≤
        effectiveBalanceSum raised + (min balance source.effectiveBalance).toNat := by
      split at steppedOk
      · exact increaseFrozen_effectiveBalanceSum_le (liftAccessor_ok.mp steppedOk)
      · cases steppedOk
        omega
    obtain ⟨moved, movedOk, bound⟩ := passPendingConsolidations_effectiveBalanceSum_le recur
    refine ⟨(min balance source.effectiveBalance).toNat + moved, ?_, by simp only; omega⟩
    by_cases pq : .pq ≤ fork
    · have frozen : liftAccessor (increaseFrozenEffectiveBalance raised pq
          consolidation.targetIndex (min balance source.effectiveBalance)) = .ok stepped := by
        simpa only [pq, ↓reduceDIte] using steppedOk
      simp only [passMoved, looked, unslashed, ready, found, loweredOk, raisedOk, pq,
        ↓reduceDIte, frozen, movedOk, bind, Except.bind, ↓reduceIte, pure, Except.pure,
        Bool.false_eq_true]
    · have kept : stepped = raised := by
        simp only [pq, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at steppedOk
        exact steppedOk.symm
      subst kept
      simp only [passMoved, looked, unslashed, ready, found, loweredOk, raisedOk, pq,
        ↓reduceDIte, movedOk, bind, Except.bind, ↓reduceIte, pure, Except.pure,
        Bool.false_eq_true]

end EthLib.Consensus
