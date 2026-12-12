module

public import EthLib.Consensus.Proofs.Transition.Withdrawals

/-!
# The next withdrawal index advances by the batch, from Capella

See `process_withdrawals` in capella, electra and gloas/beacon-chain.md at d6491af02.

Heze and PQ inherit the step of Gloas, with its return on a parent without a payload.

So the indices of a batch are unique and in order.

They precede a later batch once its state's index is at or past the one the step leaves.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

/-! ## Withdrawals whose indices count up by one -/

/-- Along withdrawals whose indices count up by one, an earlier one has a smaller index. -/
theorem _root_.EthLib.Consensus.ConsecutiveFrom.index_lt {start : Nat}
    {withdrawals : Array Withdrawal}
    (consecutive : ConsecutiveFrom start withdrawals) {i j : Nat} (lt : i < j)
    (inside : j < withdrawals.size) :
    (withdrawals[i]'(Nat.lt_trans lt inside)).index < withdrawals[j].index := by
  rw [UInt64.lt_iff_toNat_lt, consecutive i, consecutive j inside]
  omega

/-- The indices of withdrawals that count up by one rise strictly, in the order of the batch. -/
theorem _root_.EthLib.Consensus.ConsecutiveFrom.sorted {start : Nat}
    {withdrawals : Array Withdrawal}
    (consecutive : ConsecutiveFrom start withdrawals) :
    (withdrawals.toList.map (·.index)).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  simp only [List.length_map, Array.length_toList] at hi hj
  simp only [List.getElem_map, Array.getElem_toList]
  exact ConsecutiveFrom.index_lt consecutive lt hj

/-- Withdrawals whose indices count up by one have no index twice. -/
theorem _root_.EthLib.Consensus.ConsecutiveFrom.nodup {start : Nat}
    {withdrawals : Array Withdrawal}
    (consecutive : ConsecutiveFrom start withdrawals) :
    (withdrawals.toList.map (·.index)).Nodup := by
  unfold List.Nodup
  refine (ConsecutiveFrom.sorted consecutive).imp fun {a b} lt same => ?_
  rw [same] at lt
  exact UInt64.lt_irrefl b lt

/-- A batch comes before a batch counted from a cursor at or past its end.

Each index of the first is below each index of the second. -/
theorem _root_.EthLib.Consensus.ConsecutiveFrom.index_lt_of_le {start cursor : Nat}
    {first second : Array Withdrawal}
    (one : ConsecutiveFrom start first) (two : ConsecutiveFrom cursor second)
    (le : start + first.size ≤ cursor) {i j : Nat} (hi : i < first.size)
    (hj : j < second.size) :
    first[i].index < second[j].index := by
  rw [UInt64.lt_iff_toNat_lt, one i hi, two j hj]
  omega

/-! ## The withdrawals that a state expects -/

/-- The expected withdrawals have strictly rising indices, so no index twice. -/
theorem getExpectedWithdrawals_sorted {state : BeaconState preset fork}
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    (computed : getExpectedWithdrawals state capella = .ok expected) :
    (expected.withdrawals.toList.map (·.index)).Pairwise (· < ·) ∧
      (expected.withdrawals.toList.map (·.index)).Nodup :=
  have consecutive : ConsecutiveFrom _ expected.withdrawals := getExpectedWithdrawals_index computed
  ⟨consecutive.sorted, consecutive.nodup⟩

/-! ## The steps of the withdrawals -/

/-- Moving the next withdrawal index past withdrawals counted from it adds their number.

No withdrawals leave it in place. -/
theorem updateNextWithdrawalIndex_toNat {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork} {withdrawals : Array Withdrawal}
    (consecutive : ConsecutiveFrom (state.nextWithdrawalIndex capella).toNat withdrawals)
    (computed : updateNextWithdrawalIndex state withdrawals = .ok after) :
    (after.nextWithdrawalIndex capella).toNat =
      (state.nextWithdrawalIndex capella).toNat + withdrawals.size := by
  unfold updateNextWithdrawalIndex at computed
  split at computed
  · rename_i last final
    simp only [bind_ok_iff, liftArith, mapError_ok_iff, addChecked_ok_iff, pure, Except.pure,
      Except.ok.injEq] at computed
    obtain ⟨next, ⟨_, nextNat⟩, rfl⟩ := computed
    -- The last withdrawal sits at position `size - 1`, so its index is `start + size - 1`.
    rw [Array.back?_eq_getElem?, Array.getElem?_eq_some_iff] at final
    obtain ⟨inside, rfl⟩ := final
    have lastNat := consecutive _ inside
    have one : (1 : UInt64).toNat = 1 := rfl
    show next.toNat = _
    omega
  · rename_i empty
    cases computed
    rw [Array.back?_eq_none_iff] at empty
    simp [empty]

/-- A withdrawal leaves the next withdrawal index in place. -/
private theorem applyWithdrawal_nextWithdrawalIndex {state after : BeaconState preset fork}
    {withdrawal : Withdrawal} (computed : applyWithdrawal state withdrawal = .ok after) :
    after.nextWithdrawalIndex = state.nextWithdrawalIndex := by
  obtain ⟨_, ⟨_, _, rfl⟩ | ⟨-, lowered⟩⟩ := applyWithdrawal_cases computed
  · rfl
  · obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
    rfl

/-- Moving the start of the sweep of builders leaves the next withdrawal index in place. -/
private theorem updateNextWithdrawalBuilderIndex_nextWithdrawalIndex
    {state after : BeaconState preset fork} {gloas : .glamsterdam ≤ fork} {count : UInt64}
    (computed : updateNextWithdrawalBuilderIndex state gloas count = .ok after) :
    after.nextWithdrawalIndex = state.nextWithdrawalIndex := by
  unfold updateNextWithdrawalBuilderIndex at computed
  dsimp only at computed
  split at computed
  · cases computed
    rfl
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    rfl

/-- Moving the start of the sweep of validators leaves the next withdrawal index in place. -/
private theorem updateNextWithdrawalValidatorIndex_nextWithdrawalIndex
    {state after : BeaconState preset fork} {capella : .shapella ≤ fork}
    {withdrawals : Array Withdrawal}
    (computed : updateNextWithdrawalValidatorIndex state capella withdrawals = .ok after) :
    after.nextWithdrawalIndex = state.nextWithdrawalIndex := by
  unfold updateNextWithdrawalValidatorIndex at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨_, _, computed⟩ := computed
  split at computed
  · cases computed
  · cases computed
    rfl

/-- Applying the expected withdrawals moves the next withdrawal index by their number.

Their indices must count up by one from that index, which the expected withdrawals do. -/
theorem applyExpectedWithdrawals_nextWithdrawalIndex {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork} {expected : ExpectedWithdrawals}
    (consecutive : ConsecutiveFrom (state.nextWithdrawalIndex capella).toNat expected.withdrawals)
    (computed : applyExpectedWithdrawals state capella expected = .ok after) :
    (after.nextWithdrawalIndex capella).toNat =
      (state.nextWithdrawalIndex capella).toNat + expected.withdrawals.size := by
  unfold applyExpectedWithdrawals at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨applied, appliedOk, indexed, indexedOk, recorded, recordedOk, swept, sweptOk, last⟩ :=
    computed
  -- The withdrawals themselves change only balances.
  have one : applied.nextWithdrawalIndex = state.nextWithdrawalIndex := by
    unfold applyWithdrawals at appliedOk
    rw [← Array.foldlM_toList] at appliedOk
    exact foldlM_ok_rel (fun s t => t.nextWithdrawalIndex = s.nextWithdrawalIndex)
      (fun _ => rfl)
      (fun {a b c} (one : b.nextWithdrawalIndex = a.nextWithdrawalIndex)
        (two : c.nextWithdrawalIndex = b.nextWithdrawalIndex) => two.trans one)
      (fun _ _ _ ok => applyWithdrawal_nextWithdrawalIndex ok) appliedOk
  have two := updateNextWithdrawalIndex_toNat (capella := capella)
    (by rw [congrFun one capella]; exact consecutive) indexedOk
  -- The record of the payload, the queues and the two sweeps leave the index in place.
  have three : recorded.nextWithdrawalIndex = indexed.nextWithdrawalIndex := by
    split at recordedOk
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at recordedOk
      obtain ⟨_, written, rfl⟩ := recordedOk
      obtain ⟨_, rfl⟩ := updatePayloadExpectedWithdrawals_ok written
      rfl
    · simp only [pure, Except.pure, Except.ok.injEq] at recordedOk
      exact recordedOk ▸ rfl
  have four : swept.nextWithdrawalIndex = recorded.nextWithdrawalIndex := by
    split at sweptOk
    · rw [updateNextWithdrawalBuilderIndex_nextWithdrawalIndex sweptOk]
      split <;> rfl
    · simp only [pure, Except.pure, Except.ok.injEq] at sweptOk
      subst sweptOk
      split <;> rfl
  have five := updateNextWithdrawalValidatorIndex_nextWithdrawalIndex last
  rw [five, four, three, two, one]

/-! ## The step of the withdrawals -/

/-- The withdrawals that one step of the withdrawals applies, as the state after it records them.

Before Gloas, they are those that the payload carries.

From Gloas, they are those recorded for the next payload, or none when the parent has no payload.
-/
def withdrawalBatch (state after : BeaconState preset fork) (capella : .shapella ≤ fork)
    (payload : Until .glamsterdam fork (ExecutionPayload preset fork)) : Array Withdrawal :=
  if gloas : .glamsterdam ≤ fork then
    if isParentBlockFull state gloas then (after.payloadExpectedWithdrawals gloas).data else #[]
  else ((payload (Nat.lt_of_not_le gloas)).withdrawals capella).data

/-- A successful step applies the withdrawals that the state expects, or none on an empty parent.

The batch is those expected withdrawals in the first case, and empty in the second. -/
theorem processWithdrawals_batch {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) :
    (∃ gloas : .glamsterdam ≤ fork, isParentBlockFull state gloas = false ∧ after = state ∧
        withdrawalBatch state after capella payload = #[]) ∨
      ∃ expected : ExpectedWithdrawals, getExpectedWithdrawals state capella = .ok expected ∧
        applyExpectedWithdrawals state capella expected = .ok after ∧
        withdrawalBatch state after capella payload = expected.withdrawals := by
  by_cases gloas : .glamsterdam ≤ fork
  · cases full : isParentBlockFull state gloas
    · rw [processWithdrawals_of_parentEmpty payload gloas full] at computed
      obtain rfl := Except.ok.inj computed
      exact .inl ⟨gloas, full, rfl, by simp [withdrawalBatch, gloas, full]⟩
    · obtain ⟨expected, found, applied, recorded⟩ := processWithdrawals_recorded gloas full computed
      exact .inr ⟨expected, found, applied, by simp [withdrawalBatch, gloas, full, recorded]⟩
  · obtain ⟨expected, found, carried, applied⟩ :=
      processWithdrawals_expected (Nat.lt_of_not_le gloas) computed
    exact .inr ⟨expected, found, applied, by simp [withdrawalBatch, gloas, carried]⟩

/-- The indices of the batch of a successful step count up by one from the next withdrawal index.
-/
theorem processWithdrawals_batch_index {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) :
    ConsecutiveFrom (state.nextWithdrawalIndex capella).toNat
      (withdrawalBatch state after capella payload) := by
  rcases processWithdrawals_batch computed with ⟨_, _, _, empty⟩ | ⟨_, found, _, batch⟩
  · rw [empty]
    exact consecutiveFrom_empty _
  · rw [batch]
    exact getExpectedWithdrawals_index found

/-- From Capella, a successful step moves the next withdrawal index by the size of its batch. -/
theorem processWithdrawals_nextWithdrawalIndex {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) :
    (after.nextWithdrawalIndex capella).toNat = (state.nextWithdrawalIndex capella).toNat +
      (withdrawalBatch state after capella payload).size := by
  rcases processWithdrawals_batch computed with ⟨_, _, rfl, empty⟩ | ⟨_, found, applied, batch⟩
  · rw [empty, Array.size_empty, Nat.add_zero]
  · rw [batch]
    exact applyExpectedWithdrawals_nextWithdrawalIndex (getExpectedWithdrawals_index found) applied

/-- From Gloas, a successful step after a parent without a payload keeps the next index. -/
theorem processWithdrawals_nextWithdrawalIndex_of_parentEmpty
    {state after : BeaconState preset fork} {capella : .shapella ≤ fork}
    {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (gloas : .glamsterdam ≤ fork) (empty : isParentBlockFull state gloas = false)
    (computed : processWithdrawals state capella payload = .ok after) :
    after.nextWithdrawalIndex capella = state.nextWithdrawalIndex capella := by
  rw [processWithdrawals_of_parentEmpty payload gloas empty] at computed
  rw [Except.ok.inj computed]

/-- Each index of the batch lies at or past the old next index, and below the new one. -/
theorem processWithdrawals_batch_index_mem {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after) {withdrawal : Withdrawal}
    (member : withdrawal ∈ withdrawalBatch state after capella payload) :
    state.nextWithdrawalIndex capella ≤ withdrawal.index ∧
      withdrawal.index < after.nextWithdrawalIndex capella := by
  obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
  have at_i := processWithdrawals_batch_index computed i inside
  have moved := processWithdrawals_nextWithdrawalIndex computed
  rw [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, at_i, moved]
  omega

/-- The batch of a step comes before the withdrawals that a later state expects.

The later state, at any fork from Capella, has a next index at or past the one the step leaves. -/
theorem processWithdrawals_batch_index_lt {state after : BeaconState preset fork}
    {capella : .shapella ≤ fork} {payload : Until .glamsterdam fork (ExecutionPayload preset fork)}
    (computed : processWithdrawals state capella payload = .ok after)
    {fork' : Base.Fork} {later : BeaconState preset fork'} {capella' : .shapella ≤ fork'}
    {next : ExpectedWithdrawals} (found : getExpectedWithdrawals later capella' = .ok next)
    (le : (after.nextWithdrawalIndex capella).toNat ≤ (later.nextWithdrawalIndex capella').toNat)
    {i j : Nat} (hi : i < (withdrawalBatch state after capella payload).size)
    (hj : j < next.withdrawals.size) :
    (withdrawalBatch state after capella payload)[i].index < next.withdrawals[j].index :=
  (processWithdrawals_batch_index computed).index_lt_of_le (getExpectedWithdrawals_index found)
    (processWithdrawals_nextWithdrawalIndex computed ▸ le) hi hj

end EthLib.Consensus.MassConsolidation
