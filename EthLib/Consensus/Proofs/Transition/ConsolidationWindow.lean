module

public import EthLib.Consensus.Proofs.Transition.Requests

/-!
# Proofs: a consolidation keeps the stake of a slashable source

From Electra, a validator can consolidate its balance into another one.

The epoch step moves the balance only once the source may withdraw in the next epoch.

It skips a slashed source, and stops at the first source that cannot yet withdraw in the next epoch.

So while a slashing in the next epoch can still hit the source, this step has not moved its balance.

This step leaves the stake of the source at the source for a slashing to find.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-- A pass never lowers the balance of a validator that cannot yet withdraw in its epoch.

So that validator is never a source whose balance moves. -/
private theorem passPendingConsolidations_balance_le {nextEpoch : Epoch}
    {list : List PendingConsolidation} :
    ∀ {state after : BeaconState preset fork} {read : Nat} {index : ValidatorIndex}
      {validator : Validator} {balance : Gwei},
    passPendingConsolidations nextEpoch state list = .ok (after, read) →
    getValidator state index = .ok validator → getBalance state index = .ok balance →
    nextEpoch < validator.withdrawableEpoch →
    ∃ later, getBalance after index = .ok later ∧ balance ≤ later := by
  induction list with
  | nil =>
    intro state after read index validator balance computed _ current _
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at computed
    obtain ⟨rfl, -⟩ := computed
    exact ⟨balance, current, UInt64.le_refl _⟩
  | cons consolidation rest ih =>
    intro state after read index validator balance computed read' current window
    simp only [passPendingConsolidations, liftAccessor, bind_ok_iff, mapError_ok_iff] at computed
    obtain ⟨source, sourceRead, computed⟩ := computed
    by_cases slashed : source.slashed = true
    · simp only [slashed, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at computed
      obtain ⟨⟨state', read''⟩, passed, rfl, -⟩ := computed
      exact ih passed read' current window
    · replace slashed : source.slashed = false := by simpa using slashed
      by_cases early : nextEpoch < source.withdrawableEpoch
      · simp only [slashed, early, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq, Prod.mk.injEq] at computed
        obtain ⟨rfl, -⟩ := computed
        exact ⟨balance, current, UInt64.le_refl _⟩
      · simp only [slashed, early, Bool.false_eq_true, ↓reduceIte, bind_ok_iff,
          mapError_ok_iff] at computed
        obtain ⟨sourceBalance, sourceBalanceOk, lowered, loweredOk, raised, raisedOk,
          computed⟩ := computed
        -- From PQ the frozen raise runs before the rest of the pass.
        obtain ⟨frozen, frozenOk, ⟨state', read''⟩, passed, rfl, -⟩ :
            ∃ frozen, (if pq : .pq ≤ fork then (increaseFrozenEffectiveBalance raised pq
              consolidation.targetIndex (min sourceBalance source.effectiveBalance)).mapError
                TransitionError.accessor else pure raised) = .ok frozen ∧
              ∃ pair, passPendingConsolidations nextEpoch frozen rest = .ok pair ∧
                after = pair.1 ∧ read = pair.2 + 1 := by
          split at computed
          · rename_i pq
            simp only [pq, ↓reduceDIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at computed ⊢
            obtain ⟨frozen, frozenOk, pair, passed, rfl, rfl⟩ := computed
            exact ⟨frozen, frozenOk, pair, passed, rfl, rfl⟩
          · rename_i pq
            simp only [pq, ↓reduceDIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq, exists_eq_left'] at computed ⊢
            obtain ⟨pair, passed, rfl, rfl⟩ := computed
            exact ⟨pair, passed, rfl, rfl⟩
        have different : consolidation.sourceIndex.toNat ≠ index.toNat := by
          intro same
          have atIndex := getValidator_eq_ok_iff.mp read'
          have atSource := getValidator_eq_ok_iff.mp sourceRead
          rw [same, atIndex, Option.some.injEq] at atSource
          subst atSource
          exact early window
        have found := getBalance_eq_ok_iff.mp current
        obtain ⟨down, downFound, downEq⟩ := balance_decreaseBalance loweredOk found
        obtain ⟨up, upFound, upEq⟩ := balance_increaseBalance raisedOk downFound
        simp only [different, ↓reduceIte] at downEq
        have sameValidators := (increaseBalance_validators raisedOk).trans
          (decreaseBalance_validators loweredOk)
        have raisedRead : getValidator raised index = .ok validator :=
          (getValidator_of_validators_eq sameValidators index).trans read'
        -- From PQ the frozen raise writes at most the effective balance of the target.
        have frozenFacts : frozen.balances = raised.balances ∧ ∃ w,
            getValidator frozen index = .ok w ∧
              w.withdrawableEpoch = validator.withdrawableEpoch := by
          split at frozenOk
          · rcases increaseFrozenEffectiveBalance_cases (mapError_ok_iff.mp frozenOk) with
              rfl | ⟨v, effective, _, set⟩
            · exact ⟨rfl, validator, raisedRead, rfl⟩
            · refine ⟨by obtain ⟨_, rfl⟩ := setValidator_ok set; rfl, ?_⟩
              by_cases same : index = consolidation.targetIndex
              · subst same
                have old := getValidator_eq_ok_iff.mp raisedRead
                rw [‹raised.validators.data[_]? = some v›] at old
                cases old
                exact ⟨_, getValidator_setValidator_self set, rfl⟩
              · exact ⟨validator, (getValidator_setValidator_of_ne set same).trans raisedRead, rfl⟩
          · cases frozenOk
            exact ⟨rfl, validator, raisedRead, rfl⟩
        obtain ⟨frozenBalances, w, frozenRead, wWindow⟩ := frozenFacts
        obtain ⟨later, laterOk, le⟩ := ih passed frozenRead
          (getBalance_eq_ok_iff.mpr (by rw [frozenBalances]; exact upFound)) (wWindow ▸ window)
        refine ⟨later, laterOk, UInt64.le_trans ?_ le⟩
        rw [UInt64.le_iff_toNat_le]
        have : balance.toNat ≤ up.toNat := by
          rw [upEq]
          split <;> omega
        exact this

/-- The pending consolidations of an epoch never lower the balance of some validators.

These are the validators that cannot yet withdraw in the next epoch.

Each one may still be the target of a consolidation, which raises its balance. -/
theorem processPendingConsolidations_balance_le {electra : .pectra ≤ fork}
    (computed : processPendingConsolidations state electra = .ok after) {index : ValidatorIndex}
    {validator : Validator} {balance : Gwei} (read : getValidator state index = .ok validator)
    (current : getBalance state index = .ok balance)
    (window : getCurrentEpoch state + 1 < validator.withdrawableEpoch) :
    ∃ later, getBalance after index = .ok later ∧ balance ≤ later := by
  simp only [processPendingConsolidations, liftAccessor, liftArith, bind_ok_iff, mapError_ok_iff,
    pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨nextEpoch, summed, ⟨passed, read'⟩, pass, rfl⟩ := computed
  have next : nextEpoch = getCurrentEpoch state + 1 := by
    obtain ⟨fits, value⟩ := addChecked_ok_iff.mp summed
    rw [← UInt64.toNat_inj, value, UInt64.toNat_add, Nat.mod_eq_of_lt fits]
  obtain ⟨later, laterOk, le⟩ := passPendingConsolidations_balance_le pass read current
    (next ▸ window)
  exact ⟨later, laterOk, le⟩

/-- The pending consolidations of an epoch never lower the balance of a slashable validator.

The validator must be slashable in the next epoch. -/
theorem processPendingConsolidations_balance_le_of_slashable {electra : .pectra ≤ fork}
    (computed : processPendingConsolidations state electra = .ok after) {index : ValidatorIndex}
    {validator : Validator} {balance : Gwei} (read : getValidator state index = .ok validator)
    (current : getBalance state index = .ok balance)
    (slashable : isSlashableValidator validator (getCurrentEpoch state + 1) = true) :
    ∃ later, getBalance after index = .ok later ∧ balance ≤ later := by
  simp only [isSlashableValidator, Bool.and_eq_true, decide_eq_true_eq] at slashable
  exact processPendingConsolidations_balance_le computed read current slashable.2

end EthLib.Consensus
