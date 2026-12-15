module

public import EthLib.Consensus.Proofs.CoreDisplacement

/-!
# Proofs: the ranked core update, unfolded

`compute_core_indices_and_update_churn` (pq-orbit 5f07d0fe8) returns early during an inactivity leak
with a non-empty retained core.

Otherwise it ranks: it sorts the retained core and the non-exiting candidates, takes the first
`CORE_SIZE` as the target, and walks the target's entrants (`walkCoreEntrants`).

`computeCoreIndicesFrom_ranked` names each list of that ranked branch by the computation that
gives it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- A candidate in the registry with exit epoch `FAR_FUTURE_EPOCH` is among those not exiting. -/
theorem mem_nonExiting_of_far {state : BeaconState preset fork}
    {candidates nonExiting : List ValidatorIndex}
    (computed : candidates.filterMapM (fun index => do
      return if (← getValidator state index).exitEpoch == FAR_FUTURE_EPOCH then some index
        else none : ValidatorIndex → Except AccessorError (Option ValidatorIndex)) =
      .ok nonExiting) {index : ValidatorIndex} (member : index ∈ candidates)
    (far : ∃ validator, state.validators.data[index.toNat]? = some validator ∧
      validator.exitEpoch = FAR_FUTURE_EPOCH) : index ∈ nonExiting := by
  obtain ⟨each, rfl⟩ := filterMapM_except_ok computed
  obtain ⟨validator, found, exitFar⟩ := far
  refine List.mem_filterMap.mpr ⟨index, member, ?_⟩
  have step := each index member
  generalize exceptValue _ index = value at step ⊢
  have read : getValidator state index = .ok validator := by
    unfold getValidator
    simp [found]
  simp only [bind, Except.bind, read, pure, Except.pure, Except.ok.injEq] at step
  subst step
  simp [exitFar]

/-- **The ranked branch of `computeCoreIndicesFrom`, each list pinned to its computation.**

The retained core `kept` is the previous core's members active at the epoch, without repeats.

An update is ranked when it is not in an inactivity leak, or its retained core is empty.

Then it sorts the eligible validators, `kept` and the non-exiting candidates outside it.

The entrants are the first `CORE_SIZE` of them outside `kept`, walked from `kept` in rank order.

The core is the walk's staying validators and admitted entrants, sorted. -/
theorem computeCoreIndicesFrom_ranked {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {candidates core : List ValidatorIndex}
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core)) :
    ∃ (previousEpoch : Epoch) (previousSet : AttestingSet preset) (active : List ValidatorIndex),
      liftArith (subChecked epoch 1) = .ok previousEpoch ∧
      getAttestingSet state pq previousEpoch = .ok previousSet ∧
      active.Sublist previousSet.core.data.toList ∧
      (∀ index, index ∈ active ↔ index ∈ previousSet.core.data.toList ∧
        ∃ validator, state.validators.data[index.toNat]? = some validator ∧
          isActiveValidator validator epoch = true) ∧
      ((inInactivityLeak state = .ok true ∧ active.eraseDups ≠ [] ∧ after = state ∧
          core = previousSet.core.data.toList.filter (active.eraseDups.contains ·)) ∨
        (inInactivityLeak state = .ok false ∨ active.eraseDups = []) ∧
        ∃ (churn budget : Gwei) (nonExiting sorted staying staying' admitted : List ValidatorIndex)
          (left : Gwei),
          getCoreEntryChurnLimit config state = .ok churn ∧
          budget.toNat = (state.coreEntryBalance pq).toNat + churn.toNat ∧
          nonExiting.Sublist candidates ∧
          (∀ index ∈ nonExiting, ∃ validator, state.validators.data[index.toNat]? = some validator ∧
            validator.exitEpoch = FAR_FUTURE_EPOCH) ∧
          (∀ index ∈ candidates, (∃ validator, state.validators.data[index.toNat]? = some validator ∧
            validator.exitEpoch = FAR_FUTURE_EPOCH) → index ∈ nonExiting) ∧
          sortByCoreRank state epoch
              (active.eraseDups ++ nonExiting.filter (!active.eraseDups.contains ·)) = .ok sorted ∧
          sortByCoreRank state epoch active.eraseDups = .ok staying ∧
          walkCoreEntrants config state staying []
              ((sorted.take config.CORE_SIZE.toNat).filter (!active.eraseDups.contains ·)) budget =
            .ok (staying', admitted, left) ∧
          after = { state with coreEntryBalance := fun _ =>
            if admitted.length <
                ((sorted.take config.CORE_SIZE.toNat).filter (!active.eraseDups.contains ·)).length
            then left else 0 } ∧
          sortByCoreRank state epoch (staying' ++ admitted) = .ok core) := by
  unfold computeCoreIndicesFrom at computed
  obtain ⟨previousEpoch, previousEpochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨previousSet, previousOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨active, activeOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨activeSub, activeMem⟩ := activeKept_spec activeOk
  refine ⟨previousEpoch, previousSet, active, previousEpochOk, previousOk, activeSub, activeMem,
    ?_⟩
  obtain ⟨leak, leakOk, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · rename_i bank
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    have reason : leak = true ∧ active.eraseDups ≠ [] := by
      simpa [List.isEmpty_iff] using bank
    exact .inl ⟨reason.1 ▸ leakOk, reason.2, rfl, rfl⟩
  rename_i ranks
  refine .inr ⟨?_, ?_⟩
  · cases leak
    · exact .inl leakOk
    · exact .inr (by simpa [List.isEmpty_iff] using ranks)
  obtain ⟨churn, churnOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨budget, budgetOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨nonExiting, nonExitingOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨sorted, sortedOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨staying, stayingOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨staying', admitted, left⟩, walkOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ranked, rankedOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
  obtain ⟨rfl, rfl⟩ := computed
  have budgetNat := (addChecked_ok_iff.mp (mapError_ok_iff.mp budgetOk)).2
  exact ⟨churn, budget, nonExiting, sorted, staying, staying', admitted, left, churnOk,
    by rw [budgetNat], nonExiting_sublist nonExitingOk,
    fun index member => mem_nonExiting nonExitingOk member,
    fun index member far => mem_nonExiting_of_far nonExitingOk member far, sortedOk, stayingOk,
    walkOk, rfl, rankedOk⟩

end EthLib.Consensus
