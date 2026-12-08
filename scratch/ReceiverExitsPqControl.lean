import EthLib.Consensus.Proofs.Transition.RunKept

/-!
# Controls for the PQ case of `ReceiverExits`

Two kernel-checked facts that block the near exit bound from PQ, with a pre-PQ contrast for each.

They are review controls on a work branch, not library code.
-/

namespace EthLib.Consensus.ReceiverExitsPqControl

-- Every full window epoch of the near exit bound is after the source's epoch.
--
-- The first control shows that `RunKept.active` fixes such an epoch exactly before PQ.
--
-- The second shows a PQ source validator that leaves the active set at the next epoch.
--
-- Its exit stays unset, so the filter of `exitReserveWithin` does not count it.
--
-- The source itself omits it, so the omission does not come from a missing transport.

open Base

variable {preset : Preset} {fork : Base.Fork}

/-- At an epoch after the first state's epoch, the PQ guard of `RunKept.active` holds exactly
before PQ. -/
theorem runKeptGuard_above_iff {state after : BeaconState preset fork} {epoch : Epoch}
    (above : getCurrentEpoch state < epoch) :
    (Fork.pq ≤ fork → getPreviousEpoch after ≤ epoch ∧ epoch ≤ getCurrentEpoch state) ↔
      fork < .pq := by
  constructor
  · intro guard
    rcases Nat.lt_or_ge fork.ctorIdx Fork.pq.ctorIdx with early | pq
    · exact early
    · have high := (guard pq).2
      rw [UInt64.le_iff_toNat_le] at high
      rw [UInt64.lt_iff_toNat_lt] at above
      omega
  · intro early pq
    exact absurd pq (Nat.not_le_of_lt early)

/-- A validator whose handover is at the next epoch is active now and has no exit soon.

From PQ it is inactive at the next epoch. Before PQ it is still active there. -/
theorem handover_leaves_without_exit (v : Validator) {s t : Epoch}
    (step : t.toNat = s.toNat + 1) (activated : v.activationEpoch ≤ s)
    (handover : v.activationEligibilityEpoch = t)
    (noExit : v.exitEpoch = FAR_FUTURE_EPOCH) (room : s.toNat + 3 < 2 ^ 64 - 1) :
    isActiveValidatorAtFork .pq v s = true ∧
      isActiveValidatorAtFork .pq v t = false ∧
      (∀ {early : Base.Fork}, early < .pq → isActiveValidatorAtFork early v t = true) ∧
      ¬ v.exitEpoch.toNat ≤ s.toNat + 3 := by
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  rw [UInt64.le_iff_toNat_le] at activated
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [isActiveValidatorAtFork, isActiveValidator, ↓reduceIte, Bool.and_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_imp, decide_eq_true_eq,
      decide_eq_false_iff_not, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, noExit, far,
      handover, show Fork.pq ≤ Fork.pq from Nat.le_refl _]
    omega
  · simp only [isActiveValidatorAtFork, isActiveValidator, ↓reduceIte, Bool.and_eq_false_iff,
      Bool.not_eq_eq_eq_not, Bool.not_false, Bool.and_eq_true, decide_eq_true_eq,
      UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, handover,
      show Fork.pq ≤ Fork.pq from Nat.le_refl _]
    omega
  · intro early before
    simp only [isActiveValidatorAtFork, show ¬ Fork.pq ≤ early from Nat.not_le_of_lt before,
      ↓reduceIte, isActiveValidator, Bool.and_eq_true, decide_eq_true_eq,
      UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, noExit, far]
    omega
  · rw [noExit, far]
    omega

/-- In a PQ source, such a validator is active at the source's epoch and inactive at the next one.

It is outside the filter of `exitReserveWithin source 3`. -/
theorem source_handover_outside_exitReserveNear {source : BeaconState preset fork}
    (pq : Fork.pq ≤ fork) (within : source.RegistryWithinLimit) {index : ValidatorIndex}
    {v : Validator} (found : source.validators.data[index.toNat]? = some v)
    (activated : v.activationEpoch ≤ getCurrentEpoch source)
    (handover : v.activationEligibilityEpoch = getCurrentEpoch source + 1)
    (noExit : v.exitEpoch = FAR_FUTURE_EPOCH)
    (room : (getCurrentEpoch source).toNat + 3 < 2 ^ 64 - 1) :
    index ∈ getActiveValidatorIndices source (getCurrentEpoch source) ∧
      isActiveAtFork source (getCurrentEpoch source + 1) index.toNat = false ∧
      ¬ (source.validators.data[index.toNat]?).any fun validator =>
        validator.exitEpoch.toNat ≤ (getCurrentEpoch source).toNat + 3 := by
  have step : (getCurrentEpoch source + 1).toNat = (getCurrentEpoch source).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨now, later, -, outside⟩ :=
    handover_leaves_without_exit v step activated handover noExit room
  have atFork (epoch : Epoch) : isActiveValidatorAtFork fork v epoch =
      isActiveValidatorAtFork .pq v epoch := by
    simp only [isActiveValidatorAtFork, pq, ↓reduceIte, show Fork.pq ≤ Fork.pq from Nat.le_refl _]
  refine ⟨(mem_getActiveValidatorIndices within).mpr ⟨v, found, (atFork _).trans now⟩, ?_, ?_⟩
  · simp only [isActiveAtFork, found, Option.map_some, Option.getD_some, atFork, later]
  · simp only [found, Option.any_some, decide_eq_true_eq]
    exact outside

/-- A concrete record: activation 0, handover at epoch 11, no exit, read at epoch 10. -/
def handoverAtEleven : Validator where
  pubkey := default
  withdrawalCredentials := default
  effectiveBalance := 32000000000
  slashed := false
  activationEligibilityEpoch := 11
  activationEpoch := 0
  exitEpoch := FAR_FUTURE_EPOCH
  withdrawableEpoch := FAR_FUTURE_EPOCH

example : isActiveValidatorAtFork .pq handoverAtEleven 10 = true := by decide
example : isActiveValidatorAtFork .pq handoverAtEleven 11 = false := by decide
example : isActiveValidatorAtFork .hegota handoverAtEleven 11 = true := by decide
example : ¬ handoverAtEleven.exitEpoch.toNat ≤ 10 + 3 := by decide

#print axioms runKeptGuard_above_iff
#print axioms handover_leaves_without_exit
#print axioms source_handover_outside_exitReserveNear

end EthLib.Consensus.ReceiverExitsPqControl
