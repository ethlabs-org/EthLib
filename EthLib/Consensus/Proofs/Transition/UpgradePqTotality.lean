module

public import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# When the PQ registry upgrade succeeds

The only failure is the checked sum of the current epoch and the withdrawability delay.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- One validator's upgrade fails only on an unslashed forced exit whose late epoch overflows. -/
theorem upgradePqValidator_exists_ok_iff {epoch finalized delay : Epoch} {registered : Bool}
    {v : Validator} :
    (∃ w, upgradePqValidator epoch finalized delay registered v = .ok w) ↔
      (registered = false →
        (isActiveValidator v epoch && v.exitEpoch == FAR_FUTURE_EPOCH &&
          hasExecutionWithdrawalCredential v) = false →
        v.slashed = false → epoch.toNat + delay.toNat < 2 ^ 64) := by
  -- Each role is a case: registered with or without a finalized eligibility, kept, or exited.
  --
  -- Only the last case reaches the checked sum, so only it depends on the bound.
  cases registered <;>
    cases keeps : (isActiveValidator v epoch && v.exitEpoch == FAR_FUTURE_EPOCH &&
      hasExecutionWithdrawalCredential v) <;>
    cases h : v.slashed <;> by_cases fit : epoch.toNat + delay.toNat < 2 ^ 64 <;>
    by_cases finalizedLe : v.activationEligibilityEpoch ≤ finalized <;>
    simp [upgradePqValidator, keeps, h, fit, finalizedLe, liftAccessor, liftArith, addChecked,
      Except.mapError, bind, Except.bind, pure, Except.pure]

/-- The registry upgrade succeeds exactly when each unslashed forced exit can add the delay. -/
theorem computeValidators_exists_ok_iff {delay : Epoch}
    {pre : BeaconState preset .hegota} :
    (∃ out, computeValidators delay pre = .ok out) ↔
      ∀ (i : Nat) (hi : i < pre.validators.data.size),
        let keys := pqRegisteredIndices pre
        let v := pre.validators.data[i]
        keys.contains i = false →
          (isActiveValidator v (getCurrentEpoch pre) && v.exitEpoch == FAR_FUTURE_EPOCH &&
            hasExecutionWithdrawalCredential v) = false →
          v.slashed = false → (getCurrentEpoch pre).toNat + delay.toNat < 2 ^ 64 := by
  constructor
  · -- A successful map succeeded at every index, with the role that the index was assigned.
    rintro ⟨out, ok⟩ i hi
    have ho : i < out.size := (computeValidators_spec ok).1 ▸ hi
    exact upgradePqValidator_exists_ok_iff.mp ⟨_, (computeValidators_spec ok).2 i hi ho⟩
  · -- Each entry of the indexed registry is a validator at its own index.
    intro fits
    unfold computeValidators
    apply array_mapM_exists_ok
    rintro ⟨v, i⟩ mem
    obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp (Array.mk_mem_zipIdx_iff_getElem?.mp mem)
    exact upgradePqValidator_exists_ok_iff.mpr (fits i hi)

/-- The registry upgrade succeeds when the current epoch plus the delay fits in 64 bits. -/
theorem computeValidators_exists_ok_of_lt {delay : Epoch}
    {pre : BeaconState preset .hegota}
    (fit : (getCurrentEpoch pre).toNat + delay.toNat < 2 ^ 64) :
    ∃ out, computeValidators delay pre = .ok out :=
  computeValidators_exists_ok_iff.mpr fun _ _ _ _ _ => fit

end EthLib.Consensus
