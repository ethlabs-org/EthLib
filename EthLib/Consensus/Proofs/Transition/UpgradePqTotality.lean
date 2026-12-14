module

public import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# When the PQ registry upgrade succeeds

The only failure is the checked sum of the current epoch and the withdrawability delay.

It can fail only for an unregistered validator that is not slashed.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

/-- Take an unregistered, unslashed validator whose late epoch overflows.

One validator's upgrade fails only on such a validator. -/
theorem upgradePqValidator_exists_ok_iff {epoch delay : Epoch} {registered : Bool}
    {v : Validator} :
    (∃ w, upgradePqValidator epoch delay registered v = .ok w) ↔
      (registered = false → v.slashed = false → epoch.toNat + delay.toNat < 2 ^ 64) := by
  -- A registered validator is kept; only an unslashed unregistered one reaches the checked sum.
  cases registered <;> cases h : v.slashed <;> by_cases fit : epoch.toNat + delay.toNat < 2 ^ 64 <;>
    simp [upgradePqValidator, h, fit, liftAccessor, liftArith, addChecked, Except.mapError, bind,
      Except.bind, pure, Except.pure]

/-- Take the unregistered, unslashed validators.

The registry upgrade succeeds exactly when each of them can add the delay. -/
theorem computeValidators_exists_ok_iff {delay : Epoch}
    {pre : BeaconState preset .hegota} {sweepThresholds : Std.TreeMap Nat Gwei} :
    (∃ out, computeValidators delay pre sweepThresholds = .ok out) ↔
      ∀ (i : Nat) (hi : i < pre.validators.data.size),
        let keys := pqRegisteredIndices pre
        let v := pre.validators.data[i]
        keys.contains i = false →
          v.slashed = false → (getCurrentEpoch pre).toNat + delay.toNat < 2 ^ 64 := by
  constructor
  · -- A successful map succeeded at every index, with the role that the index was assigned.
    rintro ⟨out, ok⟩ i hi
    have ho : i < out.size := (computeValidators_spec ok).1 ▸ hi
    obtain ⟨w, role, -⟩ := (computeValidators_spec ok).2 i hi ho
    exact upgradePqValidator_exists_ok_iff.mp ⟨w, role⟩
  · -- Each entry of the indexed registry is a validator at its own index.
    intro fits
    unfold computeValidators computeValidatorsWith
    apply array_mapM_exists_ok
    rintro ⟨v, i⟩ mem
    obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp (Array.mk_mem_zipIdx_iff_getElem?.mp mem)
    obtain ⟨w, role⟩ := upgradePqValidator_exists_ok_iff.mpr (fits i hi)
    exact ⟨upgradeSweepThreshold preset sweepThresholds i
      (upgradePqKeys (upgradePqData pre i) w),
      by simp only [upgradePqDataMap_contains, role, Functor.map, Except.map,
        upgradePqDataMap_getElem?, Function.comp_apply]⟩

/-- The registry upgrade succeeds when the current epoch plus the delay fits in 64 bits. -/
theorem computeValidators_exists_ok_of_lt {delay : Epoch}
    {pre : BeaconState preset .hegota} {sweepThresholds : Std.TreeMap Nat Gwei}
    (fit : (getCurrentEpoch pre).toNat + delay.toNat < 2 ^ 64) :
    ∃ out, computeValidators delay pre sweepThresholds = .ok out :=
  computeValidators_exists_ok_iff.mpr fun _ _ _ _ => fit

end EthLib.Consensus
