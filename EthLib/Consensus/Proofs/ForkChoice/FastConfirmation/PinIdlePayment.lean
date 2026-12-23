module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinPartialQueue
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import Batteries.Data.UInt

/-!
# An idle key receives no partial withdrawal in its epoch

The opening queue must name validators activated before their entries become withdrawable.
-/

public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- From PQ, a run within one epoch pays no partial to an idle key.

The key was inactive last epoch and exits after this one.

The delay is positive and each opening entry becomes withdrawable after activation. -/
theorem Run.pinPartialPaid_eq_zero_of_idle {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (strict : ∀ electra : .pectra ≤ x.fork,
      ∀ entry ∈ (x.state.pendingPartialWithdrawals electra).data.toList,
        ∃ w, x.state.validators.data[entry.validatorIndex.toNat]? = some w ∧
          w.activationEpoch < entry.withdrawableEpoch)
    {v : ValidatorIndex} {old : Validator} (found : y.state.validators.data[v.toNat]? = some old)
    (exits : getCurrentEpoch y.state < old.exitEpoch)
    (idle : isActiveAt y.state (getPreviousEpoch y.state) v.toNat = false) :
    run.pinPartialPaid v = 0 := by
  -- Only entries in the opening queue can pay during the run.
  have paid := run.pinPartialPaid_le_due_of_pq pq (getCurrentEpoch y.state).toNat
    (by rw [same]; omega) (Nat.le_refl _) v
  apply Nat.le_zero.mp
  refine paid.trans_eq ?_
  unfold PinPartialQueue.dueAmount
  suffices empty :
      ((x.state.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList.filter
      fun entry => entry.validatorIndex = v ∧
        entry.withdrawableEpoch.toNat ≤ (getCurrentEpoch y.state).toNat) = [] by
    rw [empty]
    rfl
  rw [List.filter_eq_nil_iff]
  intro entry member hit
  simp only [decide_eq_true_eq] at hit
  obtain ⟨w, read, early⟩ := strict _ entry member
  rw [hit.1] at read
  -- A due entry puts activation strictly before this epoch, so it was already assigned.
  have before := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp early) hit.2
  have assigned : w.activationEpoch ≠ FAR_FUTURE_EPOCH := by
    intro far
    rw [far] at before
    have := (getCurrentEpoch y.state).toNat_lt
    have : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    omega
  -- The run keeps that activation. Even a scheduled exit leaves the key active last epoch.
  obtain ⟨later, seen, life⟩ := (run.registryLifecycle_of_pq pq).validators _ w read
  rw [found, Option.some.injEq] at seen
  subst later
  have active : old.activationEpoch ≤ getPreviousEpoch y.state := by
    rw [life.activationEpoch assigned, UInt64.le_iff_toNat_le, getPreviousEpoch_toNat]
    omega
  have live := UInt64.lt_of_le_of_lt (getPreviousEpoch_le y.state) exits
  exact Bool.false_ne_true (idle.symm.trans (isActiveAt_eq_true_iff.mpr
    ⟨old, found, by simp [isActiveValidator, active, live]⟩))

end EthLib.Consensus
