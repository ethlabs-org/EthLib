module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.WsPeriod
public import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
public import EthLib.Consensus.Proofs.Transition.SlashedExit

/-!
# How long an accountable key stays slashable at PQ

A validator cannot withdraw for `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` epochs after an active epoch.

So an accountable key stays slashable that long after its vote (pq-orbit-swarm task 481).
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **A validator active in an epoch cannot withdraw until the delay after it.**

Take a run from genesis and a validator of its end that is active in epoch `e` there.

Its exit is after `e`, and its withdrawable epoch is the delay after its exit, or the far future.

From PQ an exit that the upgrade lowered to the fork epoch is excluded, by `fell`. -/
theorem withdrawable_of_active {g y : ForkedBeaconState preset} (run : Run config checks g y)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (fits : config.UpgradeDelayFits)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {i : Nat} {v : Validator} (found : y.state.validators.data[i]? = some v) {e : Epoch}
    (active : isActiveValidator v e = true)
    (fell : .pq ≤ y.fork → v.exitEpoch ≠ config.PQ_FORK_EPOCH) :
    e.toNat + 1 + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤ v.withdrawableEpoch.toNat ∨
      v.withdrawableEpoch = FAR_FUTURE_EPOCH := by
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
  obtain ⟨activated, unexited⟩ := active
  have exitAfter := UInt64.lt_iff_toNat_lt.mp unexited
  -- An exit before an activation, or an activation at the far future, leaves no active epoch.
  have entered : ¬ v.exitEpoch < v.activationEpoch := fun before =>
    UInt64.lt_irrefl _ (UInt64.lt_of_lt_of_le before (UInt64.le_trans activated
      (UInt64.le_of_lt unexited)))
  have farTop := v.exitEpoch.toNat_lt
  have farVal : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  by_cases far : v.exitEpoch = FAR_FUTURE_EPOCH
  · -- With no exit set, the validator is unslashed, and it has no withdrawable epoch either.
    cases flag : v.slashed
    · rcases run.withdrawable_eq_exit_delay genesis fits i v found flag with
        ⟨-, never⟩ | equal | ⟨pq, unqueued⟩
      · exact .inr never
      · have := v.withdrawableEpoch.toNat_lt
        rw [far, farVal] at equal
        omega
      · rcases unqueued with activationFar | atFork | before
        · exact absurd (activationFar ▸ far ▸ (UInt64.lt_of_le_of_lt activated unexited))
            (UInt64.lt_irrefl _)
        · exact absurd atFork (fell pq)
        · exact absurd before.1 entered
    · exact absurd far (run_slashed_exit_assigned run genesis caps delay i v found flag)
  · rcases run.exit_withdrawable_delay genesis fits i v found far with waits | ⟨pq, unqueued⟩
    · exact .inl (by omega)
    · rcases unqueued with activationFar | atFork | before
      · -- An activation at the far future is after every exit that is not the far future.
        have := UInt64.le_iff_toNat_le.mp (UInt64.le_trans activated (UInt64.le_of_lt unexited))
        rw [activationFar, farVal] at this
        exact absurd (UInt64.toNat_inj.mp (by rw [farVal]; omega)) far
      · exact absurd atFork (fell pq)
      · exact absurd before.1 entered


/-- **A processed attestation targets the epoch of its slot, and its slot is not after the state.**

`process_attestation` checks both at every fork. -/
theorem processAttestation_slot {fork : Fork} {state after : BeaconState preset fork}
    {parentSlot : Slot}
    {attestation : Attestation preset fork}
    (ok : processAttestation config checks state parentSlot attestation = .ok after) :
    attestation.data.target.epoch = computeEpochAtSlot preset attestation.data.slot ∧
      attestation.data.slot.toNat ≤ state.slot.toNat := by
  by_cases altair : .altair ≤ fork
  · rw [processAttestation_of_altair altair, processAttestationAltair_eq_ok_iff] at ok
    obtain ⟨⟨-, target, early, -⟩, -⟩ := ok
    exact ⟨target, by omega⟩
  · simp only [processAttestation, altair, ↓reduceDIte, bind_ok_iff] at ok
    obtain ⟨u1, -, u2, slotEpoch, earliest, earliestOk, u3, early, -⟩ := ok
    rw [ensure_ok_iff] at slotEpoch early
    simp only [liftAccessor, liftArith, mapError_ok_iff, Uint64.addChecked_ok_iff] at earliestOk
    have := UInt64.le_iff_toNat_le.mp early
    exact ⟨slotEpoch, by omega⟩

end EthLib.Consensus.DirectSafety
