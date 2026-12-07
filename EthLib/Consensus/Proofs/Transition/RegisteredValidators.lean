module

public import EthLib.Consensus.Proofs.Transition.PqRegistrations
public import EthLib.Consensus.Proofs.Transition.SlashedExit
public import EthLib.Consensus.Transition.Upgrade
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Upgrade

/-!
# Registered validators before the PQ fork

Heze starts with no registrations.
An exit or consolidation removes its source, so no registered validator has an assigned exit.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config}
  {state after : BeaconState preset fork} {heze : .hegota ≤ fork}

/-- No registration is inherited from Gloas. -/
theorem upgradeToHeze_registeredEligible {pre : BeaconState preset .glamsterdam}
    {post : BeaconState preset .hegota} (ok : upgradeToHeze config pre = .ok post) :
    RegisteredValidatorsEligible post (by decide) := by
  obtain rfl := upgradeToHeze_ok_iff.mp ok
  intro r member
  exact (Array.not_mem_empty r member).elim

/-- Before PQ, queueing a consolidation removes the source and changes no other registered validator. -/
theorem queueConsolidation_registeredEligible {electra : .pectra ≤ fork}
    (before : fork < .pq)
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (ok : queueConsolidation config state electra sourceIndex source targetIndex = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  obtain ⟨inside, written⟩ := setValidator_ok run.writtenOk
  intro r member
  change r ∈ (if .pq ≤ fork then run.written.validatorPqRegistrations heze else
    ⟨(run.written.validatorPqRegistrations heze).data.filter (·.validatorIndex != sourceIndex)⟩).data at member
  rw [ite_eq_right (show ¬ .pq ≤ fork from Nat.not_le_of_lt before)] at member
  obtain ⟨old, other⟩ := Array.mem_filter.mp member
  change r ∈ (run.written.validatorPqRegistrations heze).data at old
  rw [written] at old
  obtain ⟨v, found, stays, compound⟩ := held r old
  refine ⟨v, ?_, stays, compound⟩
  change run.written.validators.data[r.validatorIndex.toNat]? = some v
  apply getValidator_eq_ok_iff.mp
  rw [getValidator_setValidator_of_ne run.writtenOk (by simpa using other)]
  exact getValidator_eq_ok_iff.mpr found

/-- From genesis, a validator with no assigned exit cannot withdraw and has not been slashed. -/
theorem Run.unassignedExit {g x : ForkedBeaconState preset} {checks : SignatureChecks}
    (run : Run config checks g x) (genesis : Genesis config checks g)
    (caps : CapOrder preset) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {i : Nat} {v : Validator} (found : x.state.validators.data[i]? = some v)
    (unassigned : v.exitEpoch = FAR_FUTURE_EPOCH) :
    v.withdrawableEpoch = FAR_FUTURE_EPOCH ∧ v.slashed = false := by
  have ordered := run.exitWithdrawableOrder genesis v (Array.mem_of_getElem? found)
  rw [unassigned] at ordered
  refine ⟨UInt64.le_antisymm ?_ ordered, ?_⟩
  · exact UInt64.le_iff_toNat_le.mpr (Nat.le_pred_of_lt v.withdrawableEpoch.toNat_lt)
  · cases flag : v.slashed with
    | false => rfl
    | true => exact (run_slashed_exit_assigned run genesis caps delay i v found flag unassigned).elim

end EthLib.Consensus
