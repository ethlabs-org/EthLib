module

public import EthLib.Consensus.Proofs.Transition.PqRegistrations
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

/-- Queueing a consolidation removes the source and changes no other registered validator. -/
theorem queueConsolidation_registeredEligible {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (ok : queueConsolidation config state electra sourceIndex source targetIndex = .ok after)
    (held : RegisteredValidatorsEligible state heze) : RegisteredValidatorsEligible after heze := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  obtain ⟨inside, written⟩ := setValidator_ok run.writtenOk
  intro r member
  obtain ⟨old, other⟩ := Array.mem_filter.mp member
  change r ∈ (run.written.validatorPqRegistrations heze).data at old
  rw [written] at old
  obtain ⟨v, found, stays, compound⟩ := held r old
  refine ⟨v, ?_, stays, compound⟩
  change run.written.validators.data[r.validatorIndex.toNat]? = some v
  apply getValidator_eq_ok_iff.mp
  rw [getValidator_setValidator_of_ne run.writtenOk (by simpa using other)]
  exact getValidator_eq_ok_iff.mpr found

end EthLib.Consensus
