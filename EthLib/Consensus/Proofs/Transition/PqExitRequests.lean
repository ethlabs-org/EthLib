module

public import EthLib.Consensus.Proofs.Frames
public import EthLib.Consensus.Proofs.Transition.PqRegistrations

/-!
# Proofs: the exit requests of PQ

From Izar, an exit request of a parent payload writes at most the fields of the registry.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {state after : BeaconState preset fork}

/-- From Izar, an exit request writes at most the fields that the mutators of the registry write. -/
theorem writesRegistry_processVoluntaryExitRequest {config : Config} {pq : .izar ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    WritesRegistry state after := by
  obtain rfl | ⟨_, initiated⟩ := processVoluntaryExitRequest_cases computed
  · exact .refl _
  · exact writesRegistry_initiateValidatorExit initiated

end EthLib.Consensus
