module

public import EthLib.Consensus.Proofs.Frames
public import EthLib.Consensus.Proofs.Transition.PqRegistrations
import EthLib.Consensus.Proofs.Transition.PqReserveExit

/-!
# Proofs: the exit requests of PQ

From PQ, an exit request of a parent payload writes at most the fields of the registry.

It sits apart from the registration requests, so their proofs need not import the fast exit.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {state after : BeaconState preset fork}

/-- From PQ, an exit request writes at most the fields that the mutators of the registry write. -/
theorem writesRegistry_processVoluntaryExitRequest {config : Config} {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    WritesRegistry state after := by
  obtain rfl | ⟨_, reserve⟩ | ⟨_, initiated⟩ := processVoluntaryExitRequest_cases computed
  · exact .refl _
  · obtain ⟨_, _, -, -, set⟩ := PqDeposits.initiateReserveExit_success reserve
    exact writesRegistry_setValidator set
  · exact writesRegistry_initiateValidatorExit initiated

end EthLib.Consensus
