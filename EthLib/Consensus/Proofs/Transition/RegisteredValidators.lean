module

public import EthLib.Consensus.Proofs.Transition.PqRegistrations
public import EthLib.Consensus.Proofs.Transition.RegisteredEligible
public import EthLib.Consensus.Proofs.Transition.SlashedExit
public import EthLib.Consensus.Transition.Upgrade
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Upgrade

/-!
# Validators before the PQ fork

From genesis, a validator with no assigned exit cannot withdraw and has not been slashed.

A compounding validator in a reachable Heze state is within the Electra cap.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config}
  {state after : BeaconState preset fork} {heze : .hegota ≤ fork ∧ fork < .pq}

/-- From genesis, a validator with no assigned exit cannot withdraw and has not been slashed. -/
theorem Run.unassignedExit {g x : ForkedBeaconState preset} {checks : SignatureChecks}
    (run : Run config checks g x) (genesis : Genesis config checks g)
    (caps : CapOrder preset) (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {i : Nat} {v : Validator} (found : x.state.validators.data[i]? = some v)
    (unassigned : v.exitEpoch = FAR_FUTURE_EPOCH) :
    v.withdrawableEpoch = FAR_FUTURE_EPOCH ∧ v.slashed = false := by
  refine ⟨run.withdrawable_far_of_exit_far genesis v (Array.mem_of_getElem? found) unassigned, ?_⟩
  cases flag : v.slashed with
    | false => rfl
    | true =>
      exact (run_slashed_exit_assigned run genesis caps delay i v found flag unassigned).elim

/-- Every compounding validator in a reachable Heze state is within the Electra cap. -/
theorem Run.heze_compounding_balance_le {g : ForkedBeaconState preset}
    {pre : BeaconState preset .hegota} {checks : SignatureChecks}
    (run : Run config checks g ⟨.hegota, pre⟩) (genesis : Genesis config checks g)
    (caps : CapOrder preset) {v : Validator} (mem : v ∈ pre.validators.data)
    (compound : hasCompoundingWithdrawalCredential v = true) :
    v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
  -- Genesis caps each balance, so it is within its bound; before PQ the bound is the cap.
  have bound :=
    (Internal.CapStep.run run caps
      fun _ late => absurd late (by show ¬Fork.izar ≤ Fork.hegota; decide)).1.capped
    (fun izar => absurd (genesis.phase0 ▸ izar) (by decide))
    (fun u member => UInt64.le_trans (genesis.effectiveBalance_capped u member)
      (withdrawalMaxEffectiveBalance_le_capBoundAt fun izar =>
        absurd (genesis.phase0 ▸ izar) (by decide))) v mem
  rw [capBoundAt_of_lt_izar (show Fork.hegota < .izar by decide)] at bound
  simpa [withdrawalMaxEffectiveBalance, show Fork.pectra ≤ .hegota by decide,
    show ¬Fork.izar ≤ .hegota by decide, getMaxEffectiveBalance, compound] using bound

end EthLib.Consensus
