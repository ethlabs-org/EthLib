module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve
public import EthLib.Consensus.Proofs.DirectSafety.IntervalFunding
import EthLib.Consensus.Proofs.Transition.Totality.PendingDeposits
import EthLib.Consensus.Proofs.Transition.ActiveKept

/-!
# The deposit carry along the deep pin's window (pq-orbit-swarm task 350)

From PQ, a run's deposit credits and final carry are within its starting carry and one churn per epoch.

The churn of deposits is at most `MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS` from Gloas.

So the carry at a split is at most the carry at the finalized state and that churn per epoch between.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.PinDeepCarry

open Base DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The carry that `fundingCarry` reads is the pin's carry, `pinDepositCarry`. -/
theorem fundingCarry_eq (s : BeaconState preset fork) :
    fundingCarry ⟨fork, s⟩ = pinDepositCarry s := rfl

/-- From PQ, a run's deposit credits and final carry fit its first carry and one churn per epoch.

The churn is `MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS`, the cap of the deposit churn from Gloas. -/
theorem carry_add_credits_le {g : ForkedBeaconState preset} {x y : BeaconState preset fork}
    (pq : .pq ≤ fork) (genesis : Genesis config checks g) (shared : Run config checks g ⟨fork, x⟩)
    (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    ∃ events, tail.balanceEvents (getCurrentEpoch y).toNat = .ok events ∧
      pinDepositCarry y + (events.map funding_deposit_credit).sum ≤ pinDepositCarry x +
        config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat *
          ((getCurrentEpoch y).toNat - (getCurrentEpoch x).toNat) := by
  obtain ⟨events, replayed, -⟩ := Run.balanceEvents_bounded shared tail genesis
    (getCurrentEpoch y).toNat
  refine ⟨events, replayed, ?_⟩
  have gloas : ∀ f : Fork, fork ≤ f → .glamsterdam ≤ f := fun _ le =>
    Nat.le_trans (Nat.le_trans (by decide) pq) le
  have bound := funding_deposit_run_rate shared tail genesis (getCurrentEpoch y).toNat
    (Nat.le_succ _) events replayed (fun _ => by omega)
    (fun _ => config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat)
    (fun pre _ _ _ _ cached reset churn _ _ _ churnOk => by
      have capped := depositChurnLimit_le_cap churnOk
      unfold depositChurnCap at capped
      have early := gloas _ (fork_le_of_chainSteps pre.chainSteps)
      simpa only [early, ↓reduceIte] using capped)
  simp only [fundingCarry_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_id] at bound
  linarith

/-- From PQ, the carry at a later state is at most the earlier carry and one churn per epoch. -/
theorem carry_le {g : ForkedBeaconState preset} {x y : BeaconState preset fork}
    (pq : .pq ≤ fork) (genesis : Genesis config checks g) (shared : Run config checks g ⟨fork, x⟩)
    (tail : Run config checks ⟨fork, x⟩ ⟨fork, y⟩)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    pinDepositCarry y ≤ pinDepositCarry x +
      config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat *
        ((getCurrentEpoch y).toNat - (getCurrentEpoch x).toNat) := by
  obtain ⟨events, -, bound⟩ := carry_add_credits_le pq genesis shared tail withdrawDelay
  omega

end EthLib.Consensus.Models.Network.PinDeepCarry
