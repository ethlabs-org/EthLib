module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJointInflow
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDeepEnds

/-!
# The end transport past depth 4

This is a piece of the deep pin producer (pq-orbit-swarm task 350, part 2).

The deep end bounds charge each end its kept rise and falls at its own fixed epoch.

`PinDeepEndsTransport` bounds those parts by the call's, so the weighted ends meet the call.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **A run's weighted deep end parts are at most the call's, weight by weight.**

At each epoch end of the run, the end's own kept rise and falls are at most the call's parts.

So each weighted sum is at most the call's part times the weights of the epochs the run crosses. -/
theorem runDeepEndParts_le_call (fin : BeaconState preset .pq) (windowEnd : Epoch)
    (callParts : ReserveParts) (wRise wFall : ℕ → ℕ) {x y : ForkedBeaconState preset}
    (run : Run config checks x y)
    (bound : ∀ (z : BeaconState preset .pq) (u : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok u),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch u.state →
        (pinEndGainLoss config z fin (activityFixedEpoch z)).keptRise ≤ callParts.keptRise ∧
          (pinEndGainLoss config z fin (activityFixedEpoch z)).falls ≤ callParts.falls) :
    PinBranchDrift.runEndPartWeightedAt config fin windowEnd (deepRestPart config fin) wRise
        run ≤
        (∑ k ∈ Finset.range ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat),
          wRise k) * callParts.keptRise ∧
      PinBranchDrift.runEndPartWeightedAt config fin windowEnd (deepFallPart config fin) wFall
        run ≤
        (∑ k ∈ Finset.range ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat),
          wFall k) * callParts.falls :=
  ⟨PinBranchDrift.runEndPartWeightedAt_le_sum_mul fin windowEnd _ wRise _ run
      fun z u computed member crossing => (bound z u computed member crossing).1,
    PinBranchDrift.runEndPartWeightedAt_le_sum_mul fin windowEnd _ wFall _ run
      fun z u computed member crossing => (bound z u computed member crossing).2⟩

end EthLib.Consensus.Models.Network
