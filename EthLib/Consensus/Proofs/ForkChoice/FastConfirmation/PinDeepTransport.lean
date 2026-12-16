module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJointInflow

/-!
# The end transport past depth 4

This is a piece of the deep pin producer (pq-orbit-swarm task 350, part 2).

`PinDeepEndsTransport` bounds each branch end's kept rise and falls by the call's.

Before the call's epoch the rise it bounds is the kept rise without the due stake, `dueFreeRise`.

`deepRestPart` reads that rise at each end, so the weighted ends meet the call's parts.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.PinJointRun

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The rise that the deep end transport bounds at an end.

Before the call's epoch it is the kept rise without the due stake.

From that epoch it is the kept rise. -/
def deepRestPart (config : Config) (call fin : BeaconState preset fork) (windowEnd : Epoch)
    (z : BeaconState preset fork) (parts : ReserveParts) : ℕ :=
  if getCurrentEpoch z < getCurrentEpoch call then dueFreeRise config z fin windowEnd
  else parts.keptRise

/-- **A run's weighted end rises and falls are at most the call's, weight by weight.**

At each epoch end of the run, the transport bounds the falls and the rise of `deepRestPart`.

So each weighted sum is at most the call's part times the weights of the epochs the run crosses. -/
theorem runDeepEndParts_le_call (call fin : BeaconState preset fork) (windowEnd : Epoch)
    (callParts : ReserveParts) (wRise wFall : ℕ → ℕ) {x y : ForkedBeaconState preset}
    (run : Run config checks x y)
    (bound : ∀ (z : BeaconState preset fork) (u : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨fork, z⟩ = .ok u),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch u.state →
        (getCurrentEpoch z < getCurrentEpoch call →
            dueFreeRise config z fin windowEnd ≤ callParts.keptRise) ∧
          (getCurrentEpoch call ≤ getCurrentEpoch z →
            (pinEndGainLoss config z fin windowEnd).keptRise ≤ callParts.keptRise) ∧
          (pinEndGainLoss config z fin windowEnd).falls ≤ callParts.falls) :
    PinBranchDrift.runEndPartWeightedAt config fin windowEnd
        (deepRestPart config call fin windowEnd) wRise run ≤
        (∑ k ∈ Finset.range ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat),
          wRise k) * callParts.keptRise ∧
      PinBranchDrift.runEndPartWeightedAt config fin windowEnd (fun _ parts => parts.falls) wFall
        run ≤
        (∑ k ∈ Finset.range ((getCurrentEpoch y.state).toNat - (getCurrentEpoch x.state).toNat),
          wFall k) * callParts.falls := by
  refine ⟨PinBranchDrift.runEndPartWeightedAt_le_sum_mul fin windowEnd _ wRise _ run
    fun z u computed member crossing => ?_,
    PinBranchDrift.runEndPartWeightedAt_le_sum_mul fin windowEnd _ wFall _ run
      fun z u computed member crossing => (bound z u computed member crossing).2.2⟩
  obtain ⟨before, after, -⟩ := bound z u computed member crossing
  unfold deepRestPart
  split
  · exact before ‹_›
  · exact after (UInt64.not_lt.mp ‹_›)

end EthLib.Consensus.Models.Network.PinJointRun
