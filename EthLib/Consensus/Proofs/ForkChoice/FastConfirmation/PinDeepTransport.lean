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

/-- A step's departure charge reads the key's effective balance at the step's input. -/
theorem _root_.EthLib.Consensus.Step.departureCharge_amount {x y : ForkedBeaconState preset}
    (step : Step config checks x y) {c : DirectSafety.DepartureCharge}
    (member : c ∈ step.departureCharges) : c.amount = effectiveAt x c.index := by
  unfold Step.departureCharges at member
  obtain ⟨⟨v, i⟩, inList, hit⟩ := List.mem_filterMap.mp member
  rw [List.mem_zipIdx_iff_getElem?] at inList
  dsimp only at hit inList
  cases found : y.state.validators.data[i]? with
  | none => rw [found] at hit; cases hit
  | some next =>
    rw [found] at hit
    dsimp only at hit
    split at hit
    · rw [Option.some.injEq] at hit
      subst hit
      simp [effectiveAt, ← Array.getElem?_toList, inList]
    · cases hit

/-- **From PQ, a departure booked along a run reads at least the key's start, less its falls.**

The charge reads the key's effective balance at its step's input.

From the run's start to that input, the key falls by at most its end falls. -/
theorem _root_.EthLib.Consensus.Run.departureCharge_amount_ge {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) {c : DirectSafety.DepartureCharge}
    (member : c ∈ run.departureCharges) :
    effectiveAt x c.index - run.keyEndFall c.index ≤ c.amount := by
  induction run with
  | nil => simp [Run.departureCharges] at member
  | @snoc middle after pre step ih =>
    simp only [Run.departureCharges, List.mem_append] at member
    simp only [Run.keyEndFall]
    rcases member with early | here
    · have := ih early
      omega
    · rw [step.departureCharge_amount here]
      have := pre.effectiveAt_sub_le_keyEndFall pq c.index
      omega

/-- **From PQ, repricing the bookings after the split costs at most those keys' end falls.**

Outside the cohort a key's price is its effective balance at the split.

Each booking reads at least that, less the key's end falls along the run to it. -/
theorem repricing_le_keyEndFall {split last pulled fin : BeaconState preset .pq}
    (run : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩) (post : Finset ValidatorIndex)
    (booked : ValidatorIndex → ℕ) (outside : ∀ v ∈ post, pinCohortMember pulled fin v.toNat = false)
    (charged : PinPostBooked config checks run post booked) :
    stake (pinPrice split pulled fin) post - stake booked post ≤
      ∑ v ∈ post, run.keyEndFall v.toNat := by
  unfold stake
  have each : ∀ v ∈ post, pinPrice split pulled fin v ≤ booked v + run.keyEndFall v.toNat := by
    intro v member
    obtain ⟨c, inRun, index, amount⟩ := charged v member
    have ge := run.departureCharge_amount_ge (Nat.le_refl _) inRun
    rw [index, amount] at ge
    have price : pinPrice split pulled fin v = effectiveAt ⟨.pq, split⟩ v.toNat := by
      simp [pinPrice, outside v member, balanceAt, effectiveAt]
    omega
  have := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib] at this
  omega

end EthLib.Consensus.Models.Network
