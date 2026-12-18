module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinInflowTargets
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDeepEndPremises

/-!
# C2 with the targets discharged

pq-orbit-swarm task 350, item C2, on PR 286's target shapes (task 518).

`pinDeepOutsideRiseWithin_of_ends` takes each end's targets `T` and inflow `I` as hypotheses.

Here each end's targets are `pinEndTargets` (`consolidationGain_target_mem`).

Their count over a branch run fits `pinInflowEntryCount` (`Run.crossSum_pinEndTargets_le_of_split`).

Branch A ends at the call, so its count fits the charged entries at `pulled`.

Branch B ends at `counted`, so its count fits the charged entries there, which C2's B share reads.

So both counts close.

What stays open is named: `PinSwitchClip` at each end, and each branch's inflow mass.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety PinDeepJoint

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Per-end amounts that add, add over a run's ends. -/
theorem _root_.EthLib.Consensus.Run.crossSum_add {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (f g : ForkedBeaconState preset → ForkedBeaconState preset → ℕ) :
    run.crossSum (fun m l => f m l + g m l) = run.crossSum f + run.crossSum g := by
  induction run with
  | nil => rfl
  | snoc pre step ih =>
    simp only [Run.crossSum, ih]
    split <;> omega

/-- A per-end amount scaled by a constant scales over a run's ends. -/
theorem _root_.EthLib.Consensus.Run.crossSum_mul {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (c : ℕ)
    (f : ForkedBeaconState preset → ForkedBeaconState preset → ℕ) :
    run.crossSum (fun m l => c * f m l) = c * run.crossSum f := by
  induction run with
  | nil => simp [Run.crossSum]
  | snoc pre step ih =>
    simp only [Run.crossSum, ih]
    split <;> simp [Nat.mul_add]

/-- **A key with positive consolidation inflow at an end is one of the end's targets.** -/
theorem mem_pinEndTargets_of_gain_pos {z : BeaconState preset .pq} {v : ValidatorIndex}
    (pos : 0 < ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
      if c.targetIndex.toNat = v.toNat then consolidationGain z (getCurrentEpoch z + 1) c
      else 0).sum) :
    v.toNat ∈ pinEndTargets z := by
  obtain ⟨x, member, xpos⟩ := List.exists_mem_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp pos)
  obtain ⟨c, inQueue, rfl⟩ := List.mem_map.mp member
  by_cases named : c.targetIndex.toNat = v.toNat
  · simp only [named, ↓reduceIte] at xpos
    rw [← named]
    exact consolidationGain_target_mem (by decide) inQueue (Nat.pos_of_ne_zero xpos)
  · simp [named] at xpos

/-- **From PQ, `PinDeepOutsideRiseWithin` with each end's targets discharged (C2).**

It is `pinDeepOutsideRiseWithin_of_ends` at the targets `pinEndTargets` of each end.

Each end still takes `PinSwitchClip` (A2) and its inflow `I`; each branch takes its inflow mass.

Branch B's run ends at `counted`, so its count fits the charged entries there.

`PinDeepOutsideRiseWithin` reads B's share at `counted`'s epoch, so both branches' counts close. -/
theorem pinDeepOutsideRiseWithin_of_clip (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (seed : preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 63)
    {g : ForkedBeaconState preset} (genesis : Genesis (config := config) (checks := checks) g)
    (bands : preset.IncrementWithinUpwardBand) (caps : CapOrder preset)
    (activation : ActivationWithinMaxEffective preset)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits) {pq : .pq ≤ Fork.pq}
    {b split pulled counted fin : BeaconState preset .pq} {voters : Finset ValidatorIndex}
    {updatesA updatesB : List (BeaconState preset .pq)}
    (shared : Run config checks g ⟨.pq, fin⟩)
    (toFin : Run config checks ⟨.pq, fin⟩ ⟨.pq, split⟩)
    (fromGenesis : Run config checks g ⟨.pq, split⟩)
    (branchA : PinBranchUpdates config checks pq split pulled updatesA)
    (branchB : PinBranchUpdates config checks pq split counted updatesB)
    (wfPulled : AttestingSetsWellFormed pulled) (wfCounted : AttestingSetsWellFormed counted)
    (voting : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled))
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (short : pinDepth pulled fin ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (toSplit : Run config checks ⟨.pq, b⟩ ⟨.pq, split⟩)
    (runA : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩)
    (runB : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩)
    (IA IB : ForkedBeaconState preset → ForkedBeaconState preset → ℕ)
    (endsA : PinEpochStart (config := config) (checks := checks) g b →
      getCurrentEpoch b = getCurrentEpoch split →
      ∀ {z : BeaconState preset .pq} {w : ForkedBeaconState preset},
      Run config checks ⟨.pq, b⟩ ⟨.pq, z⟩ → advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w →
      Run config checks w ⟨.pq, pulled⟩ → getCurrentEpoch z < getCurrentEpoch w.state →
      PinSwitchClip (config := config) (checks := checks) ⟨.pq, b⟩ ⟨.pq, z⟩ ∧
      ∑ v ∈ (deepKeys config pq pulled counted fin voters updatesA updatesB).filter (fun v =>
          0 < (if 0 < riseWeightA pq pulled voters updatesA v (getCurrentEpoch z).toNat
            then outsideRise deepUp v ⟨.pq, z⟩ w else 0)),
          ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
            if c.targetIndex.toNat = v.toNat then consolidationGain z (getCurrentEpoch z + 1) c
            else 0).sum ≤ IA ⟨.pq, z⟩ w)
    (endsB : PinEpochStart (config := config) (checks := checks) g b →
      getCurrentEpoch b = getCurrentEpoch split →
      ∀ {z : BeaconState preset .pq} {w : ForkedBeaconState preset},
      Run config checks ⟨.pq, b⟩ ⟨.pq, z⟩ → advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w →
      Run config checks w ⟨.pq, counted⟩ → getCurrentEpoch z < getCurrentEpoch w.state →
      PinSwitchClip (config := config) (checks := checks) ⟨.pq, b⟩ ⟨.pq, z⟩ ∧
      ∑ v ∈ (deepKeys config pq pulled counted fin voters updatesA updatesB).filter (fun v =>
          0 < (if 0 < riseWeightB pq counted voters updatesB v (getCurrentEpoch z).toNat
            then outsideRise deepUp v ⟨.pq, z⟩ w else 0)),
          ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
            if c.targetIndex.toNat = v.toNat then consolidationGain z (getCurrentEpoch z + 1) c
            else 0).sum ≤ IB ⟨.pq, z⟩ w)
    (massA : runA.crossSum IA ≤ pinConsolidationInflow 1 pulled fin)
    (massB : runB.crossSum IB ≤ pinConsolidationInflowAt (getCurrentEpoch counted) 1 fin) :
    PinDeepOutsideRiseWithin (config := config) (checks := checks) pq g b split pulled counted fin
      voters updatesA updatesB toSplit runA runB := by
  have depth : pinDepth pulled fin - 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
    omega
  have countA : runA.crossSum (fun m _ => (pinEndTargets m.state).card) ≤
      pinInflowEntryCount pulled fin :=
    Run.crossSum_pinEndTargets_le_of_split genesis shared toFin runA (Nat.le_refl _) pulled delays
      depth (Nat.le_refl _)
  have countB : runB.crossSum (fun m _ => (pinEndTargets m.state).card) ≤
      pinInflowEntryCountAt (getCurrentEpoch counted) fin :=
    Run.crossSum_pinEndTargets_le_of_split genesis shared toFin runB (Nat.le_refl _) counted delays
      (show pinDepth counted fin - 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat by
        unfold pinDepth at short ⊢
        omega) (Nat.le_refl _)
  refine pinDeepOutsideRiseWithin_of_ends window twoSlots seed genesis bands caps activation
    lookahead apart delay delays shared toFin fromGenesis branchA branchB wfPulled wfCounted
    voting near toSplit runA runB (fun m => pinEndTargets m.state) (fun m => pinEndTargets m.state)
    IA IB (fun start same {_ _} pre ok post crossing => ?_)
    (fun start same {_ _} pre ok post crossing => ?_)
    ?_ ?_
  · obtain ⟨clip, inflow⟩ := endsA start same pre ok post crossing
    exact ⟨clip, fun v _ _ pos => mem_pinEndTargets_of_gain_pos pos, inflow⟩
  · obtain ⟨clip, inflow⟩ := endsB start same pre ok post crossing
    exact ⟨clip, fun v _ _ pos => mem_pinEndTargets_of_gain_pos pos, inflow⟩
  · rw [Run.crossSum_add, Run.crossSum_mul (f := fun m _ => (pinEndTargets m.state).card)]
    have := Nat.mul_le_mul_left preset.upwardBand countA
    omega
  · rw [Run.crossSum_add, Run.crossSum_mul (f := fun m _ => (pinEndTargets m.state).card)]
    have := Nat.mul_le_mul_left preset.upwardBand countB
    omega

end EthLib.Consensus.Models.Network
