module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinInflowTargets
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDeepEndPremises

/-!
# C2 with the targets and inflow discharged

pq-orbit-swarm task 350, item C2, on PR 286's target shapes (task 518).

`pinDeepOutsideRiseWithin_of_ends` takes each end's targets `T` and inflow `I` as hypotheses.

Here each end's targets are `pinEndTargets` (`consolidationGain_target_mem`).

Their count over a branch run fits `pinInflowEntryCount` (`Run.crossSum_pinEndTargets_le_of_split`).

Branch A ends at the call, so its count fits the charged entries at `pulled`.

Branch B ends at `counted`, so its count fits the charged entries there, which C2's B share reads.

Each branch reads the inflow to keys outside the charged sources at its own cutoff.

Only `PinSwitchClip` at each end remains open.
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

open PinJointRun in
private theorem crossSum_pinInflowRead_le {g : ForkedBeaconState preset}
    {fin split x : BeaconState preset .pq} (genesis : Genesis config checks g)
    (shared : Run config checks g ⟨.pq, fin⟩)
    (toFin : Run config checks ⟨.pq, fin⟩ ⟨.pq, split⟩)
    (run : Run config checks ⟨.pq, split⟩ ⟨.pq, x⟩)
    (delays : config.UpgradeDelayFits) (caps : CapOrder preset)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (depth : pinDepth x fin - 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (U : Finset ValidatorIndex) :
    run.crossSum (fun z w => ∑ v ∈ U, PinJointRun.pinInflowRead x fin v z w) ≤
      pinConsolidationInflow 1 x fin := by
  rw [Run.crossSum_sum]
  apply le_trans (b := ∑ v ∈ U, pinInflowShare x fin v.toNat)
  · refine Finset.sum_le_sum fun v _ => Int.ofNat_le.mp ?_
    rw [← Run.endAmount_eq_crossSum]
    exact endAmount_pinInflowRead_le_share genesis shared toFin run delays caps apart lookahead
      depth v
  · rw [← Finset.sum_image (g := UInt64.toNat) fun a _ b _ same => UInt64.toNat_inj.mp same]
    exact pinInflowShare_sum_le x fin _

open PinJointRun in
private theorem risen_inflow_le_read {g w : ForkedBeaconState preset}
    {fin split b z x : BeaconState preset .pq} (genesis : Genesis config checks g)
    (shared : Run config checks g ⟨.pq, fin⟩)
    (toFin : Run config checks ⟨.pq, fin⟩ ⟨.pq, split⟩)
    (run : Run config checks ⟨.pq, split⟩ ⟨.pq, x⟩)
    (delays : config.UpgradeDelayFits)
    (depth : pinDepth x fin - 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (same : getCurrentEpoch b = getCurrentEpoch split)
    (pre : Run config checks ⟨.pq, b⟩ ⟨.pq, z⟩)
    (ok : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w)
    (post : Run config checks w ⟨.pq, x⟩) (crossing : getCurrentEpoch z < getCurrentEpoch w.state)
    (U : Finset ValidatorIndex) (weight : ValidatorIndex → ℤ)
    (active : ∀ v, 0 < weight v → ∃ t : Epoch, (getCurrentEpoch z).toNat ≤ t.toNat ∧
      isActiveAt x t v.toNat = true) :
    ∑ v ∈ U.filter (fun v => 0 < (if 0 < weight v then outsideRise deepUp v ⟨.pq, z⟩ w else 0)),
        ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
          if c.targetIndex.toNat = v.toNat then consolidationGain z (getCurrentEpoch z + 1) c
          else 0).sum ≤ ∑ v ∈ U, PinJointRun.pinInflowRead x fin v ⟨.pq, z⟩ w := by
  have early : getCurrentEpoch z < getCurrentEpoch x :=
    UInt64.lt_of_lt_of_le crossing (currentEpoch_le_of_chainSteps post.chainSteps)
  have finZ : getCurrentEpoch fin ≤ getCurrentEpoch z := by
    apply UInt64.le_trans (currentEpoch_le_of_chainSteps toFin.chainSteps)
    change getCurrentEpoch split ≤ _
    rw [← same]
    exact currentEpoch_le_of_chainSteps pre.chainSteps
  refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  intro v mem
  have pos := (Finset.mem_filter.mp mem).2
  split at pos
  next positive =>
    obtain ⟨t, afterZ, live⟩ := active v positive
    -- A charged source has exited before `fin`, whereas this key is still active at `t`.
    have outside : ¬ pinInflowCharged x fin v.toNat := by
      intro charged
      obtain ⟨a, read, exited⟩ := pinInflowCharged_exited genesis shared (toFin.append run)
        (Nat.le_refl _) x delays depth
        (UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps (toFin.append run).chainSteps))
        charged
      obtain ⟨a', read', live'⟩ := isActiveAt_eq_true_iff.mp live
      dsimp only at read exited
      rw [read, Option.some.injEq] at read'
      subst a'
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at live'
      have := UInt64.lt_iff_toNat_lt.mp live'.2
      have := UInt64.le_iff_toNat_le.mp finZ
      omega
    have last : (z.slot + 1) % preset.SLOTS_PER_EPOCH = 0 := slot_last_of_crossing ok crossing
    rw [PinJointRun.pinInflowRead, ite_eq_left ⟨early, outside⟩]
    simp only [pinInflowReadAt, show Fork.pq ≤ Fork.pq by decide, last, ↓reduceDIte,
      ↓reduceIte, le_refl]
  next => exact False.elim (Nat.lt_irrefl _ pos)

/-- **From PQ, `PinDeepOutsideRiseWithin` with each end's targets and inflow discharged (C2).**

It is `pinDeepOutsideRiseWithin_of_ends` at the targets `pinEndTargets` of each end.

Each end still takes `PinSwitchClip` (A2).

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
    (endsA : PinEpochStart (config := config) (checks := checks) g b →
      getCurrentEpoch b = getCurrentEpoch split →
      ∀ {z : BeaconState preset .pq} {w : ForkedBeaconState preset},
      Run config checks ⟨.pq, b⟩ ⟨.pq, z⟩ → advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w →
      Run config checks w ⟨.pq, pulled⟩ → getCurrentEpoch z < getCurrentEpoch w.state →
      PinSwitchClip (config := config) (checks := checks) ⟨.pq, b⟩ ⟨.pq, z⟩)
    (endsB : PinEpochStart (config := config) (checks := checks) g b →
      getCurrentEpoch b = getCurrentEpoch split →
      ∀ {z : BeaconState preset .pq} {w : ForkedBeaconState preset},
      Run config checks ⟨.pq, b⟩ ⟨.pq, z⟩ → advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w →
      Run config checks w ⟨.pq, counted⟩ → getCurrentEpoch z < getCurrentEpoch w.state →
      PinSwitchClip (config := config) (checks := checks) ⟨.pq, b⟩ ⟨.pq, z⟩) :
    PinDeepOutsideRiseWithin (config := config) (checks := checks) pq g b split pulled counted fin
      voters updatesA updatesB toSplit runA runB := by
  have depth : pinDepth pulled fin - 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
    omega
  have depthB : pinDepth counted fin - 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
    unfold pinDepth at short ⊢
    omega
  let U := deepKeys config pq pulled counted fin voters updatesA updatesB
  have countA : runA.crossSum (fun m _ => (pinEndTargets m.state).card) ≤
      pinInflowEntryCount pulled fin :=
    Run.crossSum_pinEndTargets_le_of_split genesis shared toFin runA (Nat.le_refl _) pulled delays
      depth (Nat.le_refl _)
  have countB : runB.crossSum (fun m _ => (pinEndTargets m.state).card) ≤
      pinInflowEntryCountAt (getCurrentEpoch counted) fin :=
    Run.crossSum_pinEndTargets_le_of_split genesis shared toFin runB (Nat.le_refl _) counted delays
      depthB (Nat.le_refl _)
  refine pinDeepOutsideRiseWithin_of_ends window twoSlots seed genesis bands caps activation
    lookahead apart delay delays shared toFin fromGenesis branchA branchB wfPulled wfCounted
    voting near toSplit runA runB (fun m => pinEndTargets m.state) (fun m => pinEndTargets m.state)
    (fun z w => ∑ v ∈ U, PinJointRun.pinInflowRead pulled fin v z w)
    (fun z w => ∑ v ∈ U, PinJointRun.pinInflowRead counted fin v z w)
    (fun start same {z _} pre ok post crossing => ?_)
    (fun start same {z _} pre ok post crossing => ?_)
    ?_ ?_
  · refine ⟨endsA start same pre ok post crossing, fun v _ _ pos =>
      mem_pinEndTargets_of_gain_pos pos, ?_⟩
    exact risen_inflow_le_read genesis shared toFin runA delays depth same pre ok post crossing U
      (fun v => riseWeightA pq pulled voters updatesA v (getCurrentEpoch z).toNat)
      fun _ pos => active_at_pulled_of_riseWeightA_pos window twoSlots genesis fromGenesis branchA
        wfPulled voting pos
  · refine ⟨endsB start same pre ok post crossing, fun v _ _ pos =>
      mem_pinEndTargets_of_gain_pos pos, ?_⟩
    exact risen_inflow_le_read genesis shared toFin runB delays depthB same pre ok post crossing U
      (fun v => riseWeightB pq counted voters updatesB v (getCurrentEpoch z).toNat)
      fun v pos => active_at_counted_of_riseWeightB_pos window twoSlots genesis fromGenesis branchB
        wfCounted (voters := voters) (v := v) pos
  · rw [Run.crossSum_add, Run.crossSum_mul (f := fun m _ => (pinEndTargets m.state).card)]
    rw [Nat.add_comm]
    exact Nat.add_le_add (crossSum_pinInflowRead_le genesis shared toFin runA delays caps apart
      lookahead depth U) (Nat.mul_le_mul_left _ countA)
  · rw [Run.crossSum_add, Run.crossSum_mul (f := fun m _ => (pinEndTargets m.state).card)]
    rw [Nat.add_comm]
    exact Nat.add_le_add (crossSum_pinInflowRead_le genesis shared toFin runB delays caps apart
      lookahead depthB U) (Nat.mul_le_mul_left _ countB)

end EthLib.Consensus.Models.Network
