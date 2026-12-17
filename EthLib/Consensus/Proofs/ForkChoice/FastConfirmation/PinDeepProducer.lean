module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDeepTransport
import EthLib.Consensus.Proofs.ForkChoice.AttestingSetsHold
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ReachedExitKept
import EthLib.Consensus.Proofs.Transition.SlashedFlags

/-!
# The deep pin producer

This is part 2b of pq-orbit-swarm task 350, pq-orbit-swarm task 517.

Past depth 4, `PinDeepEndsTransport` and the outside-rise bound give
`PinDeepBalanceDriftWithinCharged`.

The deep joint bound weighs each branch end at its own kept rise and falls.

The transport bounds those by the call's parts, and the weights fit `pinDeepWeightedEnds`.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

namespace PinDeepProducer

/-- A sum of a constant plus `f` over a range at most `m`, by the constant's count and `f` to `m`. -/
theorem sum_add_le (c : ℕ) (f : ℕ → ℕ) {n m : ℕ} (le : n ≤ m) :
    ∑ k ∈ Finset.range n, (c + f k) ≤ c * m + ∑ k ∈ Finset.range m, f k := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have := Finset.sum_le_sum_of_subset (f := f) (Finset.range_subset_range.mpr le)
  have := Nat.mul_le_mul_left c le
  rw [Nat.mul_comm n c]
  omega

/-- **Past depth 4, the joint bound's end weights fit `pinDeepWeightedEnds`.**

Branch A crosses at most `d - 2` ends after the split, and branch B at most `d - 1`.

Their base weights are the gain and loss weights; their extras sum to `4 * d - 10` on the
kept rise (`risesExtra_eq`) and at most `pinDeepFalls d` on the falls (`fallsLast_le`). -/
theorem weights_le (parts : ReserveParts) {d nA nB : ℕ} (deep : 5 ≤ d) (endsA : nA ≤ d - 2)
    (endsB : nB ≤ d - 1) (kept : parts.keptRise ≤ parts.gain) (falls : parts.falls ≤ parts.loss) :
    (∑ k ∈ Finset.range nA, (2 + PinDeepGeneric.riseExtraA d k)) * parts.keptRise +
        (∑ k ∈ Finset.range nA, (4 + PinDeepKeyPath.fallLastA d k)) * parts.falls +
        (∑ k ∈ Finset.range nB, (3 + PinDeepGeneric.riseExtraB d k)) * parts.keptRise +
        (∑ k ∈ Finset.range nB, (2 + PinDeepKeyPath.fallLastB d k)) * parts.falls ≤
      pinDeepWeightedEnds parts d := by
  have rA := sum_add_le 2 (PinDeepGeneric.riseExtraA d) endsA
  have fA := sum_add_le 4 (PinDeepKeyPath.fallLastA d) endsA
  have rB := sum_add_le 3 (PinDeepGeneric.riseExtraB d) endsB
  have fB := sum_add_le 2 (PinDeepKeyPath.fallLastB d) endsB
  have rises := PinDeepGeneric.risesExtra_eq d deep
  have fallsLe := PinDeepKeyPath.fallsLast_le d deep
  unfold pinDeepWeightedEnds
  generalize ∑ k ∈ Finset.range (d - 2), PinDeepGeneric.riseExtraA d k = xA at rA rises
  generalize ∑ k ∈ Finset.range (d - 1), PinDeepGeneric.riseExtraB d k = xB at rB rises
  generalize ∑ k ∈ Finset.range (d - 2), PinDeepKeyPath.fallLastA d k = yA at fA fallsLe
  generalize ∑ k ∈ Finset.range (d - 1), PinDeepKeyPath.fallLastB d k = yB at fB fallsLe
  generalize d - 2 = a at rA fA
  generalize d - 1 = b at rB fB
  calc _ ≤ (2 * a + xA) * parts.keptRise + (4 * a + yA) * parts.falls +
          (3 * b + xB) * parts.keptRise + (2 * b + yB) * parts.falls := by
        gcongr
    _ = a * (2 * parts.keptRise + 4 * parts.falls) + b * (3 * parts.keptRise + 2 * parts.falls) +
          (yA + yB) * parts.falls + (xA + xB) * parts.keptRise := by ring
    _ ≤ _ := by
        rw [rises]
        gcongr

/-- **From PQ, a state of a later epoch than `fin`'s, on a run from it, has its epoch's start.**

That start is on the run, so `fin` reaches it, and it keeps the hysteresis band. -/
theorem epochStart_after {g : ForkedBeaconState preset} {fin : BeaconState preset .pq}
    (genesis : Genesis config checks g) (bands : preset.IncrementWithinUpwardBand)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (toFin : Run config checks g ⟨.pq, fin⟩) :
    ∀ {y : ForkedBeaconState preset} (_ : Run config checks ⟨.pq, fin⟩ y),
      getCurrentEpoch fin < getCurrentEpoch y.state →
      ∃ st : BeaconState preset .pq, Nonempty (Run config checks ⟨.pq, fin⟩ ⟨.pq, st⟩) ∧
        Nonempty (Run config checks ⟨.pq, st⟩ y) ∧ Hysteresis st ∧
        getCurrentEpoch y.state = getCurrentEpoch st := by
  intro y run
  induction run with
  | nil => intro later; exact absurd later (UInt64.lt_irrefl _)
  | @snoc middle after pre step ih =>
    intro later
    have middlePq : middle.fork = .pq :=
      PinBranchDrift.eq_pq_of_le (fork_le_of_chainSteps pre.chainSteps)
    have afterPq : after.fork = .pq :=
      PinBranchDrift.eq_pq_of_le (fork_le_of_chainSteps (pre.snoc step).chainSteps)
    obtain ⟨mf, ms⟩ := middle
    obtain ⟨af, as⟩ := after
    dsimp only at middlePq afterPq
    subst middlePq
    subst afterPq
    have stepLe := currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps
    by_cases cross : getCurrentEpoch ms < getCurrentEpoch as
    · obtain ⟨ok, rfl⟩ := step.eq_slot_of_crossing cross
      exact ⟨as, ⟨pre.snoc (.slot ok)⟩, ⟨.nil⟩,
        hysteresis_of_run_slot genesis bands caps activation (toFin.append pre) ok
          (slot_mod_eq_zero_of_crossing ok cross), rfl⟩
    · have sameE : getCurrentEpoch as = getCurrentEpoch ms :=
        UInt64.le_antisymm (UInt64.not_lt.mp cross) stepLe
      obtain ⟨st, fromFin, ⟨toY⟩, banded, epochM⟩ := ih (by rw [← sameE]; exact later)
      exact ⟨st, fromFin, ⟨toY.snoc step⟩, banded, sameE.trans epochM⟩

/-- With at least two slots in an epoch, every current epoch is below the far future one. -/
theorem epoch_lt_far {fork : Fork} (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (state : BeaconState preset fork) : getCurrentEpoch state < FAR_FUTURE_EPOCH := by
  have small := PinBranchDrift.epoch_twice_lt twoSlots state
  have top : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := by decide
  exact UInt64.lt_iff_toNat_lt.mpr (by omega)

/-- **From PQ, `fin`'s queue has nothing due for a key outside the cohort and not due.**

The key's exit is still open at a state that `fin` reaches.

A key of `fin`'s registry is then unslashed and exits later there, so it is not due
(`dueAmount_eq_zero_of_not_dueMember`).

`fin`'s queue names only keys of its registry, so it names no other key. -/
theorem dueAmount_eq_zero_of_open {g : ForkedBeaconState preset}
    {fin pulled : BeaconState preset .pq} {y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (toFin : Run config checks g ⟨.pq, fin⟩) (fromFin : Run config checks ⟨.pq, fin⟩ y)
    {v : ValidatorIndex} (notDue : pinDueMember pulled fin v.toNat = false)
    (outside : pinCohortMember pulled fin v.toNat = false) {old : Validator}
    (found : y.state.validators.data[v.toNat]? = some old)
    (open_ : old.exitEpoch = FAR_FUTURE_EPOCH) :
    PinPartialQueue.dueAmount ((getCurrentEpoch pulled).toNat + 1) v
      (fin.pendingPartialWithdrawals (by decide)).data.toList = 0 := by
  cases atFin : fin.validators.data[v.toNat]? with
  | some w =>
    have clean : w.slashed = false := by
      cases marked : w.slashed
      · rfl
      · obtain ⟨later, atY, laterMarked⟩ := fromFin.slashedPersistence v.toNat w atFin marked
        rw [found, Option.some.injEq] at atY
        subst atY
        exact absurd open_ (run_slashed_exit_assigned (toFin.append fromFin) genesis caps
          (by omega) v.toNat old found laterMarked)
    have live : getCurrentEpoch fin < w.exitEpoch := by
      apply UInt64.lt_iff_toNat_lt.mpr
      apply Nat.lt_of_not_le
      intro reached
      have far : w.exitEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
        have := UInt64.lt_iff_toNat_lt.mp (epoch_lt_far twoSlots fin)
        rw [← far] at this
        omega
      obtain ⟨later, atY, same⟩ := fromFin.reachedExitsKept.2 v.toNat w atFin far reached
      rw [found, Option.some.injEq] at atY
      subst atY
      exact far (same ▸ open_)
    exact dueAmount_eq_zero_of_not_dueMember notDue outside atFin clean live
  | none =>
    have beyond : fin.validators.data.size ≤ v.toNat := by
      by_contra inside
      rw [Array.getElem?_eq_getElem (by omega)] at atFin
      cases atFin
    have inside := (Run.invariant genesis.invariant toFin).partialWithdrawalsInside
      (show Fork.pectra ≤ Fork.pq by decide)
    unfold PinPartialQueue.dueAmount
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    intro entry member hit
    simp only [decide_eq_true_eq] at hit
    have named : entry.validatorIndex.toNat < fin.validators.data.size :=
      inside entry (Array.mem_toList_iff.mp member)
    rw [hit.1] at named
    omega

/-- **From PQ, a key not upcoming, not due and with an open exit keeps its effective balance.**

The end is after `fin`'s epoch, so `fin` reaches the start of the end's epoch.

The queue pays the key nothing (`dueAmount_eq_zero_of_open`), and it is unslashed.

So the epoch charges it nothing, and the idle key keeps its effective balance. -/
theorem kept_of_open {g : ForkedBeaconState preset} {fin pulled z : BeaconState preset .pq}
    {u : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (bands : preset.IncrementWithinUpwardBand) (caps : CapOrder preset)
    (activation : ActivationWithinMaxEffective preset)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (toFin : Run config checks g ⟨.pq, fin⟩) (fromFin : Run config checks ⟨.pq, fin⟩ ⟨.pq, z⟩)
    (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok u)
    (cross : getCurrentEpoch z < getCurrentEpoch u.state)
    (later : getCurrentEpoch fin < getCurrentEpoch z) (within : z.RegistryWithinLimit)
    (short : (getCurrentEpoch pulled).toNat + 1 < (getCurrentEpoch fin).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (endpoint : (getCurrentEpoch z).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    {v : ValidatorIndex} (notDue : pinDueMember pulled fin v.toNat = false)
    (outside : pinCohortMember pulled fin v.toNat = false)
    (open_ : (z.validators.data[v.toNat]?).all (·.exitEpoch == FAR_FUTURE_EPOCH) = true)
    (notUp : pinUpcomingAt z (activityFixedEpoch z) v.toNat = false) :
    effectiveAt ⟨.pq, z⟩ v.toNat ≤ effectiveAt u v.toNat := by
  cases found : z.validators.data[v.toNat]? with
  | none => simp [effectiveAt, found]
  | some old =>
    have far : old.exitEpoch = FAR_FUTURE_EPOCH := by
      simpa [found] using open_
    have history := toFin.append fromFin
    have exits : getCurrentEpoch z < old.exitEpoch := by
      rw [far]
      exact epoch_lt_far twoSlots z
    have unslashed : old.slashed = false := by
      cases marked : old.slashed
      · rfl
      · exact absurd far (run_slashed_exit_assigned history genesis caps (by omega) v.toNat old
          found marked)
    obtain ⟨st, ⟨finSt⟩, ⟨stZ⟩, banded, epochM⟩ :=
      epochStart_after genesis bands caps activation toFin fromFin later
    obtain ⟨events, replayed⟩ := stZ.balanceEvents_ok_any_fork (getCurrentEpoch st).toNat
    have due := dueAmount_eq_zero_of_open (y := ⟨.pq, z⟩) genesis caps withdrawDelay twoSlots
      toFin fromFin notDue outside found far
    have whole := (finSt.append stZ).pinPartialPaid_le_due_of_pq (Nat.le_refl _) _ short endpoint v
    rw [Run.pinPartialPaid_append, due] at whole
    have clean : (slashedFlagAt z v.toNat).getD false = false := by
      simp [slashedFlagAt, found, unslashed]
    have stepSucc := (Step.slot computed).chainStep.epoch_le_succ
    have crossNat := UInt64.lt_iff_toNat_lt.mp cross
    have next : (getCurrentEpoch u.state).toNat = (getCurrentEpoch z).toNat + 1 := by
      dsimp only at stepSucc crossNat; omega
    exact effectiveAt_le_at_crossing_of_idle_uncharged genesis (toFin.append finSt) stZ
      (Nat.le_refl _) caps banded epochM computed within next bands withdrawDelay delays lookahead
      found exits unslashed (capped_of_run genesis history caps found)
      (isActiveAt_previous_eq_false_of_not_upcoming z found exits notUp)
      (effectiveAt_le_capAt_of_run genesis (toFin.append finSt) caps _) replayed
      (stZ.charged_eq_zero_of_same_epoch (Nat.le_refl _) epochM _ replayed clean (by omega))

/-- **From PQ, the post-split bookings' open falls at each end fit its fall part.**

The keys are booked outside the cohort and not due; their exit is open at the end's input.

So they are unslashed after it.

After `fin`'s epoch, a key not upcoming keeps its effective balance (`kept_of_open`).

At the end of `fin`'s own epoch, such a key is idle at `fin`, and its fall fits
`pinFinIdleFalls` (`sum_gatedIdleFall_le_pinFinIdleFalls`). This is the premise `ends` of
`repricing_le_due_add_deepFallParts`, with `e0` the epoch of `fin`. -/
theorem repricing_ends {g : ForkedBeaconState preset}
    {fin split last pulled : BeaconState preset .pq} (genesis : Genesis config checks g)
    (bands : preset.IncrementWithinUpwardBand) (caps : CapOrder preset)
    (activation : ActivationWithinMaxEffective preset)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (window : RingWindow preset) (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (toFin : Run config checks g ⟨.pq, fin⟩) (fromFin : Run config checks ⟨.pq, fin⟩ ⟨.pq, split⟩)
    (run : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩)
    (short : (getCurrentEpoch pulled).toNat + 1 < (getCurrentEpoch fin).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (endpoint : (getCurrentEpoch last).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (within : ∀ (z : BeaconState preset .pq) (w : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch w.state →
        z.RegistryWithinLimit)
    (windowEnd : Epoch) (post : Finset ValidatorIndex)
    (outside : ∀ v ∈ post, pinCohortMember pulled fin v.toNat = false) :
    ∀ (z : BeaconState preset .pq) (u : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok u),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch u.state →
        ∑ v ∈ post with pinDueMember pulled fin v.toNat = false,
            (Step.slot computed).keyEndFallOpen v.toNat ≤
          deepFallPart config fin z (pinEndGainLoss config z fin windowEnd) +
            (if getCurrentEpoch z = getCurrentEpoch fin then pinFinIdleFalls pulled fin else 0) := by
  intro z u computed member cross
  obtain ⟨pre, rest, -⟩ := Run.contains_split run (Step.slot computed) member
  have fromFinZ := fromFin.append pre
  have history := toFin.append fromFinZ
  have inside := within z u computed member cross
  have stepSucc := (Step.slot computed).chainStep.epoch_le_succ
  have crossNat := UInt64.lt_iff_toNat_lt.mp cross
  have next : (getCurrentEpoch u.state).toNat = (getCurrentEpoch z).toNat + 1 := by
    dsimp only at stepSucc crossNat; omega
  have uLast := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
  have endpointZ : (getCurrentEpoch z).toNat ≤ (getCurrentEpoch pulled).toNat + 1 := by
    dsimp only at uLast; omega
  have finZ := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFinZ.chainSteps)
  -- A key whose exit is open at the end's input is unslashed after it.
  have clean : ∀ v : ValidatorIndex,
      (z.validators.data[v.toNat]?).all (·.exitEpoch == FAR_FUTURE_EPOCH) = true →
        ((u.state.validators.data[v.toNat]?).map (·.slashed)).getD false = false := by
    intro v open_
    have kept := slashedFlagAt_advanceSlotAcross computed v.toNat
    simp only [slashedFlagAt] at kept
    rw [kept]
    show ((z.validators.data[v.toNat]?).map (·.slashed)).getD false = false
    cases found : z.validators.data[v.toNat]? with
    | none => rfl
    | some old =>
      have far : old.exitEpoch = FAR_FUTURE_EPOCH := by simpa [found] using open_
      cases marked : old.slashed
      · simp [marked]
      · exact absurd far (run_slashed_exit_assigned history genesis caps (by omega) v.toNat old
          found marked)
  by_cases at0 : getCurrentEpoch z = getCurrentEpoch fin
  · simp only [at0, ↓reduceIte]
    refine (Step.sum_keyEndFallOpen_slot_le computed _).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not _
      (fun v => pinUpcomingAt z (activityFixedEpoch z) v.toNat = true)]
    refine Nat.add_le_add ?_ ?_
    · exact endFall_le_deepFallPart genesis history computed next inside bands withdrawDelay caps
        window delays _ _
        (fun v member => clean v (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).2)
        (fun v member notUp => absurd (Finset.mem_filter.mp member).2 (by simp [notUp]))
    · refine (Finset.sum_le_sum fun v member => ?_).trans
        (sum_gatedIdleFall_le_pinFinIdleFalls (state := pulled) (w := u) fromFinZ at0 _)
      obtain ⟨member', notUp⟩ := Finset.mem_filter.mp member
      have open_ := (Finset.mem_filter.mp member').2
      have notUp' : pinUpcomingAt z (activityFixedEpoch z) v.toNat = false := by simpa using notUp
      cases found : z.validators.data[v.toNat]? with
      | none => simp [effectiveAt, found]
      | some old =>
        have far : old.exitEpoch = FAR_FUTURE_EPOCH := by simpa [found] using open_
        have exits : getCurrentEpoch z < old.exitEpoch := far ▸ epoch_lt_far twoSlots z
        have unslashed : old.slashed = false := by
          cases marked : old.slashed
          · rfl
          · exact absurd far (run_slashed_exit_assigned history genesis caps (by omega) v.toNat
              old found marked)
        have missed : deepUp ⟨.pq, z⟩ v = false := by rw [deepUp_pq, notUp']; rfl
        unfold gatedIdleFall
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨missed, inside,
          isActiveAt_previous_eq_false_of_not_upcoming z found exits notUp', old, found, exits,
          unslashed⟩)]
  · have later : getCurrentEpoch fin < getCurrentEpoch z :=
      UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_ne finZ fun eq => at0 (UInt64.toNat_inj.mp eq).symm)
    simp only [at0, ↓reduceIte, Nat.add_zero]
    exact sum_keyEndFallOpen_le_deepFallPart genesis history computed next inside bands
      withdrawDelay caps window delays _ _ (fun v _ open_ => clean v open_)
      (fun v member open_ notUp => kept_of_open genesis bands caps activation withdrawDelay delays
        lookahead twoSlots toFin fromFinZ computed cross later inside short endpointZ
        (Finset.mem_filter.mp member).2 (outside v (Finset.mem_filter.mp member).1) open_ notUp)

end PinDeepProducer

/-- **The withdrawal delay outlasts the deepest pin that the deep charge covers.**

A partial withdrawal queued at or after `fin` is not paid by the call's next epoch.

On mainnet the delay is 256 epochs, above `pinDeepLimit` = 40 (`pinDeepDelay_mainnet`). -/
def PinDeepDelay (config : Config) (preset : Preset) : Prop :=
  pinDeepLimit preset < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat

/-- `PinDeepDelay` holds on mainnet. -/
theorem pinDeepDelay_mainnet : PinDeepDelay Config.mainnet Preset.mainnet := by
  unfold PinDeepDelay pinDeepLimit pinDeepGuard
  decide

section Execution

variable {fork : Fork} {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

open PinDeepJoint in
/-- **`PinDeepOutsideRiseWithin` for every call and every pair of branch runs.**

It takes the calls and branches of `PinDeepBalanceDriftWithinCharged`, up to their credits.

It holds for every start `b` of the split's epoch, with its run to the split.

The joint bound chooses the branch runs, so it holds for all of them.

It is open on this branch; pq-orbit-swarm task 350 proves it (C2). -/
def PinDeepOutsideRiseWithinAll (g : ForkedBeaconState preset) (last : ℕ) : Prop :=
  ∀ (pq : .pq ≤ fork), ∀ u ∈ J, ∀ n (node : ForkChoiceNode)
    (pulled anc fin : BeaconState preset fork)
    (target : Checkpoint),
    (e.world n).time ≤ last →
    ((e.world n).state u).getHead config = .ok node →
    ((e.world n).state u).getPulledUpHeadState config node.root = .ok pulled →
    ((e.world n).state u).getCurrentTarget config node.root = .ok target →
    ((e.world n).state u).blockStates[target.root]? = some anc →
    (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin) →
    (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
    ∀ w ∈ J, ∀ k (root : Root) (base counted split : BeaconState preset fork),
    (e.world k).time ≤ last →
    ((e.world k).state w).blockStates[root]? = some base →
    (counted = base ∨ ∃ slot, processSlots config checks base slot = .ok counted) →
    Nonempty (Run config checks g ⟨fork, fin⟩) →
    Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) →
    Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩) →
    Nonempty (Run config checks ⟨fork, split⟩ ⟨fork, counted⟩) →
    anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch split →
    getCurrentEpoch pulled ≤ getCurrentEpoch counted →
    (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
    4 < pinDepth pulled fin → pinDepth pulled fin ≤ pinDeepLimit preset →
    ∀ voters : Finset ValidatorIndex,
    (∀ v ∈ voters, v ∈ J ∧ v ∈ coreSetAt pulled pq (getCurrentEpoch pulled) ∧
      (slashedFlagAt counted v.toNat).getD false = false) →
    (∀ v, PinRunHeld config checks pq split pulled v →
      (slashedFlagAt pulled v.toNat).getD false = false) →
    (∀ v, PinRunHeld config checks pq split counted v →
      (slashedFlagAt counted v.toNat).getD false = false) →
    ∀ (updatesA updatesB : List (BeaconState preset fork))
      (departedA slashedA departedB slashedB : Finset ValidatorIndex),
    PinBranchUpdates config checks pq split pulled updatesA →
    PinBranchUpdates config checks pq split counted updatesB →
    PinRunCreditsClassified config checks pq split pulled updatesA departedA slashedA →
    PinRunCreditsClassified config checks pq split counted updatesB departedB slashedB →
    ∀ (b : BeaconState preset fork) (toSplit : Run config checks ⟨fork, b⟩ ⟨fork, split⟩),
    b.slot % preset.SLOTS_PER_EPOCH = 0 → getCurrentEpoch b = getCurrentEpoch split →
    ∀ (runA : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
      (runB : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩),
      PinDeepOutsideRiseWithin pq b split pulled counted fin voters updatesA updatesB toSplit runA
        runB

open PinDeepJoint PinDeepProducer in
/-- **Past depth 4, the deep transport and the outside-rise bound give the charged drift bound.**

The deep joint bound weighs each branch end at its own kept rise and falls
(`endsCovered_deep_gated`). `PinDeepEndsTransport` bounds those by the call's parts, so the ends fit
`pinDeepWeightedEnds` (`weights_le`).

The cohort's uplift fits `11 * pinCohort`. The gated dues fit the due and idle terms
(`gated_endAmount_le_due`).

The counted branch's repricing fits the due caps, its ends' falls and the idle falls at `fin`
(`repricing_ends`).

The outside rise is `PinDeepOutsideRiseWithinAll`, matched as one block to its terms in
`pinDeepAllowance`.

`PinDeepEndsTransport` is open and unowned; `PinDeepOutsideRiseWithinAll` is task 350's C2. -/
theorem pinDeepBalanceDriftWithinCharged_of_transport {anchor : Store preset fork}
    {g : ForkedBeaconState preset} {horizon : Epoch} {last : ℕ} (pq : .pq ≤ fork)
    (genesis : Genesis config checks g)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (initial : ∀ x ∈ J, e.start x = anchor)
    (upgraded : config.PQ_FORK_EPOCH < getCurrentEpoch anchorState)
    (room : AnchorRegistryRoom preset anchorState horizon)
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    (long : 1 < preset.SLOTS_PER_EPOCH) (bands : preset.IncrementWithinUpwardBand)
    (deep : PinDeepDelay config preset)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (ringWindow : RingWindow preset) (delays : config.UpgradeDelayFits)
    (transport : PinDeepEndsTransport (e := e) g last)
    (outside : PinDeepOutsideRiseWithinAll (e := e) g last) :
    PinDeepBalanceDriftWithinCharged (e := e) g last := by
  obtain rfl : fork = .pq := PinBranchDrift.eq_pq_of_le pq
  intro pq' u caller n node pulled anc fin target time headOk pulledOk targetOk ancOk finHeld
    finAnchor w receiver k root base counted split timeK held reach ⟨toFin⟩ ⟨fromFin⟩ ⟨toPulled⟩
    toCounted finalized laterE near shallow limit voters voting cleanA cleanB updatesA updatesB
    departedA slashedA departedB slashedB branchA branchB creditsA creditsB postB bookedB subB
    outsideB chargedB
  have twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat := by
    have := UInt64.lt_iff_toNat_lt.mp long
    simp only [UInt64.toNat_one] at this
    omega
  -- The caller's store reaches the anchor, and its epoch bounds the call's.
  have forward := e.forwardReachableWith (anchorState := anchorState) (anchorBlock := anchorBlock)
    (fun a member => (initial a member) ▸ Store.ForwardReachableWith.anchor anchored) n u caller
  have pulledInside : getCurrentEpoch pulled ≤ horizon := by
    have parsed := pulledOk
    simp only [Store.getPulledUpHeadState, bind_ok_iff] at parsed
    obtain ⟨_, _, storeEpoch, epochOk, _⟩ := parsed
    rw [forward.forwardReachable.pulledUpHeadState_epoch (by omega) epochOk pulledOk]
    exact bounded u caller n storeEpoch time epochOk
  -- The anchor runs to the finalized state, so to the split.
  have toFinA : Nonempty (Run config checks ⟨.pq, anchorState⟩ ⟨.pq, fin⟩) := by
    by_cases later : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch
    · exact forward.reachable.nonempty_run_of_blockState forward.blockStatesFromParents
        (fun next member => by simp [Config.nextFork] at member) (finHeld later)
    · rw [finAnchor (UInt64.not_lt.mp later)]
      exact ⟨.nil⟩
  obtain ⟨anchorToFin⟩ := toFinA
  have anchorSplit : getCurrentEpoch anchorState ≤ getCurrentEpoch split :=
    currentEpoch_le_of_chainSteps (anchorToFin.append fromFin).chainSteps
  -- The split's epoch starts at a boundary state, right after its transition.
  obtain ⟨b, slotB, epochB, banded, ⟨toB⟩, ⟨toSplit⟩⟩ :=
    PinBranchDrift.boundary_of_run genesis bands caps activation (toFin.append fromFin)
      (Nat.le_refl _) (UInt64.lt_of_lt_of_le upgraded anchorSplit)
  have startSlot : b.slot.toNat = (getCurrentEpoch b).toNat * preset.SLOTS_PER_EPOCH.toNat := by
    have zero : b.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
      rw [← UInt64.toNat_mod, slotB, UInt64.toNat_zero]
    rw [getCurrentEpoch_toNat, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero zero)]
  -- The epochs of the call, as numbers.
  have finSplit : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  have splitPulled : (getCurrentEpoch split).toNat ≤ (getCurrentEpoch pulled).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toPulled.chainSteps)
  have pulledCounted : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch counted).toNat :=
    UInt64.le_iff_toNat_le.mp laterE
  have depthNat : pinDepth pulled fin =
      (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat := rfl
  have limitNat : pinDepth pulled fin ≤ 40 := limit
  have delay : 40 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := deep
  have short : (getCurrentEpoch pulled).toNat + 1 < (getCurrentEpoch fin).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by omega
  have withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by omega
  have deep5 : 5 ≤ pinDepth pulled fin := shallow
  have toG := toFin.append fromFin
  -- The registry is within its limit at each end's input of a branch run.
  have withinRun : ∀ {y : BeaconState preset .pq} (run : Run config checks ⟨.pq, split⟩ ⟨.pq, y⟩),
      (getCurrentEpoch y).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
      ∀ (z : BeaconState preset .pq) (x : ForkedBeaconState preset)
        (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok x),
        run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch x.state →
          z.RegistryWithinLimit := by
    intro y run endpoint z x computed member cross
    obtain ⟨pre, rest, -⟩ := Run.contains_split run (Step.slot computed) member
    have xy := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
    have crossNat := UInt64.lt_iff_toNat_lt.mp cross
    have le : (getCurrentEpoch z).toNat ≤ (getCurrentEpoch pulled).toNat := by
      dsimp only at xy crossNat; omega
    exact Run.registryWithinLimit_of_room ((anchorToFin.append fromFin).append pre)
      (UInt64.le_trans (UInt64.le_iff_toNat_le.mpr le) pulledInside) fun _ => room
  have withinPulled : pulled.RegistryWithinLimit :=
    Run.registryWithinLimit_of_room ((anchorToFin.append fromFin).append toPulled) pulledInside
      fun _ => room
  -- Each branch run's ends are covered, with the gated due.
  have genesisBefore : g.fork < .pq := by rw [genesis.phase0]; decide
  have endsA := fun run : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩ =>
    endsCovered_deep_gated (fin := fin) (fixedEnd := activityFixedEpoch b) genesis bands withdrawDelay caps
      activation ringWindow delays toB toSplit banded startSlot epochB.symm (UInt64.le_refl _) run
      (withinRun run (by omega)) (getCurrentEpoch pulled + 1)
      (deepKeys config pq' pulled counted fin voters updatesA updatesB)
      (fun v E => decide (0 < fallWeightA config pq' pulled voters updatesA v E))
      (selFacts_of_fallWeightA (voters := voters) ringWindow twoSlots genesis toG branchA run
        (AttestingSetsWellFormed.of_run_of_lt ringWindow.seedRoom (toG.append run) genesisBefore)
        cleanA _)
  have endsB := fun run : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩ =>
    endsCovered_deep_gated (fin := fin) (fixedEnd := activityFixedEpoch b) genesis bands withdrawDelay caps
      activation ringWindow delays toB toSplit banded startSlot epochB.symm (UInt64.le_refl _) run
      (withinRun run near) (getCurrentEpoch pulled + 1)
      (deepKeys config pq' pulled counted fin voters updatesA updatesB)
      (fun v E => decide (0 < fallWeightB config pq' counted voters updatesB v E))
      (selFacts_of_fallWeightB (voters := voters) ringWindow twoSlots genesis toG branchB run
        (AttestingSetsWellFormed.of_run_of_lt ringWindow.seedRoom (toG.append run) genesisBefore)
        cleanB _)
  obtain ⟨runA, runB, joint⟩ := jointDrift_le_ends genesis ringWindow twoSlots toG finSplit near
    pq' voters (fun v member => (voting v member).2.1) cleanA cleanB branchA branchB creditsA
    creditsB (getCurrentEpoch pulled + 1) deepUp (deepRestPart config fin) (deepFallPart config fin)
    (fun _ _ _ => 0) gatedIdleFall endsA endsB
  -- The transport bounds each end of the runs by the call's parts.
  have heldA : ∀ v ∈ heldCoreSets split pq' ∪ heldCoreSets pulled pq',
      (slashedFlagAt pulled v.toNat).getD false = false := by
    intro v member
    rcases Finset.mem_union.mp member with atSplit | atPulled
    · exact cleanA v ⟨split, ⟨.nil⟩, ⟨runA⟩, atSplit⟩
    · exact cleanA v ⟨pulled, ⟨runA⟩, ⟨.nil⟩, atPulled⟩
  have heldB : ∀ v ∈ heldCoreSets split pq' ∪ heldCoreSets counted pq',
      (slashedFlagAt counted v.toNat).getD false = false := by
    intro v member
    rcases Finset.mem_union.mp member with atSplit | atCounted
    · exact cleanB v ⟨split, ⟨.nil⟩, ⟨runB⟩, atSplit⟩
    · exact cleanB v ⟨counted, ⟨runB⟩, ⟨.nil⟩, atCounted⟩
  have bound := fun (toB' : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩) =>
    transport pq' u caller n node pulled anc fin target time headOk pulledOk targetOk ancOk finHeld
      finAnchor w receiver k root base counted split timeK held reach ⟨toFin⟩ ⟨fromFin⟩ runA toB'
      finalized laterE near shallow limit heldA heldB
  set d := pinDepth pulled fin with hd
  set parts := pinCallParts config pulled fin with hparts
  have restA := runDeepEndParts_le_call fin (getCurrentEpoch pulled + 1) parts
    (fun e => 2 + PinDeepGeneric.riseExtraA d e) (fun e => 4 + PinDeepKeyPath.fallLastA d e) runA
    fun z y computed member crossing => bound runB z y computed (.inl member) crossing
  have restB := runDeepEndParts_le_call fin (getCurrentEpoch pulled + 1) parts
    (fun e => 3 + PinDeepGeneric.riseExtraB d e) (fun e => 2 + PinDeepKeyPath.fallLastB d e) runB
    fun z y computed member crossing => bound runB z y computed (.inr member) crossing
  have restC := runDeepEndParts_le_call fin (getCurrentEpoch pulled + 1) parts
    (fun _ => 0) (fun _ => 1) toCounted
    fun z y computed member crossing => bound toCounted z y computed (.inr member) crossing
  have callParts := PinBranchDrift.keptRise_le_gain config (atEpochEnd pulled) fin
    (getCurrentEpoch pulled + 1)
  have weights := weights_le parts deep5
    (nA := (getCurrentEpoch pulled).toNat - (getCurrentEpoch split).toNat)
    (nB := (getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat) (by omega) (by omega)
    callParts.1 callParts.2
  beta_reduce at restA restB restC
  dsimp only at restA restB restC
  have maxLe := Nat.le_max_right (quorumReserve config pulled anc) (pinDeepWeightedEnds parts d)
  -- The cohort's uplift.
  have uplift := pinUplift_le_pinCohort (split := split) (fin := fin) withinPulled.indexable
  -- The gated dues of both runs.
  have inside := (Run.invariant genesis.invariant toFin).partialWithdrawalsInside
  have grows : fin.validators.data.size ≤ pulled.validators.data.size :=
    registryGrows_of_chainSteps (fromFin.append runA).chainSteps
  have dueA := gated_endAmount_le_due (state := pulled) genesis toFin fromFin runA bands caps
    activation withdrawDelay delays ringWindow.seedRoom short (Nat.le_succ _) inside grows
    (deepKeys config pq' pulled counted fin voters updatesA updatesB)
  have dueB := gated_endAmount_le_due (state := pulled) genesis toFin fromFin runB bands caps
    activation withdrawDelay delays ringWindow.seedRoom short near inside grows
    (deepKeys config pq' pulled counted fin voters updatesA updatesB)
  -- The counted branch's repricing of its bookings after the split.
  have reprice := repricing_le_due_add_deepFallParts genesis caps toG runA toCounted
    (getCurrentEpoch pulled + 1) (getCurrentEpoch fin) (pinFinIdleFalls pulled fin) postB bookedB
    outsideB chargedB
    (repricing_ends genesis bands caps activation withdrawDelay ringWindow delays
      ringWindow.seedRoom twoSlots toFin fromFin toCounted short near (withinRun toCounted near)
      (getCurrentEpoch pulled + 1) postB outsideB)
  have countedEnds : ∑ _k ∈ Finset.range
      ((getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat), (1 : ℕ) ≤ d - 1 := by
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_one]
    omega
  have repriceFalls := Nat.mul_le_mul_right parts.falls countedEnds
  -- The outside rise, one block.
  have rise := outside pq' u caller n node pulled anc fin target time headOk pulledOk targetOk
    ancOk finHeld finAnchor w receiver k root base counted split timeK held reach ⟨toFin⟩
    ⟨fromFin⟩ ⟨toPulled⟩ ⟨toCounted⟩ finalized laterE near shallow limit voters voting cleanA
    cleanB updatesA updatesB departedA slashedA departedB slashedB branchA branchB creditsA
    creditsB b toSplit slotB epochB runA runB
  unfold PinDeepOutsideRiseWithin at rise
  simp only [Nat.zero_add] at joint
  refine ⟨b, toSplit, runA, runB, slotB, epochB, ?_⟩
  have allowance : PinBranchDrift.runEndPartWeightedAt config fin (getCurrentEpoch pulled + 1)
        (deepRestPart config fin) (fun e => 2 + PinDeepGeneric.riseExtraA d e) runA +
      PinBranchDrift.runEndPartWeightedAt config fin (getCurrentEpoch pulled + 1)
        (deepFallPart config fin) (fun e => 4 + PinDeepKeyPath.fallLastA d e) runA +
      PinBranchDrift.runEndPartWeightedAt config fin (getCurrentEpoch pulled + 1)
        (deepRestPart config fin) (fun e => 3 + PinDeepGeneric.riseExtraB d e) runB +
      PinBranchDrift.runEndPartWeightedAt config fin (getCurrentEpoch pulled + 1)
        (deepFallPart config fin) (fun e => 2 + PinDeepKeyPath.fallLastB d e) runB +
      11 * pinUplift split pulled fin +
      12 * (pinFinIdleFalls pulled fin + pinDueAmounts pulled fin +
        (d - 1) * (preset.downwardBand + preset.EFFECTIVE_BALANCE_INCREMENT.toNat) *
          pinDueCount pulled fin) +
      5 * (pinDueCaps pulled fin + (d - 1) * parts.falls + pinFinIdleFalls pulled fin) +
      (pinDepartedRise config preset d + (3 + 6) * pinDepositCarry fin +
        pinConsolidationInflow (3 + 6) pulled fin +
        (3 + 6) * preset.upwardBand * pinInflowEntryCount pulled fin) ≤
        pinDeepAllowance config pulled anc fin := by
    have ends : PinBranchDrift.runEndPartWeightedAt config fin (getCurrentEpoch pulled + 1)
          (deepRestPart config fin) (fun e => 2 + PinDeepGeneric.riseExtraA d e) runA +
        PinBranchDrift.runEndPartWeightedAt config fin (getCurrentEpoch pulled + 1)
          (deepFallPart config fin) (fun e => 4 + PinDeepKeyPath.fallLastA d e) runA +
        PinBranchDrift.runEndPartWeightedAt config fin (getCurrentEpoch pulled + 1)
          (deepRestPart config fin) (fun e => 3 + PinDeepGeneric.riseExtraB d e) runB +
        PinBranchDrift.runEndPartWeightedAt config fin (getCurrentEpoch pulled + 1)
          (deepFallPart config fin) (fun e => 2 + PinDeepKeyPath.fallLastB d e) runB ≤
          pinDeepWeightedEnds parts d := by
      have := restA.1
      have := restA.2
      have := restB.1
      have := restB.2
      omega
    unfold pinDeepAllowance
    rw [← hd, ← hparts]
    have := Nat.mul_le_mul_left 11 uplift
    have assoc : 5 * (d - 1) * parts.falls = 5 * ((d - 1) * parts.falls) := Nat.mul_assoc _ _ _
    omega
  have allowanceZ := Int.ofNat_le.mpr allowance
  have repriceZ := Int.ofNat_le.mpr reprice
  have repriceCZ := Int.ofNat_le.mpr restC.2
  have repriceFallsZ := Int.ofNat_le.mpr repriceFalls
  push_cast at joint allowanceZ rise dueA dueB repriceZ repriceCZ repriceFallsZ ⊢
  linarith

end Execution

end EthLib.Consensus.Models.Network
