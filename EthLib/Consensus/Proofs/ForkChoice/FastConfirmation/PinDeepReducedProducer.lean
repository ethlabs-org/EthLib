module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDeepProducer
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinGatedIdleZero
import EthLib.Consensus.Proofs.Transition.SlashedFlags

/-!
# The deep producer without the idle and due charges

Leaf 4 of pq-orbit-swarm task 496: the charged drift bound at `pinDeepAllowanceReduced`.

It drops the idle and due charges, given leaf 3's `unpaid`; the old producer and headlines stay.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The reduced allowance -/

section Allowance

variable {fork : Fork}

-- It omits `12 * (pinDueAmounts + (d - 1) * (band + increment) * pinDueCount)`.
--
-- It also omits `5 * pinDueCaps` and `(12 + 5) * pinFinIdleFalls`.
--
-- Every other term is the same, in the same order.
/-- **From PQ past depth 4, the deep allowance without the idle and due charges.** -/
def pinDeepAllowanceReduced (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) : ℕ :=
  max (quorumReserve config state ancestor)
      (pinDeepWeightedEnds (pinCallParts config state finalizedState)
        (pinDepth state finalizedState)) +
    pinDeepBridgeBound state finalizedState + 11 * pinCohort state finalizedState +
    pinSeparatorTerm state finalizedState +
    pinDepartedRise config preset (pinDepth state finalizedState) +
    5 * (pinDepth state finalizedState - 1) * (pinCallParts config state finalizedState).falls +
    (3 + 6) * pinDepositCarry finalizedState +
    3 * (pinConsolidationInflow 1 state finalizedState +
      preset.upwardBand * pinInflowEntryCount state finalizedState) +
    6 * (pinConsolidationInflowAt (getCurrentEpoch state + 1) 1 finalizedState +
      preset.upwardBand * pinInflowEntryCountAt (getCurrentEpoch state + 1) finalizedState)

/-- **The reduced allowance is at most the deep allowance.** -/
theorem pinDeepAllowanceReduced_le (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) :
    pinDeepAllowanceReduced config state ancestor finalizedState ≤
      pinDeepAllowance config state ancestor finalizedState := by
  unfold pinDeepAllowanceReduced pinDeepAllowance
  omega

end Allowance

/-! ## A run's gated end sums are `0` -/

/-- A crossing sum of an amount that is `0` at every crossing is `0`. -/
private theorem crossSum_eq_zero_of_crossings {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (F : ForkedBeaconState preset → ForkedBeaconState preset → ℕ)
    (zero : ∀ {m l : ForkedBeaconState preset}, Run config checks x m → Step config checks m l →
      getCurrentEpoch m.state < getCurrentEpoch l.state → F m l = 0) :
    run.crossSum F = 0 := by
  have bounded := run.crossSum_le_extra F (fun _ _ => 0) 0 0 fun pre step cross => by
    rw [zero pre step cross]
    exact Nat.zero_le _
  have none : run.crossSum (fun _ _ => 0) = 0 := by
    clear bounded zero
    induction run with
    | nil => rfl
    | snoc pre _ ih => simp only [Run.crossSum, ih]; split <;> rfl
  simp only [none, Nat.zero_add] at bounded
  split at bounded <;> omega

/-- **From PQ, a run from `fin` past the fork pays its gated idle keys' falls nothing.**

Each crossing's gated idle fall is `0` (`gatedIdleFall_eq_zero_of_fin`). -/
theorem gated_endAmount_eq_zero {g : ForkedBeaconState preset}
    {fin split last : BeaconState preset .pq}
    (genesis : Genesis config checks g) (bands : preset.IncrementWithinUpwardBand)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (toFin : Run config checks g ⟨.pq, fin⟩) (postFork : config.PQ_FORK_EPOCH < getCurrentEpoch fin)
    (fromFin : Run config checks ⟨.pq, fin⟩ ⟨.pq, split⟩)
    (run : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩) (keys : Finset ValidatorIndex)
    (unpaid : ∀ (z : BeaconState preset .pq) (v : ValidatorIndex) (old : Validator),
      z.validators.data[v.toNat]? = some old →
      getCurrentEpoch z < old.exitEpoch → isActiveAt z (getPreviousEpoch z) v.toNat = false →
      ∀ b : BeaconState preset .pq, Nonempty (Run config checks g ⟨.pq, b⟩) →
        b.slot % preset.SLOTS_PER_EPOCH = 0 → getCurrentEpoch b = getCurrentEpoch z →
        ∀ r : Run config checks ⟨.pq, b⟩ ⟨.pq, z⟩, r.pinPartialPaid v = 0) :
    run.endAmount (fun z w => ∑ v ∈ keys, ((gatedIdleFall v z w : ℕ) : ℤ)) = 0 := by
  have cast :
      (fun (z w : ForkedBeaconState preset) => ∑ v ∈ keys, ((gatedIdleFall v z w : ℕ) : ℤ)) =
      fun z w => ((∑ v ∈ keys, gatedIdleFall v z w : ℕ) : ℤ) := by
    funext z w
    push_cast
    rfl
  rw [cast, Run.endAmount_eq_crossSum]
  have zero := crossSum_eq_zero_of_crossings run (fun z w => ∑ v ∈ keys, gatedIdleFall v z w)
    fun {m l} pre step cross => by
      -- The crossing is a slot step from a PQ state reached from `fin`.
      have mPq : m.fork = .pq :=
        PinBranchDrift.eq_pq_of_le (fork_le_of_chainSteps pre.chainSteps)
      obtain ⟨mf, z⟩ := m
      dsimp only at mPq
      subst mPq
      obtain ⟨computed, rfl⟩ := step.eq_slot_of_crossing cross
      exact Finset.sum_eq_zero fun v _ =>
        gatedIdleFall_eq_zero_of_fin genesis bands caps activation withdrawDelay delays lookahead
          toFin postFork (fromFin.append pre) computed cross (unpaid z v)
  rw [zero]
  rfl

/-! ## The repricing without the due term -/

/-- **From PQ, the post-split bookings reprice by at most the deep fall parts of a run's ends.**

It is `repricing_le_due_add_deepFallParts` with no due keys split off and no extra.

A key not upcoming at an end is a gated idle key, whose fall there is `0`. -/
theorem repricing_le_deepFallParts_of_unpaid {g : ForkedBeaconState preset}
    {fin split last pulled : BeaconState preset .pq}
    (genesis : Genesis config checks g) (bands : preset.IncrementWithinUpwardBand)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (window : RingWindow preset) (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (toFin : Run config checks g ⟨.pq, fin⟩) (postFork : config.PQ_FORK_EPOCH < getCurrentEpoch fin)
    (fromFin : Run config checks ⟨.pq, fin⟩ ⟨.pq, split⟩)
    (run : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩)
    (within : ∀ (z : BeaconState preset .pq) (w : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch w.state →
        z.RegistryWithinLimit)
    (windowEnd : Epoch) (post : Finset ValidatorIndex) (booked : ValidatorIndex → ℕ)
    (outside : ∀ v ∈ post, pinCohortMember pulled fin v.toNat = false)
    (charged : PinPostBooked config checks run post booked)
    (unpaid : ∀ (z : BeaconState preset .pq) (v : ValidatorIndex) (old : Validator),
      z.validators.data[v.toNat]? = some old →
      getCurrentEpoch z < old.exitEpoch → isActiveAt z (getPreviousEpoch z) v.toNat = false →
      ∀ b : BeaconState preset .pq, Nonempty (Run config checks g ⟨.pq, b⟩) →
        b.slot % preset.SLOTS_PER_EPOCH = 0 → getCurrentEpoch b = getCurrentEpoch z →
        ∀ r : Run config checks ⟨.pq, b⟩ ⟨.pq, z⟩, r.pinPartialPaid v = 0) :
    stake (pinPrice split pulled fin) post - stake booked post ≤
      PinBranchDrift.runEndPartWeightedAt config fin windowEnd (deepFallPart config fin)
        (fun _ => 1) run := by
  -- Each key reprices by at most its open falls.
  have each : ∀ v ∈ post,
      pinPrice split pulled fin v - booked v ≤ run.keyEndFallOpen v.toNat := by
    intro v member
    obtain ⟨c, inRun, index, amount⟩ := charged v member
    have ge := run.departureCharge_amount_ge_open (Nat.le_refl _) inRun
    rw [index, amount] at ge
    have price : pinPrice split pulled fin v = effectiveAt ⟨.pq, split⟩ v.toNat := by
      simp [pinPrice, outside v member, balanceAt, effectiveAt]
    omega
  have total : stake (pinPrice split pulled fin) post - stake booked post ≤
      ∑ v ∈ post, (pinPrice split pulled fin v - booked v) := by
    unfold stake
    have := Finset.sum_le_sum (s := post) fun v (_ : v ∈ post) =>
      show pinPrice split pulled fin v ≤ (pinPrice split pulled fin v - booked v) + booked v by
        omega
    rw [Finset.sum_add_distrib] at this
    omega
  -- Each end's open falls fit its deep fall part: a key not upcoming keeps its balance.
  have ends : ∀ (z : BeaconState preset .pq) (u : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok u),
      run.Contains (Step.slot computed) → getCurrentEpoch z < getCurrentEpoch u.state →
        ∑ v ∈ post, (Step.slot computed).keyEndFallOpen v.toNat ≤
          deepFallPart config fin z (pinEndGainLoss config z fin windowEnd) +
            (if getCurrentEpoch z = getCurrentEpoch fin then 0 else 0) := by
    intro z u computed member cross
    obtain ⟨pre, -, -⟩ := Run.contains_split run (Step.slot computed) member
    have fromFinZ := fromFin.append pre
    have history := toFin.append fromFinZ
    have inside := within z u computed member cross
    have stepSucc := (Step.slot computed).chainStep.epoch_le_succ
    have crossNat := UInt64.lt_iff_toNat_lt.mp cross
    have next : (getCurrentEpoch u.state).toNat = (getCurrentEpoch z).toNat + 1 := by
      dsimp only at stepSucc crossNat; omega
    have unslashedOf : ∀ (v : ValidatorIndex) (old : Validator),
        z.validators.data[v.toNat]? = some old → old.exitEpoch = FAR_FUTURE_EPOCH →
          old.slashed = false := by
      intro v old found far
      cases marked : old.slashed
      · rfl
      · exact absurd far (run_slashed_exit_assigned history genesis caps (by omega) v.toNat old
          found marked)
    -- A key whose exit is open at the end's input is unslashed after it.
    have clean : ∀ v ∈ post,
        (z.validators.data[v.toNat]?).all (·.exitEpoch == FAR_FUTURE_EPOCH) = true →
          ((u.state.validators.data[v.toNat]?).map (·.slashed)).getD false = false := by
      intro v _ open_
      have kept := slashedFlagAt_advanceSlotAcross computed v.toNat
      simp only [slashedFlagAt] at kept
      rw [kept]
      show ((z.validators.data[v.toNat]?).map (·.slashed)).getD false = false
      cases found : z.validators.data[v.toNat]? with
      | none => rfl
      | some old =>
        have far : old.exitEpoch = FAR_FUTURE_EPOCH := by simpa [found] using open_
        simp [unslashedOf v old found far]
    -- A key not upcoming is gated idle there, and its gated fall is `0`.
    have kept : ∀ v ∈ post,
        (z.validators.data[v.toNat]?).all (·.exitEpoch == FAR_FUTURE_EPOCH) = true →
          pinUpcomingAt z (activityFixedEpoch z) v.toNat = false →
            effectiveAt ⟨.pq, z⟩ v.toNat ≤ effectiveAt u v.toNat := by
      intro v _ open_ notUp
      cases found : z.validators.data[v.toNat]? with
      | none => simp [effectiveAt, found]
      | some old =>
        have far : old.exitEpoch = FAR_FUTURE_EPOCH := by simpa [found] using open_
        have exits : getCurrentEpoch z < old.exitEpoch :=
          far ▸ PinDeepProducer.epoch_lt_far twoSlots z
        have unslashed := unslashedOf v old found far
        have missed : deepUp ⟨.pq, z⟩ v = false := by rw [deepUp_pq, notUp]; rfl
        have gated : gatedIdleFall v ⟨.pq, z⟩ u =
            effectiveAt ⟨.pq, z⟩ v.toNat - effectiveAt u v.toNat := by
          unfold gatedIdleFall
          exact ite_eq_left_of_eq_true _ _ (eq_true ⟨missed, inside,
            isActiveAt_previous_eq_false_of_not_upcoming z found exits notUp, old, found, exits,
            unslashed⟩)
        have zero := gatedIdleFall_eq_zero_of_fin genesis bands caps activation withdrawDelay
          delays lookahead toFin postFork fromFinZ computed cross (unpaid z v)
        omega
    have bound := sum_keyEndFallOpen_le_deepFallPart (fin := fin) genesis history computed next
      inside bands withdrawDelay caps window delays post (pinEndGainLoss config z fin windowEnd)
      clean kept
    split <;> omega
  have lifted := run.sum_keyEndFallOpen_le_extra (Nat.le_refl _) fin windowEnd
    (deepFallPart config fin) post (getCurrentEpoch fin) 0 ends
  have sumEach := Finset.sum_le_sum each
  split at lifted <;> omega

/-! ## The reduced producer -/

section Execution

variable {fork : Fork} {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

-- Only the allowance changes; the calls, branches, witnesses and slashed-proposer charge stay.
--
-- It is stronger, since the reduced allowance is at most the deep one.
/-- **`PinDeepBalanceDriftWithinCharged` at `pinDeepAllowanceReduced`.** No headline reads it. -/
def PinDeepBalanceDriftWithinChargedReduced (g : ForkedBeaconState preset) (last : ℕ) : Prop :=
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
    ∀ (toCounted : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩),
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
    -- The counted branch's bookings after the split, outside the cohort, at their booked prices.
    ∀ (postB : Finset ValidatorIndex) (bookedB : ValidatorIndex → ℕ), postB ⊆ departedB →
    (∀ v ∈ postB, pinCohortMember pulled fin v.toNat = false) →
    PinPostBooked config checks toCounted postB bookedB →
    -- The branch runs whose ends the slashed-proposer charge reads, from `b`, the epoch's start.
    ∃ (b : BeaconState preset fork) (toSplit : Run config checks ⟨fork, b⟩ ⟨fork, split⟩)
      (runA : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
      (runB : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩),
      PinEpochStart (config := config) (checks := checks) g b ∧
        getCurrentEpoch b = getCurrentEpoch split ∧
      ((3 * stake (fun v => balanceAt counted v.toNat) (quorumVoters counted \ voters) +
          3 * stake (fun v => balanceAt pulled v.toNat) voters +
          2 * stake (pinPrice split pulled fin) (coreSetAt counted pq (getCurrentEpoch counted)) +
          stake (pinPrice split pulled fin) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
          coreTurnoverAt (pinPrice split pulled fin) pulled pq +
          -- Repricing those bookings to the split's prices, at the counted branch's weight `5`.
          5 * (stake (pinPrice split pulled fin) postB - stake bookedB postB) : ℕ) : ℤ) +
        pinDeepLedgerBridge config pq (pinPrice split pulled fin) updatesA updatesB
          (departedA ∪ slashedA) (departedB ∪ slashedB) ≤
      ((2 * stake (fun v => balanceAt counted v.toNat)
            (coreSetAt counted pq (getCurrentEpoch counted)) +
          stake (fun v => balanceAt pulled v.toNat) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
          3 * stake (pinPrice split pulled fin) (quorumVoters counted \ voters) +
          3 * stake (pinPrice split pulled fin) voters +
          pinTurnover pulled pq + pinDeepAllowanceReduced config pulled anc fin : ℕ) : ℤ) +
        (3 + 6) * (((toSplit.append runA).slashedProposerCharge +
          (toSplit.append runB).slashedProposerCharge : ℕ) : ℤ)

open PinDeepJoint PinDeepProducer in
-- The inputs are those of `pinDeepBalanceDriftWithinCharged_of_transport`, and `unpaid`.
--
-- `fin` is after the fork, so both branch runs' gated end sums are `0`.
--
-- The counted branch's repricing then needs no due term.
/-- **Past depth 4, the transport, the outside rise and `unpaid` give the reduced drift bound.**

`unpaid` is leaf 3's premise for every idle key and in-epoch run of `g`; leaf 2 proves it. -/
theorem pinDeepBalanceDriftWithinChargedReduced_of_transport {anchor : Store preset fork}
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
    (outside : PinDeepOutsideRiseWithinAll (e := e) g last)
    -- The queue pays an idle key nothing within an epoch: leaf 3's premise, proved by leaf 2.
    (unpaid : ∀ (z : BeaconState preset .pq) (v : ValidatorIndex) (old : Validator),
      z.validators.data[v.toNat]? = some old →
      getCurrentEpoch z < old.exitEpoch → isActiveAt z (getPreviousEpoch z) v.toNat = false →
      ∀ b : BeaconState preset .pq, Nonempty (Run config checks g ⟨.pq, b⟩) →
        b.slot % preset.SLOTS_PER_EPOCH = 0 → getCurrentEpoch b = getCurrentEpoch z →
        ∀ r : Run config checks ⟨.pq, b⟩ ⟨.pq, z⟩, r.pinPartialPaid v = 0) :
    PinDeepBalanceDriftWithinChargedReduced (e := e) g last := by
  -- Each joint term fits its allowance term, with the outside rise matched as one block.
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
  -- `fin` is after the fork: the anchor is, and it runs to `fin`.
  have postFork : config.PQ_FORK_EPOCH < getCurrentEpoch fin :=
    UInt64.lt_of_lt_of_le upgraded (currentEpoch_le_of_chainSteps anchorToFin.chainSteps)
  have anchorSplit : getCurrentEpoch anchorState ≤ getCurrentEpoch split :=
    currentEpoch_le_of_chainSteps (anchorToFin.append fromFin).chainSteps
  -- The split's epoch starts at a boundary state, right after its transition.
  obtain ⟨b, slotB, epochB, banded, crossing, ⟨toB⟩, ⟨toSplit⟩⟩ :=
    boundary_crossing_of_run genesis bands caps activation (toFin.append fromFin)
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
    endsCovered_deep_gated (fin := fin) (fixedEnd := activityFixedEpoch b) genesis bands
      withdrawDelay caps
      activation ringWindow delays toB toSplit banded startSlot epochB.symm (UInt64.le_refl _) run
      (withinRun run (by omega)) (getCurrentEpoch pulled + 1)
      (deepKeys config pq' pulled counted fin voters updatesA updatesB)
      (fun v E => decide (0 < fallWeightA config pq' pulled voters updatesA v E))
      (selFacts_of_fallWeightA (voters := voters) ringWindow twoSlots genesis toG branchA run
        (AttestingSetsWellFormed.of_run_of_lt ringWindow.seedRoom (toG.append run) genesisBefore)
        cleanA _)
  have endsB := fun run : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩ =>
    endsCovered_deep_gated (fin := fin) (fixedEnd := activityFixedEpoch b) genesis bands
      withdrawDelay caps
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
  -- The gated end sums of both runs are `0`.
  have zeroA := gated_endAmount_eq_zero genesis bands caps activation withdrawDelay delays
    ringWindow.seedRoom toFin postFork fromFin runA
    (deepKeys config pq' pulled counted fin voters updatesA updatesB) unpaid
  have zeroB := gated_endAmount_eq_zero genesis bands caps activation withdrawDelay delays
    ringWindow.seedRoom toFin postFork fromFin runB
    (deepKeys config pq' pulled counted fin voters updatesA updatesB) unpaid
  -- The counted branch's repricing of its bookings after the split, with no due term.
  have reprice := repricing_le_deepFallParts_of_unpaid genesis bands caps activation
    withdrawDelay ringWindow delays ringWindow.seedRoom twoSlots toFin postFork fromFin toCounted
    (withinRun toCounted near) (getCurrentEpoch pulled + 1) postB bookedB outsideB chargedB unpaid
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
    creditsB b toSplit runA runB ⟨slotB, banded, crossing, ⟨toB⟩⟩ epochB
  simp only [Nat.zero_add] at joint
  refine ⟨b, toSplit, runA, runB, ⟨slotB, banded, crossing, ⟨toB⟩⟩, epochB, ?_⟩
  have allowance : PinBranchDrift.runEndPartWeightedAt config fin (getCurrentEpoch pulled + 1)
        (deepRestPart config fin) (fun e => 2 + PinDeepGeneric.riseExtraA d e) runA +
      PinBranchDrift.runEndPartWeightedAt config fin (getCurrentEpoch pulled + 1)
        (deepFallPart config fin) (fun e => 4 + PinDeepKeyPath.fallLastA d e) runA +
      PinBranchDrift.runEndPartWeightedAt config fin (getCurrentEpoch pulled + 1)
        (deepRestPart config fin) (fun e => 3 + PinDeepGeneric.riseExtraB d e) runB +
      PinBranchDrift.runEndPartWeightedAt config fin (getCurrentEpoch pulled + 1)
        (deepFallPart config fin) (fun e => 2 + PinDeepKeyPath.fallLastB d e) runB +
      11 * pinUplift split pulled fin + 5 * ((d - 1) * parts.falls) +
      (pinDepartedRise config preset d + (3 + 6) * pinDepositCarry fin +
        3 * (pinConsolidationInflow 1 pulled fin +
          preset.upwardBand * pinInflowEntryCount pulled fin) +
        6 * (pinConsolidationInflowAt (getCurrentEpoch counted) 1 fin +
          preset.upwardBand * pinInflowEntryCountAt (getCurrentEpoch counted) fin)) ≤
        pinDeepAllowanceReduced config pulled anc fin := by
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
    -- B's share reads `counted`'s epoch, at most the call's next one, which the allowance reads.
    have nextEpoch : getCurrentEpoch counted ≤ getCurrentEpoch pulled + 1 := by
      have room := getCurrentEpoch_succ_lt_farFuture
        (Nat.succ_le_of_lt (UInt64.lt_iff_toNat_lt.mp long)) pulled
      change _ < 2 ^ 64 - 1 at room
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_one]
      rw [Nat.mod_eq_of_lt (by omega)]
      exact near
    have massB := pinConsolidationInflowAt_mono nextEpoch 1 fin
    have countB := Nat.mul_le_mul_left preset.upwardBand (pinInflowEntryCountAt_mono nextEpoch fin)
    unfold pinDeepAllowanceReduced
    rw [← hd, ← hparts]
    have := Nat.mul_le_mul_left 11 uplift
    have assoc : 5 * (d - 1) * parts.falls = 5 * ((d - 1) * parts.falls) := Nat.mul_assoc _ _ _
    omega
  have allowanceZ := Int.ofNat_le.mpr allowance
  have repriceZ := Int.ofNat_le.mpr reprice
  have repriceCZ := Int.ofNat_le.mpr restC.2
  have repriceFallsZ := Int.ofNat_le.mpr repriceFalls
  push_cast at joint allowanceZ rise zeroA zeroB repriceZ repriceCZ repriceFallsZ ⊢
  linarith
end Execution

end EthLib.Consensus.Models.Network
