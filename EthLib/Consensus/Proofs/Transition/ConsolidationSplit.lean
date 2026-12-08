module

public import EthLib.Consensus.Proofs.Transition.ConsolidationMono
public import EthLib.Consensus.Proofs.Transition.EligibilityPrePq
-- The split reads the private step bounds of the PQ run.
import all EthLib.Consensus.Proofs.Transition.ConsolidationMono
import EthLib.Consensus.Proofs.Transition.Upgrade
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import Batteries.Data.UInt
import Mathlib.Tactic.Ring

/-!
# Proofs: a run from genesis, split where it crosses into PQ

Before PQ, Q holds with no premise (`Run.activatedEligible_firstPq`).

The slot that crosses into PQ starts the bound on the end of the consolidation queue.

From the last state before PQ, the run then charges at most `blockCharge` per block and the epoch
charge per elapsed epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## Upgrades carry the end of the consolidation queue -/

/-- Queueing a validator that is not yet active keeps the end of the queue. -/
private theorem cursorKept_queuePreActivation {fork : Base.Fork} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {index : ValidatorIndex}
    (ok : queuePreActivation s electra index = .ok t) : CursorKept electra s t := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨_, _, _, _, _, _, _, setBalance, _, setValidator, rfl⟩ := ok
  obtain ⟨_, rfl⟩ := setValidator_ok setValidator
  obtain ⟨_, rfl⟩ := setBalance_ok setBalance
  rfl

/-- Queueing the excess of a compounding validator keeps the end of the queue. -/
private theorem cursorKept_queueCompoundingExcess {fork : Base.Fork} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {index : Nat}
    (ok : queueCompoundingExcess s electra index = .ok t) : CursorKept electra s t := by
  unfold queueCompoundingExcess at ok
  split at ok
  · split at ok
    · obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes (liftAccessor_ok.mp ok)
      rfl
    · cases ok; rfl
  · cases ok; rfl

/-- The upgrade to Electra opens the consolidation queue at the first epoch of its state. -/
private theorem upgradeToElectra_earliestConsolidationEpoch {pre : BeaconState preset .dencun}
    {post : BeaconState preset .pectra} (ok : upgradeToElectra config pre = .ok post) :
    (post.earliestConsolidationEpoch (by decide)).toNat =
      (getCurrentEpoch pre).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat := by
  simp only [upgradeToElectra, bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at ok
  obtain ⟨first, firstOk, _, _, _, _, _, _, middle, queued, compounded⟩ := ok
  have one := foldlM_ok_rel (CursorKept (by decide)) (fun _ => rfl) CursorKept.trans
    (fun _ _ _ step => cursorKept_queuePreActivation step) queued
  have two := foldlM_ok_rel (CursorKept (by decide)) (fun _ => rfl) CursorKept.trans
    (fun _ _ _ step => cursorKept_queueCompoundingExcess step) compounded
  have kept : CursorKept (preset := preset) (by decide) _ post := one.trans two
  unfold CursorKept at kept
  rw [kept]
  exact (computeActivationExitEpoch_ok_iff.mp firstOk).2

/-- An upgrade keeps the end of the queue, or opens it at the first epoch, at Electra.

Before Electra there is no queue, and its end reads as zero. -/
private theorem upgradeNext_queueEnd {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) :
    queueEnd pre ≤ queueEnd post.val ∧
      queueEnd post.val ≤
        max (queueEnd pre) (epochOf pre + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) := by
  obtain ⟨fork, state⟩ := pre
  -- The forks from Electra carry the queue end, so its value after is its value before.
  have carried {post' : ForkedBeaconState preset} (electra : .pectra ≤ fork)
      (electra' : .pectra ≤ post'.fork)
      (same : (post'.state.earliestConsolidationEpoch electra').toNat =
        (state.earliestConsolidationEpoch electra).toNat) :
      queueEnd ⟨fork, state⟩ ≤ queueEnd post' ∧
        queueEnd post' ≤ max (queueEnd ⟨fork, state⟩)
          (epochOf ⟨fork, state⟩ + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) := by
    have before : queueEnd ⟨fork, state⟩ = (state.earliestConsolidationEpoch electra).toNat := by
      unfold queueEnd; dsimp only; rw [dite_eq_left electra]
    have after : queueEnd post' = (post'.state.earliestConsolidationEpoch electra').toNat := by
      unfold queueEnd; rw [dite_eq_left electra']
    rw [before, after, same]
    exact ⟨Nat.le_refl _, Nat.le_max_left _ _⟩
  cases fork
  case dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨post, upgraded, rfl⟩ := computed
    have opened := upgradeToElectra_earliestConsolidationEpoch upgraded
    have before : queueEnd ⟨.dencun, state⟩ = 0 := rfl
    have after : queueEnd (preset := preset) ⟨.pectra, post⟩ =
        (post.earliestConsolidationEpoch (by decide)).toNat := rfl
    show queueEnd ⟨.dencun, state⟩ ≤ queueEnd ⟨.pectra, post⟩ ∧
      queueEnd ⟨.pectra, post⟩ ≤ max (queueEnd ⟨.dencun, state⟩)
        ((getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
    rw [before, after, opened]
    exact ⟨Nat.zero_le _, by omega⟩
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    refine carried (by decide) (show Fork.pectra ≤ Fork.fusaka by decide) ?_
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, _, rfl⟩ := upgraded
    rfl
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    refine carried (by decide) (show Fork.pectra ≤ Fork.glamsterdam by decide) ?_
    unfold upgradeToGloas at upgraded
    obtain ⟨_, -, rest⟩ := bind_ok_iff.mp upgraded
    obtain ⟨_, -, onboarded⟩ := bind_ok_iff.mp rest
    obtain ⟨⟨_, _, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
    rfl
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    refine carried (by decide) (show Fork.pectra ≤ Fork.hegota by decide) ?_
    rw [upgradeToHeze_ok_iff.mp upgraded]
    rfl
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    refine carried (by decide) (show Fork.pectra ≤ Fork.pq by decide) ?_
    rw [(upgradeToPq_earliestConsolidationEpoch upgraded).1]
  case phase0 | altair | bellatrix | shapella =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  all_goals
    simp only [upgradeNext] at computed
    cases computed


/-- The upgrades of a slot keep the epoch, keep the queue end or move it on, and move it at most
to the later of its value and the first epoch. -/
private theorem processUpgrades_queueEnd {a z : ForkedBeaconState preset}
    (computed : processUpgrades config checks a = .ok z) :
    epochOf z = epochOf a ∧ queueEnd a ≤ queueEnd z ∧
      queueEnd z ≤ max (queueEnd a) (epochOf a + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) := by
  refine processUpgrades_induction (forked := a)
    (property := fun z => epochOf z = epochOf a ∧ queueEnd a ≤ queueEnd z ∧
      queueEnd z ≤ max (queueEnd a) (epochOf a + 1 + preset.MAX_SEED_LOOKAHEAD.toNat))
    (fun {pre post} held upgraded => ?_) ⟨rfl, Nat.le_refl _, Nat.le_max_left _ _⟩ computed
  obtain ⟨epoch, low, high⟩ := held
  obtain ⟨low', high'⟩ := upgradeNext_queueEnd upgraded
  have same : epochOf post.val = epochOf pre := by
    unfold epochOf getCurrentEpoch
    rw [(upgradeFrame_upgradeNext upgraded).slot]
  rw [epoch] at high'
  exact ⟨same.trans epoch, Nat.le_trans low low', by omega⟩

/-- A slot never moves the epoch back. -/
private theorem advanceSlot_epoch_le {fork : Base.Fork} {s a : BeaconState preset fork}
    (ok : advanceSlot config checks s = .ok a) :
    (getCurrentEpoch s).toNat ≤ (getCurrentEpoch a).toNat := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  exact (epoch_next (per := preset.SLOTS_PER_EPOCH) run.nextOk).1

/-- The slot that crosses into PQ, from any fork: the run bound starts at its first PQ state.

Its queue end is at most the later of the queue end before and the first epoch, plus the charge
of the epoch that the slot may run. Upgrades that share a slot are all covered. -/
theorem runCharged_advanceSlotAcross_intoAt {budget epochCharge : Nat}
    (law : EpochChargedAt preset config checks budget epochCharge)
    {x y : ForkedBeaconState preset} (budgeted : effectiveBalanceSum x.state ≤ budget)
    (ok : advanceSlotAcross config checks x = .ok y) (pq : .pq ≤ y.fork) :
    RunCharged epochCharge 0 x y := by
  obtain ⟨fork, s⟩ := x
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  dsimp only at advanced advancedOk upgraded budgeted
  obtain ⟨epochUp, lowUp, highUp⟩ := processUpgrades_queueEnd upgraded
  have epochSlot := advanceSlot_epoch_le advancedOk
  -- The slot itself: no queue before Electra, the epoch charge from Electra.
  have slot : queueEnd ⟨fork, s⟩ ≤ queueEnd ⟨fork, advanced⟩ ∧
      queueEnd ⟨fork, advanced⟩ ≤
        max (queueEnd ⟨fork, s⟩)
          ((getCurrentEpoch advanced).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) +
        epochCharge * ((getCurrentEpoch advanced).toNat - (getCurrentEpoch s).toNat) := by
    by_cases electra : .pectra ≤ fork
    · obtain ⟨_, low, high⟩ := advanceSlot_charged law electra budgeted advancedOk
      have before : queueEnd ⟨fork, s⟩ = (s.earliestConsolidationEpoch electra).toNat := by
        unfold queueEnd; rw [dite_eq_left electra]
      have after :
          queueEnd ⟨fork, advanced⟩ = (advanced.earliestConsolidationEpoch electra).toNat := by
        unfold queueEnd; rw [dite_eq_left electra]
      rw [before, after]
      exact ⟨low, high⟩
    · have zero {t : BeaconState preset fork} : queueEnd ⟨fork, t⟩ = 0 := by
        unfold queueEnd; rw [dite_eq_right electra]
      rw [zero, zero]
      exact ⟨Nat.le_refl _, Nat.zero_le _⟩
  have epochA : epochOf ⟨fork, advanced⟩ = (getCurrentEpoch advanced).toNat := rfl
  have epochX : epochOf ⟨fork, s⟩ = (getCurrentEpoch s).toNat := rfl
  rw [epochA] at epochUp highUp
  refine ⟨pq, ?_, Nat.le_trans slot.1 lowUp, ?_⟩
  · rw [epochUp, epochX]; exact epochSlot
  · rw [epochUp, epochX, Nat.zero_mul, Nat.add_zero]
    have := slot.2
    omega

/-- The slot that crosses into PQ, with the budget-free charge. -/
theorem runCharged_advanceSlotAcross_into {epochCharge : Nat}
    (law : EpochCharged preset config checks epochCharge) {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y) (pq : .pq ≤ y.fork) :
    RunCharged epochCharge 0 x y :=
  runCharged_advanceSlotAcross_intoAt (law.at _) (Nat.le_refl _) ok pq

/-! ## A run from genesis, split at the first PQ state -/

/-- A run from genesis to its last state before PQ, the step into PQ, then a PQ run.

The first PQ state has Q with no premise. From the last state before PQ, the run charges the end
of the queue at most `blockCharge` per PQ block and the epoch charge per elapsed epoch. -/
theorem Run.split_firstPq {epochCharge : Nat}
    (law : EpochCharged preset config checks epochCharge) {g x p y : ForkedBeaconState preset}
    (pre : Run config checks g x) (genesis : Genesis config checks g) (before : x.fork < .pq)
    (step : Step config checks x p) (pqp : .pq ≤ p.fork) (suffix : Run config checks p y) :
    ActivatedEligible p.state ∧ RunCharged epochCharge suffix.blocks x y := by
  refine ⟨pre.activatedEligible_firstPq genesis before step, ?_⟩
  -- A block keeps the fork, so the step into PQ is a slot.
  have crossing : RunCharged epochCharge 0 x p := by
    cases step with
    | slot ok => exact runCharged_advanceSlotAcross_into law ok pqp
    | block _ _ _ _ => exact absurd pqp (Nat.not_le_of_lt before)
  simpa using crossing.trans (Run.runCharged law pqp suffix)

/-- With a ceiling strictly below FAR, read from the last state before PQ, the last state of the
PQ run has a queue end below FAR, and the first PQ state has Q. -/
theorem Run.split_ne_far {epochCharge : Nat}
    (law : EpochCharged preset config checks epochCharge) {g x p : ForkedBeaconState preset}
    {fork : Base.Fork} {b : BeaconState preset fork}
    (pre : Run config checks g x) (genesis : Genesis config checks g) (before : x.fork < .pq)
    (step : Step config checks x p) (pqp : .pq ≤ p.fork) (pq : .pq ≤ fork)
    (suffix : Run config checks p ⟨fork, b⟩)
    (below : runCeiling epochCharge suffix.blocks x ⟨fork, b⟩ < FAR_FUTURE_EPOCH.toNat) :
    ActivatedEligible p.state ∧
      (b.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat ≤
        runCeiling epochCharge suffix.blocks x ⟨fork, b⟩ ∧
      b.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH := by
  obtain ⟨eligible, charged⟩ := Run.split_firstPq law pre genesis before step pqp suffix
  have upper := charged.upper
  rw [queueEnd_of_pq pq] at upper
  refine ⟨eligible, upper, fun far => ?_⟩
  rw [far] at upper
  unfold runCeiling at below
  omega

/-- The budget-indexed form of `Run.split_firstPq`.

The last state before PQ and every slot input of the PQ run are within the budget. -/
theorem Run.split_firstPqAt {budget epochCharge : Nat}
    (law : EpochChargedAt preset config checks budget epochCharge)
    {g x p y : ForkedBeaconState preset}
    (pre : Run config checks g x) (genesis : Genesis config checks g) (before : x.fork < .pq)
    (step : Step config checks x p) (pqp : .pq ≤ p.fork) (suffix : Run config checks p y)
    (crossing : effectiveBalanceSum x.state ≤ budget) (inputs : suffix.budgeted budget) :
    ActivatedEligible p.state ∧ RunCharged epochCharge suffix.blocks x y := by
  refine ⟨pre.activatedEligible_firstPq genesis before step, ?_⟩
  have first : RunCharged epochCharge 0 x p := by
    cases step with
    | slot ok => exact runCharged_advanceSlotAcross_intoAt law crossing ok pqp
    | block _ _ _ _ => exact absurd pqp (Nat.not_le_of_lt before)
  simpa using first.trans (Run.runChargedAt law pqp suffix inputs)

/-- The budget-indexed form of `Run.split_ne_far`. -/
theorem Run.split_ne_farAt {budget epochCharge : Nat}
    (law : EpochChargedAt preset config checks budget epochCharge)
    {g x p : ForkedBeaconState preset} {fork : Base.Fork} {b : BeaconState preset fork}
    (pre : Run config checks g x) (genesis : Genesis config checks g) (before : x.fork < .pq)
    (step : Step config checks x p) (pqp : .pq ≤ p.fork) (pq : .pq ≤ fork)
    (suffix : Run config checks p ⟨fork, b⟩)
    (crossing : effectiveBalanceSum x.state ≤ budget) (inputs : suffix.budgeted budget)
    (below : runCeiling epochCharge suffix.blocks x ⟨fork, b⟩ < FAR_FUTURE_EPOCH.toNat) :
    ActivatedEligible p.state ∧
      (b.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat ≤
        runCeiling epochCharge suffix.blocks x ⟨fork, b⟩ ∧
      b.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH := by
  obtain ⟨eligible, charged⟩ :=
    Run.split_firstPqAt law pre genesis before step pqp suffix crossing inputs
  have upper := charged.upper
  rw [queueEnd_of_pq pq] at upper
  refine ⟨eligible, upper, fun far => ?_⟩
  rw [far] at upper
  unfold runCeiling at below
  omega

/-! ## One block per slot along a run

`Trace` proves it for `Run.blockCount`, which counts the same block steps as `Run.blocks`. -/

/-- The run bound's block count is the trace's block count. -/
theorem Run.blocks_eq_blockCount {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → (run : Run config checks x y) → run.blocks = run.blockCount
  | _, .nil => rfl
  | _, .snoc pre (.slot _) => Run.blocks_eq_blockCount pre
  | _, .snoc pre (.block ..) => congrArg (· + 1) (Run.blocks_eq_blockCount pre)

/-- A run holds at most `SLOTS_PER_EPOCH` blocks for each epoch it touches. -/
theorem Run.blocks_le_epochs {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) :
    run.blocks ≤ (epochOf y + 1 - epochOf x) * preset.SLOTS_PER_EPOCH.toNat := by
  rw [Run.blocks_eq_blockCount]
  exact run.blockCount_le_epochs positive

/-! ## Room for the next epoch under an exit ceiling that rises by a fixed step

`RunBounded` asks, from PQ, that the consolidation cursor plus one epoch's charge fit the next exit
ceiling. A run charge gives it when one epoch's charges, plus one for the first epoch, fit the
step. -/

/-- From a run charge with block charge `B`, the cursor plus one epoch's charge fits the ceiling one
epoch later, when `c + SLOTS_PER_EPOCH · B + 1 ≤ step`.

The anchor's queue end and first epoch fit its ceiling. The ceiling rises by `step` per epoch. -/
theorem room_of_charged {c B blocks ceiling step e₀ : Nat} {a y : ForkedBeaconState preset}
    (epochs : epochOf a ≤ epochOf y)
    (upper : queueEnd y ≤ max (queueEnd a) (epochOf y + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) +
      blocks * B + c * (epochOf y - epochOf a))
    (slots : blocks ≤ (epochOf y + 1 - epochOf a) * preset.SLOTS_PER_EPOCH.toNat)
    (anchorEnd : queueEnd a ≤ ceiling + e₀ * step)
    (anchorFirst : epochOf a + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling + e₀ * step)
    (dominated : c + preset.SLOTS_PER_EPOCH.toNat * B + 1 ≤ step) :
    max (queueEnd y) (epochOf y + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) + c ≤
      ceiling + (e₀ + (epochOf y - epochOf a) + 1) * step := by
  generalize hΔ : epochOf y - epochOf a = Δ at upper ⊢
  have span : epochOf y + 1 - epochOf a = Δ + 1 := by omega
  rw [span] at slots
  have blocked : blocks * B ≤ (Δ + 1) * (preset.SLOTS_PER_EPOCH.toNat * B) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ slots
  have scaled := Nat.mul_le_mul_left (Δ + 1) dominated
  have expand : (Δ + 1) * (c + preset.SLOTS_PER_EPOCH.toNat * B + 1) =
      c * Δ + c + (Δ + 1) * (preset.SLOTS_PER_EPOCH.toNat * B) + Δ + 1 := by ring
  have split : (e₀ + Δ + 1) * step = e₀ * step + (Δ + 1) * step := by ring
  rw [split]
  omega

/-- The same, read from `RunCharged` and the run's block count. -/
theorem RunCharged.room {c ceiling step e₀ : Nat} {a y : ForkedBeaconState preset}
    (run : Run config checks a y) (charged : RunCharged c run.blocks a y)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (anchorEnd : queueEnd a ≤ ceiling + e₀ * step)
    (anchorFirst : epochOf a + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling + e₀ * step)
    (dominated : c + preset.SLOTS_PER_EPOCH.toNat * blockCharge preset + 1 ≤ step) :
    max (queueEnd y) (epochOf y + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) + c ≤
      ceiling + (e₀ + (epochOf y - epochOf a) + 1) * step :=
  room_of_charged charged.epochs charged.upper (run.blocks_le_epochs positive) anchorEnd
    anchorFirst dominated

/-- Control: the premises of `room_of_charged` with `c + SLOTS_PER_EPOCH · B ≤ step` in place of
`… + 1 ≤ step` do not give the room.

With no charge and no step, the anchor at its ceiling and the queue end at the first epoch, the
first epoch rises by one in one epoch and leaves the ceiling. -/
theorem room_needs_one :
    ¬ ∀ (msl ceiling step c B S blocks e₀ fa fy qa qy : Nat), fa ≤ fy →
      qy ≤ max qa (fy + 1 + msl) + blocks * B + c * (fy - fa) →
      blocks ≤ (fy + 1 - fa) * S → qa ≤ ceiling + e₀ * step →
      fa + 1 + msl ≤ ceiling + e₀ * step → c + S * B ≤ step →
      max qy (fy + 1 + msl) + c ≤ ceiling + (e₀ + (fy - fa) + 1) * step := by
  intro all
  have := all 0 1 0 0 0 0 0 0 0 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  omega

end EthLib.Consensus
