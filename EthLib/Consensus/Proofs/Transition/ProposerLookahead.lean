module

public import EthLib.Consensus.Proofs.Proposers
public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.PayloadInputs
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance

/-!
# Proofs: from Fulu, a run keeps the proposer that the lookahead names for a slot

From Fulu the state names the proposers of this epoch and of the next epochs of the seed lookahead.

The epoch step moves each kept entry back by one epoch.

Blocks keep the lookahead, and so do the upgrades to Gloas and to Heze.

So along a run that does not cross into PQ, each slot keeps its proposer until the run reaches it.

At that slot, the state computes that proposer for its block.

The upgrade to PQ draws a new lookahead, so a run that crosses into PQ splits at that upgrade.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

section Moves

variable {fork : Fork} {state after : BeaconState preset fork}

/-- Two states with the same lookahead of proposers. -/
private def Kept (state after : BeaconState preset fork) : Prop :=
  after.proposerLookahead = state.proposerLookahead

/-- Every state keeps its own lookahead. -/
private theorem Kept.refl (state : BeaconState preset fork) : Kept state state :=
  rfl

/-- Two steps in a row that keep the lookahead keep it. -/
private theorem Kept.trans {first second third : BeaconState preset fork}
    (one : Kept first second) (two : Kept second third) : Kept first third :=
  Eq.trans two one

/-- A step that keeps the inputs of a payload keeps the lookahead. -/
private theorem Kept.of_payloadInputs (inputs : PayloadInputs state after) : Kept state after :=
  inputs.proposerLookahead

/-- From Fulu, the epoch transition moves each kept proposer of the lookahead back by one epoch. -/
theorem processEpoch_proposerLookahead (fulu : .fusaka ≤ fork)
    (computed : processEpoch config checks state = .ok after) {position : Nat}
    (inside : position + preset.SLOTS_PER_EPOCH.toNat <
      (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat) :
    (after.proposerLookahead fulu)[position]? =
      (state.proposerLookahead fulu)[position + preset.SLOTS_PER_EPOCH.toNat]? := by
  obtain ⟨synced, looked, head, lookedOk, tail⟩ := processEpoch_cut .proposerLookahead computed
  -- Each other stage keeps the lookahead.
  have keeps {stage : EpochStage} {a b : BeaconState preset fork}
      (other : stage ≠ .proposerLookahead)
      (ok : EpochStage.action config checks stage a = .ok b) : Kept a b := by
    have edge := EpochStage.action_cases.mp ok
    by_cases reset : stage = .randaoReset
    · subst reset
      obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
      rfl
    · exact Kept.of_payloadInputs (edge.payloadInputs ⟨reset, other⟩)
  have before : Kept state synced := head.transport Kept Kept.refl (fun one two => one.trans two)
    fun _ member _ _ ok => keeps (ne_of_mem_of_not_mem member (by decide)) ok
  have tailKept : Kept looked after := tail.transport Kept Kept.refl (fun one two => one.trans two)
    fun _ member _ _ ok => keeps (ne_of_mem_of_not_mem member (by decide)) ok
  have lookedOk := EpochStage.action_cases.mp lookedOk
  simp only [EpochStage.Edge, fulu, ↓reduceDIte] at lookedOk
  obtain ⟨_, _, _, _, shifted⟩ := processProposerLookahead_spec lookedOk
  rw [show after.proposerLookahead = looked.proposerLookahead from tailKept, ← before,
    Vector.getElem?_eq_getElem (by omega), Vector.getElem?_eq_getElem inside,
    shifted _ (by omega)]
  simp only [Vector.size, inside, ↓reduceDIte]

/-- Two states whose lookaheads name the same proposer for each slot that both cover, from Fulu.

The epoch of the second state starts no earlier than that of the first. -/
def ProposerLookaheadShifted (x y : ForkedBeaconState preset) : Prop :=
  currentEpochStart x.state ≤ currentEpochStart y.state ∧
    ∀ (early : .fusaka ≤ x.fork) (late : .fusaka ≤ y.fork) (slot : Nat),
      currentEpochStart y.state ≤ slot →
      slot < currentEpochStart x.state +
        (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat →
      (y.state.proposerLookahead late)[slot - currentEpochStart y.state]? =
        (x.state.proposerLookahead early)[slot - currentEpochStart x.state]?

/-- Every state agrees with itself. -/
theorem ProposerLookaheadShifted.refl (x : ForkedBeaconState preset) :
    ProposerLookaheadShifted x x :=
  ⟨Nat.le_refl _, fun _ _ _ _ _ => rfl⟩

/-- Two agreements in a row give one, when the fork does not move back between them. -/
theorem ProposerLookaheadShifted.trans {first second third : ForkedBeaconState preset}
    (one : ProposerLookaheadShifted first second)
    (two : ProposerLookaheadShifted second third) (forks : first.fork ≤ second.fork) :
    ProposerLookaheadShifted first third :=
  ⟨Nat.le_trans one.1 two.1, fun early late slot low high => by
    rw [two.2 (Nat.le_trans early forks) late slot low (by have := one.1; omega),
      one.2 early (Nat.le_trans early forks) slot (by have := two.1; omega) high]⟩

/-- One slot keeps the proposer of each slot that both lookaheads cover. -/
private theorem proposerLookaheadShifted_advanceSlot
    (computed : advanceSlot config checks state = .ok after) :
    ProposerLookaheadShifted ⟨fork, state⟩ ⟨fork, after⟩ := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [cachedEq] at epochedOk
  have startAfter : currentEpochStart run.result =
      (state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat := by
    rw [currentEpochStart, getCurrentEpoch_toNat, run.next_toNat]
  unfold ProposerLookaheadShifted
  dsimp only
  rw [startAfter, currentEpochStart, getCurrentEpoch_toNat]
  obtain ⟨boundary, epochedOk⟩ | ⟨inside, same⟩ := epochIfLast_cases epochedOk
  · have mod : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 := by
      have := congrArg UInt64.toNat boundary
      simpa [UInt64.toNat_mod, run.next_toNat] using this
    -- The slot ends the epoch, so the next epoch starts one epoch later.
    rw [Nat.succ_div_of_mod_eq_zero mod, Nat.add_mul, Nat.one_mul]
    refine ⟨by omega, fun fulu _ slot low high => ?_⟩
    have moved := processEpoch_proposerLookahead fulu epochedOk
      (position := slot - (state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat *
        preset.SLOTS_PER_EPOCH.toNat + preset.SLOTS_PER_EPOCH.toNat)) (by omega)
    rw [show slot - state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat =
      slot - (state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat +
        preset.SLOTS_PER_EPOCH.toNat) + preset.SLOTS_PER_EPOCH.toNat by omega]
    exact moved
  · have mod : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat ≠ 0 := fun zero =>
      inside (UInt64.toNat_inj.mp (by simpa [UInt64.toNat_mod, run.next_toNat] using zero))
    -- Inside the epoch, the epoch and the lookahead stay.
    rw [Nat.succ_div_of_mod_ne_zero mod]
    exact ⟨Nat.le_refl _, fun _ _ _ _ _ => by simp only [same]⟩

/-- Any count of slots keeps the proposer of each slot that both lookaheads cover. -/
theorem proposerLookaheadShifted_advanceSlots :
    ∀ (count : Nat) {state after : BeaconState preset fork},
      advanceSlots config checks count state = .ok after →
        ProposerLookaheadShifted ⟨fork, state⟩ ⟨fork, after⟩
  | 0, _, _, computed => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ProposerLookaheadShifted.refl _
  | count + 1, _, _, computed => by
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨_, first, rest⟩ := computed
    exact (proposerLookaheadShifted_advanceSlot first).trans
      (proposerLookaheadShifted_advanceSlots count rest) (Nat.le_refl _)

/-- From Fulu, the proposer of a state is the entry of its lookahead at its slot. -/
theorem getBeaconProposerIndex_of_proposerLookahead (fulu : .fusaka ≤ fork)
    (nonzero : preset.SLOTS_PER_EPOCH ≠ 0) {index : ValidatorIndex}
    (found : (state.proposerLookahead fulu)[state.slot.toNat - currentEpochStart state]? =
      some index) :
    getBeaconProposerIndex state = .ok index := by
  have position : (state.slot % preset.SLOTS_PER_EPOCH).toNat =
      state.slot.toNat - currentEpochStart state := by
    rw [UInt64.toNat_mod, currentEpochStart, getCurrentEpoch_toNat]
    have := Nat.mod_add_div' state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    omega
  unfold getBeaconProposerIndex
  simp only [fulu, nonzero, ↓reduceDIte, position]
  rw [Vector.getElem?_eq_some_iff] at found
  obtain ⟨_, found⟩ := found
  rw [found]
  rfl

end Moves

/-- From Fulu, an upgrade that does not reach Izar keeps the lookahead.

Those upgrades are the ones to Gloas and to Heze, which copy it.

The upgrade to Izar, which ends at `.pq`, draws a new lookahead instead.

See `upgradeNext_proposerLookahead_redraw`. -/
theorem upgradeNext_proposerLookahead {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (early : .fusaka ≤ pre.fork)
    (below : post.val.fork < .izar) :
    post.val.state.proposerLookahead (Nat.le_trans early (Nat.le_of_lt post.property)) =
      pre.state.proposerLookahead early := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    simp only [upgradeToGloas, bind_ok_iff] at upgraded
    obtain ⟨_, _, _, _, onboarded⟩ := upgraded
    obtain ⟨⟨_, _, rfl⟩, _⟩ := onboardBuildersFromPendingDeposits_spec onboarded
    rfl
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    rfl
  -- The upgrade from Heze ends at PQ.
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, -, rfl⟩ := computed
    exact absurd below (by dsimp only; decide)
  -- Every earlier fork is before Fulu, and Izar, PQ and the blob forks have no next fork.
  all_goals first
    | exact absurd early (by dsimp only; decide)
    | (simp only [upgradeNext] at computed; cases computed)

/-- The direct upgrade to Izar draws the lookahead of proposers on its result.

The window of payload committees comes after the draw, which does not read it. -/
private theorem upgradeToIzar1880_proposerLookahead {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) :
    initializeProposerLookahead post = .ok (post.proposerLookahead (by decide)) := by
  simp only [upgradeToIzar1880, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨_, -, _, -, ⟨_, _, _⟩, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, drawn, _, -,
    rfl⟩ := ok
  exact drawn

/-- An upgrade that reaches Izar or PQ draws the lookahead again, on the upgraded state.

It does not read the lookahead of the state before it.

The draw reads the upgraded registry, the mixes and the slot. -/
theorem upgradeNext_proposerLookahead_redraw {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (reached : .izar ≤ post.val.fork)
    (late : .fusaka ≤ post.val.fork) :
    initializeProposerLookahead post.val.state =
      .ok (post.val.state.proposerLookahead late) := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeToIzar1880_proposerLookahead upgraded
  -- Every other upgrade reaches a fork before Izar, and Izar and PQ have no next fork.
  all_goals
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw, throwThe,
      MonadExceptOf.throw, reduceCtorEq] at computed
  all_goals
    obtain ⟨_, -, rfl⟩ := computed
    exact absurd reached (by dsimp only; decide)

/-- An upgrade keeps the slot, and from Fulu the lookahead, when it does not reach Izar. -/
private theorem proposerLookaheadShifted_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (below : post.val.fork < .izar) :
    ProposerLookaheadShifted pre post.val := by
  have epoch : getCurrentEpoch post.val.state = getCurrentEpoch pre.state := by
    simp only [getCurrentEpoch, (upgradeFrame_upgradeNext computed).slot]
  unfold ProposerLookaheadShifted currentEpochStart
  refine ⟨Nat.le_of_eq (by rw [epoch]), fun early late _ _ _ => ?_⟩
  rw [epoch, upgradeNext_proposerLookahead computed early below]

/-- A chain step that crosses no redraw keeps the proposer of each slot both lookaheads cover.

The upgrade to Izar redraws the lookahead, and ends at PQ.

So the step either ends before Izar or keeps its fork. -/
private theorem ChainStep.proposerLookaheadShifted {x y : ForkedBeaconState preset}
    (step : ChainStep config checks x y) (stays : y.fork < .izar ∨ x.fork = y.fork) :
    ProposerLookaheadShifted x y := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    -- The slot, then each upgrade due at the slot it reaches.
    --
    -- The upgrade to Izar changes the fork, so it is excluded when the step crosses none.
    refine (processUpgrades_induction (forked := ⟨x.fork, advanced⟩)
      (property := fun u => x.fork ≤ u.fork ∧
        ((u.fork < .izar ∨ x.fork = u.fork) → ProposerLookaheadShifted x u))
      (fun {pre post} ⟨le, holds⟩ stepOk => ⟨Nat.le_trans le (Nat.le_of_lt post.property),
        fun stays => ?_⟩)
      ⟨Nat.le_refl _, fun _ => proposerLookaheadShifted_advanceSlot advancedOk⟩ upgraded).2 stays
    have crossed : x.fork < post.val.fork := Nat.lt_of_le_of_lt le post.property
    have below : post.val.fork < .izar := by
      rcases stays with early | same
      · exact early
      · exact absurd crossed (by rw [same]; exact Nat.lt_irrefl _)
    exact (holds (.inl (Nat.lt_trans post.property below))).trans
      (proposerLookaheadShifted_upgradeNext stepOk below) le
  | @block _ state after engine signed validated ok =>
    -- A block keeps the slot and the lookahead.
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have frame := frame_processBlock blockRun.processedOk
    have look := processBlock_proposerLookahead blockRun.processedOk
    have epoch : getCurrentEpoch blockRun.result = getCurrentEpoch state := by
      simp only [getCurrentEpoch, frame.slot]
    unfold ProposerLookaheadShifted currentEpochStart
    refine ⟨Nat.le_of_eq (by dsimp only; rw [epoch]), fun early _ _ _ _ => ?_⟩
    dsimp only
    rw [epoch, look]

/-- A run that crosses no redraw keeps the proposer of each slot both lookaheads cover.

It ends before Izar, or keeps its fork. -/
private theorem Run.proposerLookaheadShifted {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (stays : y.fork < .izar ∨ x.fork = y.fork) :
    ProposerLookaheadShifted x y := by
  induction run with
  | nil => exact .refl _
  | @snoc middle last pre step ih =>
    have early := fork_le_of_chainSteps pre.chainSteps
    have next := step.chainStep.fork_le
    -- Neither part of the run crosses a redraw.
    have first : middle.fork < .izar ∨ x.fork = middle.fork := by
      rcases stays with below | same
      · exact .inl (Nat.lt_of_le_of_lt next below)
      · exact .inr (Fork.ctorIdx_injective (Nat.le_antisymm early (same ▸ next)))
    have second : last.fork < .izar ∨ middle.fork = last.fork := by
      rcases stays with below | same
      · exact .inl below
      · exact .inr (Fork.ctorIdx_injective (Nat.le_antisymm next (same ▸ early)))
    exact (ih first).trans (step.chainStep.proposerLookaheadShifted second) early

/-- A run that crosses into Izar or PQ passes through the state that the last upgrade gives.

That state draws its lookahead on its own registry, and the run from it keeps its fork.

So the two results below apply to the rest of the run, with the lookahead of that state. -/
theorem Run.exists_redraw {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (before : x.fork ≠ y.fork) (reached : .izar ≤ y.fork) :
    ∃ z : ForkedBeaconState preset, Nonempty (Run config checks x z) ∧
      Nonempty (Run config checks z y) ∧ z.fork = y.fork ∧
      ∀ late : .fusaka ≤ z.fork,
        initializeProposerLookahead z.state = .ok (z.state.proposerLookahead late) := by
  induction run with
  | nil => exact absurd rfl before
  | @snoc middle last pre step ih =>
    by_cases crossed : middle.fork = last.fork
    · -- The run reached the fork of its end before this step.
      obtain ⟨z, head, ⟨tail⟩, same, drawn⟩ := ih (crossed ▸ before) (crossed ▸ reached)
      exact ⟨z, head, ⟨tail.snoc step⟩, same.trans crossed, drawn⟩
    · -- This step changes the fork, so it is a slot whose last upgrade redraws.
      refine ⟨last, ⟨pre.snoc step⟩, ⟨.nil⟩, rfl, ?_⟩
      cases step with
      | block _ _ _ _ => exact absurd rfl crossed
      | slot ok =>
        obtain ⟨advanced, -, upgraded⟩ := bind_ok_iff.mp ok
        exact processUpgrades_induction (forked := ⟨middle.fork, advanced⟩)
          (property := fun u => u.fork = last.fork → ∀ late : .fusaka ≤ u.fork,
            initializeProposerLookahead u.state = .ok (u.state.proposerLookahead late))
          (fun _ stepOk same late =>
            upgradeNext_proposerLookahead_redraw stepOk (same ▸ reached) late)
          (fun same => absurd same crossed) upgraded rfl

/-- From Fulu, a run that crosses no redraw keeps the proposer named for a slot at its start.

The slot is in the epochs that the lookahead covers, and the run ends at or before it.

The last state then names the same proposer at the position of that slot.

A run that crosses into Izar or PQ splits at the redraw, by `Run.exists_redraw`. -/
theorem Run.proposerLookahead_getElem? {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (fulu : .fusaka ≤ x.fork)
    (stays : y.fork < .izar ∨ x.fork = y.fork) {slot : Nat}
    (started : currentEpochStart x.state ≤ slot)
    {proposer : ValidatorIndex}
    (found : (x.state.proposerLookahead fulu)[slot - currentEpochStart x.state]? = some proposer)
    (early : y.state.slot.toNat ≤ slot) :
    (y.state.proposerLookahead (Nat.le_trans fulu (fork_le_of_chainSteps run.chainSteps)))[slot -
        currentEpochStart y.state]? = some proposer := by
  -- The found entry lies inside the lookahead of the first state.
  have inside := (Vector.getElem?_eq_some_iff.mp found).1
  -- The last epoch starts at or before the slot of the last state.
  have reached : currentEpochStart y.state ≤ y.state.slot.toNat := by
    rw [currentEpochStart, getCurrentEpoch_toNat]
    exact Nat.div_mul_le_self _ _
  rw [(run.proposerLookaheadShifted stays).2 fulu _ slot (by omega) (by omega)]
  exact found

/-- From Fulu, the state that a run reaches at a slot computes the proposer named for it earlier.

The run crosses no redraw: it ends before Izar, or keeps its fork.

The name is the entry of that slot in the lookahead of the first state of the run.

A run that crosses into Izar or PQ splits at the redraw, by `Run.exists_redraw`. -/
theorem Run.getBeaconProposerIndex_of_proposerLookahead {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (fulu : .fusaka ≤ x.fork)
    (stays : y.fork < .izar ∨ x.fork = y.fork) {slot : Nat}
    (started : currentEpochStart x.state ≤ slot)
    {proposer : ValidatorIndex}
    (found : (x.state.proposerLookahead fulu)[slot - currentEpochStart x.state]? = some proposer)
    (reached : y.state.slot.toNat = slot) :
    getBeaconProposerIndex y.state = .ok proposer := by
  -- With no slot in an epoch, the lookahead is empty and holds no entry.
  have nonzero : preset.SLOTS_PER_EPOCH ≠ 0 := fun zero => by
    have inside := (Vector.getElem?_eq_some_iff.mp found).1
    simp only [zero, UInt64.toNat_zero, Nat.mul_zero] at inside
    omega
  apply Consensus.getBeaconProposerIndex_of_proposerLookahead
    (Nat.le_trans fulu (fork_le_of_chainSteps run.chainSteps)) nonzero
  rw [reached]
  exact run.proposerLookahead_getElem? fulu stays started found (Nat.le_of_eq reached)

end EthLib.Consensus
