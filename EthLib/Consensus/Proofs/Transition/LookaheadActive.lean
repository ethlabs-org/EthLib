module

public import EthLib.Consensus.Proofs.Proposers
public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.ConsolidationMono
public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.PqDeposits
public import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Time
import EthLib.Consensus.Proofs.Transition.EligibilityPrePq
import EthLib.Consensus.Proofs.Transition.NearExitHandover
import EthLib.Consensus.Proofs.Transition.NearExitRun
import EthLib.Consensus.Proofs.Transition.ProposerLookahead
import Batteries.Data.UInt

/-!
# Proofs: each proposer of the lookahead is active in its epoch along a run

From Fulu the state keeps the proposers of the current epoch and of the epochs after it.

Along a run from genesis, each of them is active in its epoch.

Under this invariant, a successful proposer read is active in the current epoch at every fork.

Before Fulu that holds because the proposer is sampled from the active indices.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- From Fulu, each entry of the proposer lookahead is active in the epoch of its position.

Position `k` is `k / SLOTS_PER_EPOCH` epochs after the current epoch. -/
def LookaheadActive (state : BeaconState preset fork) : Prop :=
  ∀ fulu : .fusaka ≤ fork,
    ∀ (k : Nat) (inside : k < (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat),
      ∀ epoch : Epoch,
        epoch.toNat = (getCurrentEpoch state).toNat + k / preset.SLOTS_PER_EPOCH.toNat →
        isActiveAt state epoch ((state.proposerLookahead fulu)[k]'inside).toNat = true

/-- An epoch in the lookahead is no later than the fixed epoch, one epoch on. -/
private theorem lookahead_le_fixed (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤
      preset.MAX_SEED_LOOKAHEAD.toNat)
    {state : BeaconState preset fork} {k : Nat}
    (inside : k < (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)
    {epoch : Epoch} (shift : Nat)
    (he : epoch.toNat = (getCurrentEpoch state).toNat + shift + k / preset.SLOTS_PER_EPOCH.toNat)
    (small : shift ≤ 1) : epoch ≤ activityFixedEpoch state := by
  -- The steps keep activity up to the current epoch plus `MAX_SEED_LOOKAHEAD`.
  --
  -- That bound covers the whole lookahead.
  rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
  have div : k / preset.SLOTS_PER_EPOCH.toNat < preset.MIN_SEED_LOOKAHEAD.toNat + 1 :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact inside)
  have := epoch.toNat_lt
  generalize k / preset.SLOTS_PER_EPOCH.toNat = q at he div
  omega

/-- A state of the same epoch and lookahead, with the activity of the first, keeps the invariant. -/
private theorem LookaheadActive.keep {s t : BeaconState preset fork}
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (h : LookaheadActive s) (epoch : getCurrentEpoch t = getCurrentEpoch s)
    (look : t.proposerLookahead = s.proposerLookahead)
    (kept : ActiveKept (activityFixedEpoch s) s t) : LookaheadActive t := by
  intro fulu k inside e he
  rw [epoch] at he
  rw [look, kept e (lookahead_le_fixed covers inside 0 (by simpa using he) (Nat.zero_le _))]
  exact h fulu k inside e he

/-- A block keeps the invariant. -/
private theorem LookaheadActive.processBlock
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {block : BeaconBlock preset fork} (h : LookaheadActive state)
    (ok : Consensus.processBlock config checks engine state block = .ok after) :
    LookaheadActive after :=
  -- Every step other than the upgrade to Fulu and the epoch step keeps the lookahead.
  h.keep covers (by simp only [getCurrentEpoch, (frame_processBlock ok).slot])
    (processBlock_proposerLookahead ok) (activeKept_processBlock ok)

/-- The upgrade to Fulu draws the lookahead from its own registry, so it starts the invariant. -/
private theorem LookaheadActive.upgradeToFulu {pre : BeaconState preset .pectra}
    {post : BeaconState preset .fusaka} (ok : Consensus.upgradeToFulu config pre = .ok post) :
    LookaheadActive post := by
  simp only [Consensus.upgradeToFulu, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨lookahead, drawn, rfl⟩ := ok
  intro _ k inside e he
  obtain ⟨epoch, proposers, epochNat, computed, member⟩ :=
    initializeProposerLookahead_drawn drawn k inside
  obtain rfl : e = epoch := UInt64.toNat_inj.mp (by rw [he, epochNat]; rfl)
  obtain ⟨validator, found, active⟩ := getBeaconProposerIndices_active computed _ member
  exact isActiveAt_eq_true_iff.mpr ⟨validator, found, active⟩

/-- A slot keeps the invariant. -/
private theorem LookaheadActive.advanceSlot
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (beforePq : fork < .pq) {state after : BeaconState preset fork} (h : LookaheadActive state)
    (ok : Consensus.advanceSlot config checks state = .ok after) : LookaheadActive after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [cachedEq] at epochedOk
  obtain ⟨end_, epochedOk⟩ | ⟨inner, same⟩ := epochIfLast_cases epochedOk
  · intro fulu k inside e he
    obtain ⟨m, looked, mSlot, mLook, draw, validators, lookEq, -⟩ :=
      processEpoch_lookahead_cut fulu epochedOk
    -- The epoch step shifts the lookahead by one epoch.
    --
    -- It draws the new last epoch from the registry.
    obtain ⟨ahead, last, aheadEq, drawn, spec⟩ := processProposerLookahead_spec draw
    have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
      Nat.pos_of_ne_zero fun zero => by simp [zero] at inside
    have epochNext :
        (getCurrentEpoch run.result).toNat =
        (getCurrentEpoch state).toNat + 1 := by
      simp only [getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_boundary run.next_toNat end_
    -- Before PQ the epoch step keeps the activity of each epoch up to the fixed epoch.
    have kept : ActiveKept (activityFixedEpoch state) state run.result :=
      (ActiveKept.of_validators rfl _).trans
        ((activeKept_processEpoch_of_beforePq beforePq epochedOk).trans
          (ActiveKept.of_validators rfl _))
    rw [show run.result.proposerLookahead fulu =
      looked.proposerLookahead fulu from congrFun lookEq fulu, spec k inside]
    split
    · rename_i shifted
      rw [show m.proposerLookahead fulu = state.proposerLookahead fulu from congrFun mLook fulu,
        kept e (lookahead_le_fixed covers inside 1 (by rw [he, epochNext]) (Nat.le_refl _))]
      exact h fulu (k + preset.SLOTS_PER_EPOCH.toNat) shifted e (by
        rw [Nat.add_div_right _ positive, he, epochNext]; omega)
    · rename_i unshifted
      have curM : (getCurrentEpoch m).toNat = (getCurrentEpoch state).toNat := by
        simp only [getCurrentEpoch_toNat, mSlot]
      have top : k / preset.SLOTS_PER_EPOCH.toNat = preset.MIN_SEED_LOOKAHEAD.toNat :=
        Nat.div_eq_of_lt_le (by
          have := unshifted
          simp only [Nat.not_lt, Nat.add_mul, Nat.one_mul] at this
          omega) inside
      obtain rfl : e = ahead := UInt64.toNat_inj.mp (by
        rw [he, epochNext, top, aheadEq, curM]
        omega)
      rw [isActiveAt_eq_true_iff,
        show run.result.validators.data =
          m.validators.data from validators]
      exact getBeaconProposerIndices_active drawn _ (by simp)
  · rw [AdvanceSlotRun.result, same]
    refine h.keep covers (UInt64.toNat_inj.mp ?_) rfl (ActiveKept.of_validators rfl _)
    simp only [getCurrentEpoch_toNat]
    exact nextSlot_epoch_of_inside run.next_toNat inner

/-- The upgrades keep the invariant, and Fulu starts it.

From Fulu, an upgrade copies the registry, the slot and the lookahead. -/
private theorem LookaheadActive.upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (h : LookaheadActive pre.state) (ok : upgradeNext config checks pre = .ok post) :
    LookaheadActive post.val.state := by
  by_cases early : .fusaka ≤ pre.fork
  · by_cases reached : post.val.fork = .pq
    · -- The upgrade to PQ draws the lookahead from its own registry, which starts the invariant.
      intro late k inside e he
      obtain ⟨epoch, proposers, epochNat, computed, member⟩ :=
        initializeProposerLookahead_drawn (upgradeNext_proposerLookahead_redraw ok reached late)
          k inside
      obtain rfl : e = epoch := UInt64.toNat_inj.mp (by rw [he, epochNat])
      obtain ⟨validator, found, active⟩ := getBeaconProposerIndices_active computed _ member
      exact isActiveAt_eq_true_iff.mpr ⟨validator, found, active⟩
    -- From Fulu, each entry and the validator it names are those of the state before.
    intro late k inside e he
    have held := h early k inside e (by
      rw [he]
      simp only [getCurrentEpoch, (upgradeFrame_upgradeNext ok).slot])
    rw [upgradeNext_proposerLookahead ok early reached]
    unfold isActiveAt at held ⊢
    have below : post.val.fork < .pq := by
      generalize post.val.fork = fork at reached
      revert reached
      cases fork <;> decide
    rw [upgradeNext_validators_of_electra (Nat.le_trans (by decide) early) ok below]
    exact held
  · -- Before Fulu, only the upgrade to Fulu reaches a fork with a lookahead.
    obtain ⟨fork, state⟩ := pre
    change ¬ .fusaka ≤ fork at early
    cases fork <;>
      simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
        throwThe, MonadExceptOf.throw, reduceCtorEq] at ok <;>
      first
        | (obtain ⟨_, upgraded, rfl⟩ := ok
           first
             | exact LookaheadActive.upgradeToFulu upgraded
             | exact fun fulu => absurd fulu (by dsimp only; decide)
             | exact absurd (by decide) early)

/-- A step of a chain from a state before PQ keeps the invariant. -/
private theorem LookaheadActive.chainStep
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {x y : ForkedBeaconState preset} (step : ChainStep config checks x y)
    (beforePq : x.fork < .pq) (h : LookaheadActive x.state) : LookaheadActive y.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    exact processUpgrades_induction (config := config) (checks := checks)
      (forked := ⟨x.fork, advanced⟩) (property := fun u => LookaheadActive u.state)
      (fun held stepOk => held.upgradeNext stepOk) (h.advanceSlot covers beforePq advancedOk)
      upgraded
  | block engine signed validated ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact h.processBlock covers blockRun.processedOk

/-! ## From PQ: the active-index test of the fork

From PQ the proposers are drawn with the active-index test of the fork.

That test drops a replaced validator once its handover epoch arrives.

So an entry that names a replaced validator has its handover after the epoch of the entry.

The refill books only a replaced validator whose handover is before the current epoch.

So it books no validator that an entry names, and each entry stays active. -/

/-- From Fulu, each entry of the lookahead passes the active-index test of the state's fork.

The test reads the epoch of the entry's position. -/
private def LookaheadForkActive (state : BeaconState preset fork) : Prop :=
  ∀ fulu : .fusaka ≤ fork,
    ∀ (k : Nat) (inside : k < (preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat),
      ∀ epoch : Epoch,
        epoch.toNat = (getCurrentEpoch state).toNat + k / preset.SLOTS_PER_EPOCH.toNat →
        isActiveAtFork state epoch ((state.proposerLookahead fulu)[k]'inside).toNat = true

/-- A position passes the test of the fork when it holds a validator that passes it. -/
private theorem isActiveAtFork_eq_true_iff {post : Base.Fork} {state : BeaconState preset post}
    {epoch : Epoch} {position : Nat} :
    isActiveAtFork state epoch position = true ↔ ∃ validator,
      state.validators.data[position]? = some validator ∧
        isActiveValidatorAtFork post validator epoch = true := by
  unfold isActiveAtFork
  cases state.validators.data[position]? <;> simp

/-- The test of the fork is stricter than ordinary activity. -/
private theorem LookaheadForkActive.lookaheadActive {state : BeaconState preset fork}
    (h : LookaheadForkActive state) : LookaheadActive state := by
  intro fulu k inside e he
  obtain ⟨validator, found, active⟩ := isActiveAtFork_eq_true_iff.mp (h fulu k inside e he)
  exact isActiveAt_eq_true_iff.mpr ⟨validator, found, isActiveValidator_of_atFork active⟩

/-- Each drawn proposer passes the active-index test of the state's fork. -/
private theorem getBeaconProposerIndices_activeAtFork {state : BeaconState preset fork}
    {epoch : Epoch} {proposers : Vector ValidatorIndex preset.SLOTS_PER_EPOCH.toNat}
    (computed : getBeaconProposerIndices state epoch = .ok proposers) :
    ∀ proposer ∈ proposers.toList, isActiveAtFork state epoch proposer.toNat = true := by
  obtain ⟨active, checked, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨seed, -, drawn⟩ := bind_ok_iff.mp computed
  intro proposer member
  obtain ⟨validator, found, atFork⟩ :=
    (mem_iff_of_getActiveValidatorIndicesChecked_ok checked).mp (List.mem_toArray.mp
    (mem_of_mem_proposerCandidates (mem_of_computeProposerIndices drawn proposer member)))
  exact isActiveAtFork_eq_true_iff.mpr ⟨validator, found, atFork⟩

/-- A state that holds the draw of its own lookahead starts the invariant. -/
private theorem LookaheadForkActive.of_drawn {state : BeaconState preset fork}
    (drawn : ∀ fulu : .fusaka ≤ fork,
      initializeProposerLookahead state = .ok (state.proposerLookahead fulu)) :
    LookaheadForkActive state := by
  intro fulu k inside e he
  obtain ⟨epoch, proposers, epochNat, computed, member⟩ :=
    initializeProposerLookahead_drawn (drawn fulu) k inside
  obtain rfl : e = epoch := UInt64.toNat_inj.mp (by rw [he, epochNat])
  exact getBeaconProposerIndices_activeAtFork computed _ member

/-- A block keeps the invariant.

It keeps the epoch, the lookahead and the test of the fork up to the fixed epoch. -/
private theorem LookaheadForkActive.processBlock
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}
    {block : BeaconBlock preset fork} (h : LookaheadForkActive state)
    (ok : Consensus.processBlock config checks engine state block = .ok after) :
    LookaheadForkActive after := by
  intro fulu k inside e he
  have epoch : getCurrentEpoch after = getCurrentEpoch state := by
    simp only [getCurrentEpoch, (frame_processBlock ok).slot]
  rw [epoch] at he
  rw [processBlock_proposerLookahead ok, forkActiveKept_processBlock ok e
    (lookahead_le_fixed covers inside 0 (by simpa using he) (Nat.zero_le _))]
  exact h fulu k inside e he

/-- From PQ, a slot keeps the invariant, given Q and two epochs below FAR.

They are the PQ fork epoch and the end of the consolidation queue after the slot.

An entry kept through the epoch step names a validator that the refill does not book. -/
private theorem LookaheadForkActive.advanceSlot
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (pq : .pq ≤ fork) (live : config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH)
    {state after : BeaconState preset fork} (h : LookaheadForkActive state)
    (held : ActivatedEligible state) (ok : Consensus.advanceSlot config checks state = .ok after)
    (below : after.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠
      FAR_FUTURE_EPOCH) :
    LookaheadForkActive after := by
  have near := nearExitKept_advanceSlot pq live ok
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [cachedEq] at epochedOk
  obtain ⟨end_, epochedOk⟩ | ⟨inner, same⟩ := epochIfLast_cases epochedOk
  · intro fulu k inside e he
    obtain ⟨m, looked, mSlot, mLook, draw, validators, lookEq, -⟩ :=
      processEpoch_lookahead_cut fulu epochedOk
    -- The epoch step shifts the lookahead by one epoch.
    --
    -- It draws the new last epoch from the registry.
    obtain ⟨ahead, last, aheadEq, drawn, spec⟩ := processProposerLookahead_spec draw
    have positive : 0 < preset.SLOTS_PER_EPOCH.toNat :=
      Nat.pos_of_ne_zero fun zero => by simp [zero] at inside
    have epochNext :
        (getCurrentEpoch run.result).toNat = (getCurrentEpoch state).toNat + 1 := by
      simp only [getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_boundary run.next_toNat end_
    rw [show run.result.proposerLookahead fulu =
      looked.proposerLookahead fulu from congrFun lookEq fulu, spec k inside]
    split
    · rename_i shifted
      rw [show m.proposerLookahead fulu = state.proposerLookahead fulu from congrFun mLook fulu]
      have was := h fulu (k + preset.SLOTS_PER_EPOCH.toNat) shifted e (by
        rw [Nat.add_div_right _ positive, he, epochNext]; omega)
      obtain ⟨v, read, atFork⟩ := isActiveAtFork_eq_true_iff.mp was
      have le := lookahead_le_fixed (state := state) covers inside 1 (by rw [he, epochNext])
        (Nat.le_refl _)
      have guard : (getCurrentEpoch run.result).toNat ≤ (activityFixedEpoch state).toNat + 1 := by
        rw [epochNext, activityFixedEpoch_toNat]
        have := (getCurrentEpoch state).toNat_lt
        omega
      rcases near.transport below read (held _ v read) le guard was with kept | ⟨replaced, early⟩
      · exact kept
      -- A replaced validator that passes the test at the entry's epoch hands over after it.
      · exfalso
        unfold isActiveValidatorAtFork at atFork
        simp only [pq, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
          Bool.and_eq_false_iff, decide_eq_false_iff_not] at atFork
        unfold PqDeposits.replaced at replaced
        have lt := of_decide_eq_true replaced
        rw [UInt64.lt_iff_toNat_lt, epochNext] at early
        rcases atFork.1 with notLt | notLe
        · exact notLt lt
        · rw [UInt64.le_iff_toNat_le] at notLe
          have after : (getCurrentEpoch state).toNat + 1 ≤ e.toNat := by
            rw [he, epochNext]
            exact Nat.le_add_right _ _
          exact notLe (Nat.le_of_lt (Nat.lt_of_lt_of_le early after))
    · rename_i unshifted
      have curM : (getCurrentEpoch m).toNat = (getCurrentEpoch state).toNat := by
        simp only [getCurrentEpoch_toNat, mSlot]
      have top : k / preset.SLOTS_PER_EPOCH.toNat = preset.MIN_SEED_LOOKAHEAD.toNat :=
        Nat.div_eq_of_lt_le (by
          have := unshifted
          simp only [Nat.not_lt, Nat.add_mul, Nat.one_mul] at this
          omega) inside
      obtain rfl : e = ahead := UInt64.toNat_inj.mp (by
        rw [he, epochNext, top, aheadEq, curM]
        omega)
      have fresh : ∀ p ∈ last.toList, isActiveAtFork run.result e p.toNat = true :=
        fun p member => by
          have drawnActive := getBeaconProposerIndices_activeAtFork drawn p member
          unfold isActiveAtFork at drawnActive ⊢
          rw [show run.result.validators.data = m.validators.data from validators]
          exact drawnActive
      exact fresh _ (by simp)
  · intro fulu k inside e he
    have epochSame : getCurrentEpoch run.result = getCurrentEpoch state := by
      apply UInt64.toNat_inj.mp
      simp only [getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_inside run.next_toNat inner
    rw [epochSame] at he
    have was := h fulu k inside e he
    rw [AdvanceSlotRun.result, same] at *
    exact was

/-- Q and the invariant of the fork from PQ, with ordinary activity before PQ. -/
private def LookaheadHolds {f : Base.Fork} (state : BeaconState preset f) : Prop :=
  LookaheadActive state ∧ (.pq ≤ f → LookaheadForkActive state ∧ ActivatedEligible state)

/-- A fork at or after PQ is PQ. -/
private theorem eq_pq_of_pq_le {fork : Base.Fork} (late : .pq ≤ fork) : fork = .pq := by
  cases fork <;> first | rfl | exact absurd late (by decide)

/-- The queue end never moves back along a PQ run.

So a last state whose queue end is below FAR has every earlier PQ state below FAR too. -/
private theorem ne_far_of_run {epochCharge : Nat}
    (law : EpochCharged preset config checks epochCharge) {y x : ForkedBeaconState preset}
    (pqy : .pq ≤ y.fork) (tail : Run config checks y x)
    (final : ∀ pq : .pq ≤ x.fork,
      x.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH) :
    y.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pqy) ≠ FAR_FUTURE_EPOCH := by
  have charged := Run.runCharged law pqy tail
  have le := charged.le
  have farX := final charged.pq
  unfold queueEnd at le
  have electraY : Fork.pectra ≤ y.fork := Nat.le_trans (by decide) pqy
  have electraX : Fork.pectra ≤ x.fork := Nat.le_trans (by decide) charged.pq
  simp only [electraY, electraX, ↓reduceDIte] at le
  intro far
  rw [far] at le
  have := (x.state.earliestConsolidationEpoch (Nat.le_trans (by decide) charged.pq)).toNat_lt
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  exact farX (UInt64.toNat_inj.mp (by omega))

/-- Along a run from genesis, the lookahead invariant holds at each state before the last.

A further run takes that state to the last state.

From PQ, the last state has a queue end below FAR, and some epoch charge bounds each epoch. -/
private theorem Run.lookaheadHolds {g x : ForkedBeaconState preset}
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (genesis : Genesis config checks g)
    (inputs : .pq ≤ x.fork → config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH ∧
      (∃ epochCharge, EpochCharged preset config checks epochCharge) ∧
      ∀ pq : .pq ≤ x.fork,
        x.state.earliestConsolidationEpoch (Nat.le_trans (by decide) pq) ≠ FAR_FUTURE_EPOCH) :
    ∀ {y : ForkedBeaconState preset}, Run config checks g y → Run config checks y x →
      LookaheadHolds y.state := by
  intro y run
  induction run with
  | nil =>
    intro _
    have before := genesis.before
    exact ⟨fun fulu => (Nat.not_le_of_lt before (Nat.le_trans (by decide) fulu)).elim,
      fun pq => absurd (Nat.le_trans (by decide) pq) (Nat.not_le_of_lt before)⟩
  | @snoc middle last pre step ih =>
    intro tail
    have forward := step.chainStep.fork_le
    have prior := ih ((Run.nil.snoc step).append tail)
    by_cases beforePq : middle.fork < .pq
    · -- From a state before PQ, the step keeps ordinary activity.
      have active := prior.1.chainStep covers step.chainStep beforePq
      refine ⟨active, fun pq => ⟨?_, pre.activatedEligible_firstPq genesis beforePq step⟩⟩
      -- The step crosses into PQ, so it is a slot whose last upgrade draws the lookahead.
      cases step with
      | block _ _ _ _ => exact absurd (Nat.lt_of_lt_of_le beforePq pq) (Nat.lt_irrefl _)
      | slot ok =>
        obtain ⟨advanced, -, upgraded⟩ := bind_ok_iff.mp ok
        exact processUpgrades_induction (config := config) (checks := checks)
          (forked := ⟨middle.fork, advanced⟩)
          (property := fun u => .pq ≤ u.fork → LookaheadForkActive u.state)
          (fun _ stepOk late => LookaheadForkActive.of_drawn fun fulu =>
            upgradeNext_proposerLookahead_redraw stepOk (eq_pq_of_pq_le late) fulu)
          (fun late => absurd (Nat.lt_of_lt_of_le beforePq late) (Nat.lt_irrefl _))
          upgraded pq
    · -- From PQ, the fork invariant and Q carry the ordinary invariant.
      have pqMid : .pq ≤ middle.fork := Nat.le_of_not_lt beforePq
      obtain ⟨held, eligible⟩ := prior.2 pqMid
      have pqLast : .pq ≤ last.fork := Nat.le_trans pqMid forward
      have pqX : .pq ≤ x.fork := (Run.runCharged epochCharged_epochConsolidationCharge pqLast
        tail).pq
      obtain ⟨live, ⟨_, law⟩, final⟩ := inputs pqX
      have lastBelow := ne_far_of_run law pqLast tail final
      have stays : LookaheadForkActive last.state ∧ ActivatedEligible last.state := by
        cases step with
        | block engine signed _ ok =>
          obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
          exact ⟨held.processBlock covers blockRun.processedOk,
            activatedEligible_processBlock pqMid blockRun.processedOk eligible⟩
        | slot ok =>
          obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
          -- From PQ no upgrade follows the slot.
          have reached := processUpgrades_induction (config := config) (checks := checks)
            (forked := ⟨middle.fork, advanced⟩)
            (property := fun u => middle.fork ≤ u.fork ∧
              (u.fork = middle.fork → u = ⟨middle.fork, advanced⟩))
            (fun {_ post} ⟨le, _⟩ _ => ⟨Nat.le_trans le (Nat.le_of_lt post.property),
              fun same => by
                have crossed := Nat.lt_of_le_of_lt le post.property
                rw [same] at crossed
                exact absurd crossed (Nat.lt_irrefl _)⟩)
            ⟨Nat.le_refl _, fun _ => rfl⟩ upgraded
          obtain rfl := reached.2 ((eq_pq_of_pq_le pqLast).trans (eq_pq_of_pq_le pqMid).symm)
          exact ⟨held.advanceSlot covers pqMid live eligible advancedOk lastBelow,
            activatedEligible_advanceSlot pqMid live advancedOk lastBelow eligible⟩
      exact ⟨stays.1.lookaheadActive, fun _ => stays⟩

/-- From PQ, the inputs that keep the end of the consolidation queue below FAR along a run.

A2 takes the same inputs (`NearExitKept.transport_of_split`).

The PQ fork epoch is below FAR, and an epoch charge bounds each epoch's rise of the queue end.

A split of a run from genesis to the last state at its first PQ state has a run ceiling below FAR.

The ceiling is read from the last state before PQ. -/
def PqRunCeiling (config : Config) (checks : SignatureChecks)
    (g y : ForkedBeaconState preset) : Prop :=
  config.PQ_FORK_EPOCH ≠ FAR_FUTURE_EPOCH ∧
    ∃ epochCharge, EpochCharged preset config checks epochCharge ∧
      ∃ (x p : ForkedBeaconState preset) (_ : Run config checks g x)
        (_ : Step config checks x p) (suffix : Run config checks p y),
        x.fork < .pq ∧ .pq ≤ p.fork ∧
          runCeiling epochCharge suffix.blocks x y < FAR_FUTURE_EPOCH.toNat

/-- Along a run from genesis, each proposer of the lookahead is active in its epoch.

The preset must have `MAX_SEED_LOOKAHEAD` above `MIN_SEED_LOOKAHEAD`.

From PQ the run must meet `PqRunCeiling`.

Otherwise the refill could book a validator that an entry names. -/
theorem Run.lookaheadActive {g x : ForkedBeaconState preset}
    (covers : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (genesis : Genesis config checks g) (run : Run config checks g x)
    (ceiling : .pq ≤ x.fork → PqRunCeiling config checks g x) :
    LookaheadActive x.state := by
  refine (Run.lookaheadHolds covers genesis (fun pqX => ?_) run .nil).1
  obtain ⟨live, epochCharge, law, y, p, pre, step, suffix, before, pqp, below⟩ := ceiling pqX
  obtain ⟨fork, b⟩ := x
  exact ⟨live, ⟨epochCharge, law⟩, fun pq =>
    (Run.split_ne_far law pre genesis before step pqp pq suffix below).2.2⟩

/-- Under the lookahead invariant, a successful proposer read returns an active validator.

The validator is active in the state's current epoch, at every fork.

Before Fulu the invariant is vacuous, and the proposer is sampled from the active indices.

From Fulu the invariant constrains the cached proposer indices. -/
theorem LookaheadActive.proposer_active {state : BeaconState preset fork}
    (h : LookaheadActive state) {proposer : ValidatorIndex}
    (ok : getBeaconProposerIndex state = .ok proposer) :
    isActiveAt state (getCurrentEpoch state) proposer.toNat = true := by
  by_cases fulu : .fusaka ≤ fork
  · -- From Fulu the proposer is read from the lookahead, so it is active in the epoch of its slot.
    unfold getBeaconProposerIndex at ok
    simp only [fulu, ↓reduceDIte] at ok
    split at ok
    · cases ok
    · rename_i nonzero
      simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok
      have small := toNat_mod_lt (i := state.slot) nonzero
      exact h fulu _ (Nat.lt_of_lt_of_le small (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
        _ (by rw [Nat.div_eq_of_lt small]; rfl)
  · -- Before Fulu the proposer is sampled from the active indices, in a bounded registry.
    have early : fork < .glamsterdam := Nat.lt_trans (Nat.lt_of_not_le fulu) (by decide)
    obtain ⟨validator, found, active⟩ := (mem_getActiveValidatorIndices
      (state.validators.bound early)).mp (mem_getActiveValidatorIndices_of_getBeaconProposerIndex
        fulu ok)
    exact isActiveAt_eq_true_iff.mpr ⟨validator, found, isActiveValidator_of_atFork active⟩

/-! ## Control -/

/-- Control, on an arbitrary state: a booking moves the entrant's activation past the lookahead.

So a validator that an entry names, active at the entry's epoch, is inactive there afterwards.

From PQ only Q and the handover after the entry keep the refill from booking such a validator.

This is not a run from genesis. -/
theorem moveToActiveValidator_unactivates {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {perEpoch amount forkEpoch epoch : UInt64}
    (moved : PqDeposits.moveToActiveValidator perEpoch s electra index amount forkEpoch =
      .ok (t, epoch))
    {e : Epoch} (inside : e.toNat ≤ (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat) :
    ∃ w, getValidator t index = .ok w ∧ isActiveValidator w e = false := by
  obtain ⟨_, entered, _, final, assigned, _⟩ := PqDeposits.moveToActiveValidator_entry moved
  have copy := moved
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, liftArith, mapError_ok_iff, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at copy
  obtain ⟨first, firstOk, ⟨atEpoch, _⟩, queued, _, _, _, _, _, rfl⟩ := copy
  -- The booking is at or after the first activation epoch, one past the lookahead.
  have firstValue := (computeActivationExitEpoch_ok_iff.mp firstOk).2
  have later := (churnQueue_spend queued).1
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_max] at later
  refine ⟨entered, final, ?_⟩
  simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  left
  rw [assigned, UInt64.le_iff_toNat_le]
  show ¬ atEpoch.toNat ≤ e.toNat
  omega

end EthLib.Consensus
