module

public import EthLib.Consensus.Proofs.Transition.AttestingSetUpdateTotal
public import EthLib.Consensus.Proofs.Transition.RunAttestingSets
public import EthLib.Consensus.Proofs.Transition.Totality.PtcWindow
import EthLib.Base.Proofs.MapM
import EthLib.Base.Proofs.Except

/-!
# Proofs: a run keeps its attesting sets within `CORE_SIZE` and `ORBIT_SIZE`

Every attesting set that a state reads has a core of at most `CORE_SIZE` validators.

It has an orbit of at most `ORBIT_SIZE`.

The upgrade writes sets of that size.

Its core is the top `CORE_SIZE` of the upgrade epoch's candidates (`computeUpgradeCore_spec`).

`compute_orbit_indices` draws `min ORBIT_SIZE (size of the pool)`.

The update cuts its core to the top `CORE_SIZE`.

During a leak it keeps the core of the set before, less the validators that left.

So the core of the set that it writes is at most `max CORE_SIZE (core before)`.

Every other step keeps each set that it reads.

With this fact, a slot's committees hold at most 256 members on mainnet.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- Each attesting set that a state reads has a core of at most `CORE_SIZE` validators.

It has an orbit of at most `ORBIT_SIZE`. -/
def AttestingSetsSized (config : Config) (state : BeaconState preset fork) : Prop :=
  ∀ (pq : .pq ≤ fork) (epoch : Epoch) (attestingSet : AttestingSet preset),
    getAttestingSet state pq epoch = .ok attestingSet →
      attestingSet.core.data.size ≤ config.CORE_SIZE.toNat ∧
        attestingSet.orbit.data.size ≤ config.ORBIT_SIZE.toNat

/-- Before PQ no set is read, so each set that is read is within the sizes. -/
theorem AttestingSetsSized.of_lt (before : fork < .pq) (state : BeaconState preset fork) :
    AttestingSetsSized config state :=
  fun pq => absurd pq (Nat.not_le_of_lt before)

/-- A state that keeps every set read keeps the sizes. -/
theorem AttestingSetsSized.of_kept {state after : BeaconState preset fork}
    (sets : SetsKept state after) (sized : AttestingSetsSized config state) :
    AttestingSetsSized config after := by
  intro pq epoch attestingSet readOk
  rw [sets.getAttestingSet_eq] at readOk
  exact sized pq epoch attestingSet readOk

/-! ## The core of the update -/

/-- Entering the core leaves it at most `CORE_SIZE`, or as long as it was.

A free seat takes the entrant, and the entrant of a full core replaces a member. -/
theorem enterCore_length_le {state : BeaconState preset fork} {core core' : List ValidatorIndex}
    {epoch : Epoch} {index : ValidatorIndex}
    (computed : enterCore config state epoch core index = .ok core') :
    core'.length ≤ max config.CORE_SIZE.toNat core.length := by
  rcases enterCore_eq computed with ⟨free, rfl⟩ | ⟨full, lowest, lowestOk, rfl⟩
  · have insertLe : (core.insert index).length ≤ core.length + 1 := by
      rw [List.length_insert]; split <;> omega
    omega
  · have insertLe : ((core.erase lowest).insert index).length ≤ (core.erase lowest).length + 1 := by
      rw [List.length_insert]; split <;> omega
    have erased := List.length_erase_of_mem (getLowestBalanceCoreValidator_mem lowestOk)
    have : 0 < core.length := List.length_pos_of_mem (getLowestBalanceCoreValidator_mem lowestOk)
    omega

/-- The entry loop leaves the core at most `CORE_SIZE`, or as long as it was. -/
theorem admitEntrants_length_le {state : BeaconState preset fork} {epoch : Epoch} :
    ∀ {core entrants core' : List ValidatorIndex} {budget kept : Gwei},
      admitEntrants config state epoch core entrants budget = .ok (core', kept) →
      core'.length ≤ max config.CORE_SIZE.toNat core.length
  | core, [], core', budget, kept, computed => by
    simp only [admitEntrants, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    exact computed.1 ▸ le_max_right _ _
  | core, index :: rest, core', budget, kept, computed => by
    simp only [admitEntrants] at computed
    simp only [bind, Except.bind] at computed
    split at computed
    · cases computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      exact computed.1 ▸ le_max_right _ _
    split at computed
    · cases computed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
      exact computed.1 ▸ le_max_right _ _
    split at computed
    · cases computed
    rename_i entered enteredOk
    have first := enterCore_length_le enteredOk
    have last := admitEntrants_length_le computed
    omega

/-- The core that `updateCore` returns has a bounded length.

It has at most the larger of `CORE_SIZE` and the previous core length.

The previous core is that of the set that `updateCore` reads, at the epoch before. -/
theorem updateCore_length_le {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {candidates core : List ValidatorIndex}
    (computed : updateCore config state pq epoch candidates = .ok (after, core)) :
    ∃ (previousEpoch : Epoch) (previousSet : AttestingSet preset),
      getAttestingSet state pq previousEpoch = .ok previousSet ∧
        core.length ≤ max config.CORE_SIZE.toNat previousSet.core.data.size := by
  unfold updateCore at computed
  obtain ⟨previousEpoch, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨previousSet, previousOk, computed⟩ := bind_ok_iff.mp computed
  refine ⟨previousEpoch, previousSet, previousOk, ?_⟩
  obtain ⟨departed, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨leak, -, computed⟩ := bind_ok_iff.mp computed
  -- The previous core cut to the candidates repeats nothing and is part of the previous core.
  have keptLength : ((previousSet.core.data.toList.filter (candidates.contains ·)).eraseDups).length ≤
      previousSet.core.data.size := by
    have sub : ∀ x ∈ (previousSet.core.data.toList.filter (candidates.contains ·)).eraseDups,
        x ∈ previousSet.core.data.toList := fun x member =>
      (List.mem_filter.mp (List.mem_eraseDups.mp member)).1
    simpa using ((nodup_eraseDups _).subperm sub).length_le
  split at computed
  · obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    rw [List.length_mergeSort]
    omega
  · obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨entrants, -, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨⟨admitted, kept'⟩, pairOk, computed⟩ := bind_ok_iff.mp computed
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at computed
    obtain ⟨rfl, rfl⟩ := computed
    have := admitEntrants_length_le pairOk
    rw [List.length_mergeSort]
    omega

/-! ## The sets that are written -/

/-- An attesting set that `computeAttestingSet` returns has the core that it was given.

It has an orbit of at most `ORBIT_SIZE`. -/
theorem computeAttestingSet_sizes {state : BeaconState preset fork} {epoch : Epoch}
    {core candidates : List ValidatorIndex} {attestingSet : AttestingSet preset}
    (computed : computeAttestingSet config state epoch core candidates = .ok attestingSet) :
    attestingSet.core.data.size = core.length ∧
      attestingSet.orbit.data.size ≤ config.ORBIT_SIZE.toNat := by
  unfold computeAttestingSet at computed
  obtain ⟨orbit, orbitOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨storedCore, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨storedOrbit, storedOrbitOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨count, -, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  refine ⟨?_, ?_⟩
  · have := congrArg List.length (toAttestingSetIndices_ok coreOk)
    simpa using this
  · have stored := congrArg List.length (toAttestingSetIndices_ok storedOrbitOk)
    show storedOrbit.data.size ≤ _
    simp only [Array.length_toList] at stored
    rw [stored]
    -- The orbit has `min ORBIT_SIZE (size of the pool)` draws.
    unfold computeOrbitIndices at orbitOk
    obtain ⟨seed, -, orbitOk⟩ := bind_ok_iff.mp orbitOk
    obtain ⟨count, -, orbitOk⟩ := bind_ok_iff.mp orbitOk
    obtain ⟨drawn, drawnOk, orbitOk⟩ := bind_ok_iff.mp orbitOk
    simp only [pure, Except.pure, Except.ok.injEq] at orbitOk
    subst orbitOk
    obtain ⟨length, -⟩ := mapM_eq_ok_iff.mp drawnOk
    simp only [List.length_mergeSort, length, List.length_range]
    exact Nat.min_le_left _ _

/-- The update keeps the sets within the sizes.

The set that it writes takes the core that `updateCore` returns, which the set before bounds. -/
theorem AttestingSetsSized.of_processAttestingSetUpdate {state after : BeaconState preset fork}
    {pq : .pq ≤ fork} (computed : processAttestingSetUpdate config state pq = .ok after)
    (sized : AttestingSetsSized config state) : AttestingSetsSized config after := by
  rw [processAttestingSetUpdate_eq] at computed
  obtain ⟨epoch, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, writtenOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨⟨kept, rfl⟩, -, coreInside⟩ := computeCoreIndicesFrom_spec coreOk
  obtain ⟨writtenEpoch, -, -⟩ := computeAttestingSet_spec writtenOk coreInside
  obtain ⟨writtenCore, writtenOrbit⟩ := computeAttestingSet_sizes writtenOk
  -- The core that is written is bounded by the set before it, which the state bounds.
  obtain ⟨previousEpoch, previousSet, -, previousOk, coreLength, -⟩ :=
    computeCoreIndicesFrom_bounds coreOk
  have previousSized := sized pq previousEpoch previousSet previousOk
  intro late read attestingSet readOk
  rcases getAttestingSet_of_writeCircular
    (state := { state with coreEntryBalance := fun _ => kept }) ringOk writtenEpoch readOk with
    ⟨-, rfl⟩ | old
  · exact ⟨by omega, writtenOrbit⟩
  · exact sized late read attestingSet old

/-! ## The upgrade -/

/-- Writing one set within the sizes keeps the sets within the sizes. -/
theorem AttestingSetsSized.of_writeCircular {state : BeaconState preset fork}
    {late : .pq ≤ fork} {epoch : Epoch} {written : AttestingSet preset}
    {ring : Vector (AttestingSet preset) preset.ATTESTING_SET_EPOCHS.toNat}
    (computed : writeCircular (state.attestingSets late) epoch written = .ok ring)
    (writtenEpoch : written.epoch = epoch)
    (core : written.core.data.size ≤ config.CORE_SIZE.toNat)
    (orbit : written.orbit.data.size ≤ config.ORBIT_SIZE.toNat)
    (sized : AttestingSetsSized config state) :
    AttestingSetsSized config { state with attestingSets := fun _ => ring } := by
  intro pq read attestingSet readOk
  rcases getAttestingSet_of_writeCircular computed writtenEpoch readOk with ⟨-, rfl⟩ | old
  · exact ⟨core, orbit⟩
  · exact sized pq read attestingSet old

/-- A ring of empty sets is within the sizes. -/
theorem AttestingSetsSized.of_replicate {state : BeaconState preset fork}
    (empty : ∀ late : .pq ≤ fork, state.attestingSets late = Vector.replicate _ default) :
    AttestingSetsSized config state := by
  intro late read attestingSet readOk
  unfold getAttestingSet at readOk
  rw [empty late] at readOk
  unfold readCircular at readOk
  dsimp only at readOk
  by_cases nonzero : preset.ATTESTING_SET_EPOCHS = 0
  · simp [nonzero, bind, Except.bind] at readOk
  simp only [nonzero, ↓reduceDIte, Vector.getElem_replicate, bind, Except.bind] at readOk
  split at readOk
  · simp only [pure, Except.pure, Except.ok.injEq] at readOk
    subst readOk
    show (AttestingSet.empty 0 : AttestingSet preset).core.data.size ≤ _ ∧
      (AttestingSet.empty 0 : AttestingSet preset).orbit.data.size ≤ _
    simp [AttestingSet.empty]
  · simp [throw, throwThe, MonadExceptOf.throw] at readOk

/-- An attesting set of the upgrade is within the sizes.

Its core takes `CORE_SIZE` entrants at most, and its orbit is drawn from the pool. -/
theorem computeUpgradeAttestingSet_sizes {post : BeaconState preset .pq} {epoch : Epoch}
    {attestingSet : AttestingSet preset}
    (computed : computeUpgradeAttestingSet config post epoch = .ok attestingSet) :
    attestingSet.core.data.size ≤ config.CORE_SIZE.toNat ∧
      attestingSet.orbit.data.size ≤ config.ORBIT_SIZE.toNat := by
  unfold computeUpgradeAttestingSet at computed
  obtain ⟨upgradeCore, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨core, orbit⟩ := computeAttestingSet_sizes computed
  refine ⟨?_, orbit⟩
  -- The core keeps the members of the upgrade core, of at most `CORE_SIZE`, that are candidates.
  rw [core]
  exact (List.length_filter_le _ _).trans (computeUpgradeCore_spec coreOk).1

/-- The upgrade's writes of the attesting sets give sets within the sizes.

They start from a ring of empty sets. -/
theorem upgradeAttestingSets_sized {p q : BeaconState preset .pq}
    (ok : upgradeAttestingSets config p = .ok q)
    (empty : ∀ late : Fork.pq ≤ Fork.pq, p.attestingSets late = Vector.replicate _ default) :
    AttestingSetsSized config q := by
  rw [upgradeAttestingSets_eq (upgradeAttestingSets_next ok)] at ok
  obtain ⟨middle, middleOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨next, nextOk, folded⟩ := bind_ok_iff.mp ok
  -- The empty set of the epoch before the upgrade keeps the sets within the sizes.
  have start : AttestingSetsSized config middle := by
    unfold writeUpgradePreviousSet at middleOk
    dsimp only at middleOk
    split at middleOk
    · obtain ⟨ring, ringOk, middleOk⟩ := bind_ok_iff.mp middleOk
      simp only [pure, Except.pure, Except.ok.injEq] at middleOk
      subst middleOk
      exact (AttestingSetsSized.of_replicate empty).of_writeCircular ringOk rfl
        (by simp [AttestingSet.empty]) (by simp [AttestingSet.empty])
    · cases middleOk
      exact AttestingSetsSized.of_replicate empty
  refine foldlM_ok_invariant_of_mem (fun s : BeaconState preset .pq =>
      AttestingSetsSized config s) ?_ start folded
  intro s nextEpoch t member sized step
  obtain ⟨attestingSet, setOk, step⟩ := bind_ok_iff.mp step
  obtain ⟨ring, ringOk, step⟩ := bind_ok_iff.mp step
  simp only [pure, Except.pure, Except.ok.injEq] at step
  subst step
  obtain ⟨setEpoch, -, -⟩ := computeUpgradeAttestingSet_spec setOk
  obtain ⟨core, orbit⟩ := computeUpgradeAttestingSet_sizes setOk
  exact sized.of_writeCircular ringOk setEpoch core orbit

/-- The upgrade of a merged Heze state gives sets within the sizes. -/
theorem upgradeToPqMerged_sized {sweepThresholds : Std.TreeMap Nat Gwei}
    {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPqMerged config sweepThresholds pre = .ok post) :
    AttestingSetsSized config post := by
  replace ok := upgradeToPqMerged_redraw ok
  obtain ⟨_, _, ok, -, rfl⟩ := ok
  unfold upgradeToPqMergedLookahead at ok
  obtain ⟨validators, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨payments, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨withdrawals, -, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at ok
  simp only [pure, Except.pure, bind, Except.bind] at ok
  split at ok
  · cases ok
  rename_i sets setsOk
  split at ok
  · cases ok
  simp only [Except.ok.injEq] at ok
  subst ok
  rw [liftAccessor, mapError_ok_iff] at setsOk
  have held := upgradeAttestingSets_sized setsOk (fun _ => rfl)
  exact held

/-- The upgrade to PQ gives sets within the sizes. -/
theorem upgradeToPq_sized {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    AttestingSetsSized config post := by
  unfold upgradeToPq at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨-, -, merged, -, upgraded⟩ := ok
  have held := upgradeToPqMerged_sized upgraded
  exact held

/-! ## A run -/

/-- From PQ, an epoch keeps the sets within the sizes. -/
theorem AttestingSetsSized.of_processEpoch (pq : .pq ≤ fork)
    {state after : BeaconState preset fork}
    (computed : processEpoch config checks state = .ok after)
    (sized : AttestingSetsSized config state) : AttestingSetsSized config after := by
  obtain ⟨before, next, head, updated, tail⟩ := processEpoch_cut .attestingSetUpdate computed
  have headSets : SetsKept state before :=
    head.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  have edge := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  have tailSets : SetsKept next after :=
    tail.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  exact (AttestingSetsSized.of_processAttestingSetUpdate edge (sized.of_kept headSets)).of_kept
    tailSets

/-- The stages of a slot's epoch before the attesting-set update keep the sets within the sizes.

So the update reads a core of at most `CORE_SIZE` members when the slot's state holds one. -/
theorem AttestingSetsSized.of_stagesBefore {state update : BeaconState preset fork}
    (slotRun : AdvanceSlotRun config checks state)
    (trace : EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesBefore .attestingSetUpdate) slotRun.cached update)
    (sized : AttestingSetsSized config state) : AttestingSetsSized config update := by
  obtain ⟨_, cachedEq⟩ := processSlot_ok slotRun.cachedOk
  have cached : AttestingSetsSized config slotRun.cached :=
    sized.of_kept (by rw [cachedEq]; exact .of_eq)
  have headSets : SetsKept slotRun.cached update :=
    trace.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  exact cached.of_kept headSets

/-- From PQ, a slot keeps the sets within the sizes. -/
theorem AttestingSetsSized.of_advanceSlot (pq : .pq ≤ fork)
    {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after)
    (sized : AttestingSetsSized config state) : AttestingSetsSized config after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cached : AttestingSetsSized config run.cached :=
    sized.of_kept (by rw [cachedEq]; exact .of_eq)
  have epoched : AttestingSetsSized config run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact cached.of_processEpoch pq epochedOk
    · exact same ▸ cached
  exact epoched.of_kept (state := run.epoched) (after := run.result) .of_eq

/-- Some count of slots keeps the sets within the sizes. -/
theorem AttestingSetsSized.of_advanceSlots :
    ∀ {count : Nat} {state after : BeaconState preset fork},
      advanceSlots config checks count state = .ok after →
        AttestingSetsSized config state → AttestingSetsSized config after
  | 0, state, after, computed, sized => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ sized
  | count + 1, state, after, computed, sized => by
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    by_cases pq : .pq ≤ fork
    · exact AttestingSetsSized.of_advanceSlots rest (sized.of_advanceSlot pq nextOk)
    · exact .of_lt (Nat.lt_of_not_le pq) _

/-- Processing slots keeps the sets within the sizes.

It does so as for the shuffling sources of a store's slot committees. -/
theorem AttestingSetsSized.of_processSlots {state after : BeaconState preset fork} {slot : Slot}
    (computed : processSlots config checks state slot = .ok after)
    (sized : AttestingSetsSized config state) : AttestingSetsSized config after := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨-, -, advanced⟩ := computed
  exact AttestingSetsSized.of_advanceSlots advanced sized

/-- One step of a run keeps the sets within the sizes.

Before PQ no set is read, and the upgrade to PQ writes sets within the sizes. -/
theorem Step.attestingSetsSized {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (sized : AttestingSetsSized config x.state) :
    AttestingSetsSized config y.state := by
  by_cases late : Fork.pq ≤ y.fork
  case neg => exact .of_lt (Nat.lt_of_not_le late) _
  by_cases early : Fork.pq ≤ x.fork
  · cases step with
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) early upgraded
      exact sized.of_advanceSlot early advancedOk
    | block engine signed due computed =>
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps computed
      have sets : SetsKept _ _ := setsKept_processBlock blockRun.processedOk
      rw [show blockRun.processed = _ from same.symm] at sets
      exact sized.of_kept sets
  · cases step with
    | slot computed =>
      obtain ⟨advanced, -, upgraded⟩ := bind_ok_iff.mp computed
      have reached := processUpgrades_induction
        (property := fun u : ForkedBeaconState preset =>
          u.fork < .pq ∨ AttestingSetsSized config u.state)
        (fun {pre post} _ stepOk => by
          by_cases crossed : Fork.pq ≤ post.val.fork
          · obtain ⟨_, upgraded, -, reached, ok⟩ := upgradeNext_toPq stepOk crossed
            rw [reached]
            exact .inr (upgradeToPq_sized ok)
          · exact .inl (Nat.lt_of_not_le crossed))
        (forked := ⟨x.fork, advanced⟩) (.inl (Nat.lt_of_not_le early)) upgraded
      rcases reached with before | held
      · exact absurd late (Nat.not_le_of_lt before)
      · exact held
    | block => exact absurd late early

/-- A run keeps each attesting set that it reads within `CORE_SIZE` and `ORBIT_SIZE`. -/
theorem Run.attestingSetsSized {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (start : AttestingSetsSized config first.state) :
    AttestingSetsSized config last.state := by
  induction run with
  | nil => exact start
  | snoc _ step held => exact step.attestingSetsSized held

/-- A run from before PQ keeps each attesting set that it reads within the sizes. -/
theorem Run.attestingSetsSized_of_lt {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (early : first.fork < .pq) :
    AttestingSetsSized config last.state :=
  run.attestingSetsSized (.of_lt early _)

/-! ## Sets without repeats along a run

The same steps keep the sets without repeats (`AttestingSetsNodup`), with no lookahead premise.

The update writes a set without repeats from one, and every other step keeps the sets.
-/

/-- A state that keeps every set read keeps the sets without repeats. -/
theorem AttestingSetsNodup.of_kept {state after : BeaconState preset fork}
    (sets : SetsKept state after) (nodup : AttestingSetsNodup state) :
    AttestingSetsNodup after := by
  intro pq epoch attestingSet readOk
  rw [sets.getAttestingSet_eq] at readOk
  exact nodup pq epoch attestingSet readOk

/-- The stages of a slot's epoch before the attesting-set update keep the sets without repeats. -/
theorem AttestingSetsNodup.of_stagesBefore {state update : BeaconState preset fork}
    (slotRun : AdvanceSlotRun config checks state)
    (trace : EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesBefore .attestingSetUpdate) slotRun.cached update)
    (nodup : AttestingSetsNodup state) : AttestingSetsNodup update := by
  obtain ⟨_, cachedEq⟩ := processSlot_ok slotRun.cachedOk
  have cached : AttestingSetsNodup slotRun.cached :=
    nodup.of_kept (by rw [cachedEq]; exact .of_eq)
  have headSets : SetsKept slotRun.cached update :=
    trace.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  exact cached.of_kept headSets

/-- From PQ, an epoch keeps the sets without repeats. -/
theorem AttestingSetsNodup.of_processEpoch (pq : .pq ≤ fork)
    {state after : BeaconState preset fork}
    (computed : processEpoch config checks state = .ok after)
    (nodup : AttestingSetsNodup state) : AttestingSetsNodup after := by
  obtain ⟨before, next, head, updated, tail⟩ := processEpoch_cut .attestingSetUpdate computed
  have headSets : SetsKept state before :=
    head.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  have edge := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  have tailSets : SetsKept next after :=
    tail.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  exact (AttestingSetsNodup.of_processAttestingSetUpdate edge (nodup.of_kept headSets)).of_kept
    tailSets

/-- From PQ, a slot keeps the sets without repeats. -/
theorem AttestingSetsNodup.of_advanceSlot (pq : .pq ≤ fork)
    {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after)
    (nodup : AttestingSetsNodup state) : AttestingSetsNodup after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cached : AttestingSetsNodup run.cached :=
    nodup.of_kept (by rw [cachedEq]; exact .of_eq)
  have epoched : AttestingSetsNodup run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact cached.of_processEpoch pq epochedOk
    · exact same ▸ cached
  exact epoched.of_kept (state := run.epoched) (after := run.result) .of_eq

/-- One step of a run keeps the sets without repeats.

Before PQ no set is read, and the upgrade to PQ writes sets without repeats. -/
theorem Step.attestingSetsNodup {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (nodup : AttestingSetsNodup x.state) :
    AttestingSetsNodup y.state := by
  by_cases late : Fork.pq ≤ y.fork
  case neg => exact (AttestingSetsWellFormed.of_lt (Nat.lt_of_not_le late) _).nodup
  by_cases early : Fork.pq ≤ x.fork
  · cases step with
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) early upgraded
      exact nodup.of_advanceSlot early advancedOk
    | block engine signed due computed =>
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps computed
      have sets : SetsKept _ _ := setsKept_processBlock blockRun.processedOk
      rw [show blockRun.processed = _ from same.symm] at sets
      exact nodup.of_kept sets
  · cases step with
    | slot computed =>
      obtain ⟨advanced, -, upgraded⟩ := bind_ok_iff.mp computed
      have reached := processUpgrades_induction
        (property := fun u : ForkedBeaconState preset =>
          u.fork < .pq ∨ AttestingSetsNodup u.state)
        (fun {pre post} _ stepOk => by
          by_cases crossed : Fork.pq ≤ post.val.fork
          · obtain ⟨_, upgraded, -, reached, ok⟩ := upgradeNext_toPq stepOk crossed
            rw [reached]
            exact .inr (upgradeToPq_attestingSetsWellFormed ok).nodup
          · exact .inl (Nat.lt_of_not_le crossed))
        (forked := ⟨x.fork, advanced⟩) (.inl (Nat.lt_of_not_le early)) upgraded
      rcases reached with before | held
      · exact absurd late (Nat.not_le_of_lt before)
      · exact held
    | block => exact absurd late early

/-- A run keeps the sets without repeats. -/
theorem Run.attestingSetsNodup {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (start : AttestingSetsNodup first.state) :
    AttestingSetsNodup last.state := by
  induction run with
  | nil => exact start
  | snoc _ step held => exact step.attestingSetsNodup held

/-- A run from before PQ keeps the sets without repeats. -/
theorem Run.attestingSetsNodup_of_lt {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (early : first.fork < .pq) :
    AttestingSetsNodup last.state :=
  run.attestingSetsNodup (AttestingSetsWellFormed.of_lt early _).nodup

/-! ## The members of a slot's committees on mainnet -/

/-- Take a state whose sets are within the sizes.

On mainnet, from PQ, the committees of a slot hold at most 256 members. -/
theorem size_slotCommitteeMembers_le_of_sized {fork : Fork}
    {state : BeaconState Preset.mainnet fork} {slot : Slot} {members : Array ValidatorIndex}
    (pq : .pq ≤ fork) (sized : AttestingSetsSized Config.mainnet state)
    (found : slotCommitteeMembers state slot = .ok members) : members.size ≤ 256 := by
  cases read : getAttestingSet state pq (computeEpochAtSlot Preset.mainnet slot) with
  | ok attestingSet =>
    obtain ⟨core, orbit⟩ := sized pq _ attestingSet read
    exact size_slotCommitteeMembers_le_mainnet pq read core orbit found
  | error _ =>
    -- No set is read, so there are no active indices to cut.
    have bound := size_slotCommitteeMembers_le_ceil found
    simp only [getActiveValidatorIndices, pq, ↓reduceDIte, read, List.length_nil] at bound
    have slots : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
    rw [slots] at bound
    omega

end EthLib.Consensus
