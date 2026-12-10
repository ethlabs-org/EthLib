module

public import EthLib.Consensus.Proofs.Transition.RunAttestingSets

/-!
# Proofs: the orbit's candidate count stays within the registry

From PQ each attesting set stores `orbitCandidateCount`, the candidates its orbit was drawn from.

An orbit attester's rewards scale by that count over the size of the orbit.

`compute_attesting_set` sets it to the candidates outside the core, so it is at most the candidates.

The candidates are validators of the registry, and the registry never shrinks.

So along a run every set that a state reads has a count at most its registry.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- From PQ, every attesting set that a state reads counts at most its registry as candidates. -/
def AttestingSetsCounted (state : BeaconState preset fork) : Prop :=
  ∀ (pq : .pq ≤ fork) (epoch : Epoch) (attestingSet : AttestingSet preset),
    getAttestingSet state pq epoch = .ok attestingSet →
      attestingSet.orbitCandidateCount.toNat ≤ state.validators.data.size

/-- Before PQ no set is read. -/
theorem AttestingSetsCounted.of_lt (before : fork < .pq) (state : BeaconState preset fork) :
    AttestingSetsCounted state :=
  fun pq => absurd pq (Nat.not_le_of_lt before)

/-- A step that keeps every set read and grows the registry keeps the counts within it. -/
theorem AttestingSetsCounted.of_kept {state after : BeaconState preset fork}
    (sets : SetsKept state after)
    (grows : state.validators.data.size ≤ after.validators.data.size)
    (counted : AttestingSetsCounted state) : AttestingSetsCounted after := by
  intro pq epoch attestingSet readOk
  rw [sets.getAttestingSet_eq] at readOk
  exact Nat.le_trans (counted pq epoch attestingSet readOk) grows

/-- The candidates of an epoch are at most the registry. -/
theorem getAttestingCandidates_length_le {state : BeaconState preset fork} {epoch : Epoch}
    {candidates : List ValidatorIndex}
    (computed : getAttestingCandidates state epoch = .ok candidates) :
    candidates.length ≤ state.validators.data.size := by
  unfold getAttestingCandidates liftArith at computed
  obtain ⟨-, rfl⟩ := Uint64.mapM_ofNatChecked_eq_ok_iff.mp (mapError_ok_iff.mp computed)
  rw [List.length_map]
  refine Nat.le_trans (List.length_filterMap_le _ _) ?_
  simp

/-- An attesting set counts at most the candidates it is computed from. -/
theorem computeAttestingSet_count_le {state : BeaconState preset fork} {epoch : Epoch}
    {core candidates : List ValidatorIndex} {attestingSet : AttestingSet preset}
    (computed : computeAttestingSet config state epoch core candidates = .ok attestingSet) :
    attestingSet.orbitCandidateCount.toNat ≤ candidates.length := by
  unfold computeAttestingSet at computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨count, countOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨-, value⟩ := Uint64.ofNatChecked_ok_iff.mp (mapError_ok_iff.mp countOk)
  simp only
  rw [value]
  exact List.length_filter_le _ _

/-- Writing one set whose count is within the registry keeps the counts within it. -/
theorem AttestingSetsCounted.of_writeCircular {state : BeaconState preset fork}
    {late : .pq ≤ fork} {epoch : Epoch} {written : AttestingSet preset}
    {ring : Vector (AttestingSet preset) preset.ATTESTING_SET_EPOCHS.toNat}
    (computed : writeCircular (state.attestingSets late) epoch written = .ok ring)
    (writtenEpoch : written.epoch = epoch)
    (writtenCount : written.orbitCandidateCount.toNat ≤ state.validators.data.size)
    (counted : AttestingSetsCounted state) :
    AttestingSetsCounted { state with attestingSets := fun _ => ring } := by
  intro pq read attestingSet readOk
  rcases getAttestingSet_of_writeCircular (late := pq) computed writtenEpoch readOk with
    ⟨-, rfl⟩ | old
  · exact writtenCount
  · exact counted pq read attestingSet old

/-- A ring of empty sets counts no candidate. -/
theorem AttestingSetsCounted.of_replicate {state : BeaconState preset fork}
    (empty : ∀ late : .pq ≤ fork, state.attestingSets late = Vector.replicate _ default) :
    AttestingSetsCounted state := by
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
    show (AttestingSet.empty 0 : AttestingSet preset).orbitCandidateCount.toNat ≤ _
    simp [AttestingSet.empty]
  · simp [throw, throwThe, MonadExceptOf.throw] at readOk

/-- The update of the attesting sets keeps the counts within the registry. -/
theorem AttestingSetsCounted.of_processAttestingSetUpdate {state after : BeaconState preset fork}
    {pq : .pq ≤ fork} (computed : processAttestingSetUpdate config state pq = .ok after)
    (counted : AttestingSetsCounted state) : AttestingSetsCounted after := by
  unfold processAttestingSetUpdate at computed
  obtain ⟨epoch, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, candidatesOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, writtenOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨⟨kept, rfl⟩, -, coreInside⟩ := updateCore_spec coreOk
  obtain ⟨writtenEpoch, -, -⟩ := computeAttestingSet_spec writtenOk coreInside
  have count := Nat.le_trans (computeAttestingSet_count_le writtenOk)
    (getAttestingCandidates_length_le candidatesOk)
  exact AttestingSetsCounted.of_writeCircular (state := { state with coreEntryBalance :=
    fun _ => kept }) ringOk writtenEpoch count counted

/-- From PQ, an epoch keeps the counts within the registry. -/
theorem AttestingSetsCounted.of_processEpoch (pq : .pq ≤ fork)
    {state after : BeaconState preset fork}
    (computed : processEpoch config checks state = .ok after)
    (counted : AttestingSetsCounted state) : AttestingSetsCounted after := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨before, next, head, updated, tail⟩ := processEpoch_cut .attestingSetUpdate computed
  have headSets : SetsKept state before :=
    head.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  have atUpdate := counted.of_kept headSets (stepKeeps_epochTrace altair head).1
  have edge := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  have tailSets : SetsKept next after :=
    tail.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  exact (AttestingSetsCounted.of_processAttestingSetUpdate edge atUpdate).of_kept tailSets
    (stepKeeps_epochTrace altair tail).1

/-- From PQ, a slot keeps the counts within the registry. -/
theorem AttestingSetsCounted.of_advanceSlot (pq : .pq ≤ fork)
    {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after)
    (counted : AttestingSetsCounted state) : AttestingSetsCounted after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cached : AttestingSetsCounted run.cached :=
    counted.of_kept (by rw [cachedEq]; exact .of_eq) (by rw [cachedEq]; exact Nat.le_refl _)
  have epoched : AttestingSetsCounted run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact cached.of_processEpoch pq epochedOk
    · exact same ▸ cached
  exact epoched.of_kept (state := run.epoched) (after := run.result) .of_eq (Nat.le_refl _)

/-- The upgrade's writes of the attesting sets keep the counts within the registry.

They start from a ring of empty sets, and no write changes the registry. -/
theorem upgradeAttestingSets_attestingSetsCounted {p q : BeaconState preset .pq}
    (ok : upgradeAttestingSets config p = .ok q)
    (empty : ∀ late : Fork.pq ≤ Fork.pq, p.attestingSets late = Vector.replicate _ default) :
    AttestingSetsCounted q := by
  unfold upgradeAttestingSets at ok
  obtain ⟨middle, middleOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨next, -, folded⟩ := bind_ok_iff.mp ok
  -- The empty set of the epoch before the upgrade counts no candidate.
  have start : AttestingSetsCounted middle := by
    unfold writeUpgradePreviousSet at middleOk
    dsimp only at middleOk
    split at middleOk
    · obtain ⟨ring, ringOk, middleOk⟩ := bind_ok_iff.mp middleOk
      simp only [pure, Except.pure, Except.ok.injEq] at middleOk
      subst middleOk
      exact (AttestingSetsCounted.of_replicate empty).of_writeCircular ringOk rfl
        (by simp [AttestingSet.empty])
    · cases middleOk
      exact AttestingSetsCounted.of_replicate empty
  refine foldlM_ok_invariant (fun s : BeaconState preset .pq => AttestingSetsCounted s)
    ?_ start folded
  intro s epoch t counted step
  obtain ⟨attestingSet, setOk, step⟩ := bind_ok_iff.mp step
  obtain ⟨ring, ringOk, step⟩ := bind_ok_iff.mp step
  simp only [pure, Except.pure, Except.ok.injEq] at step
  subst step
  obtain ⟨setEpoch, -, -⟩ := computeUpgradeAttestingSet_spec setOk
  -- The set counts at most the candidates of the upgraded state.
  have count : attestingSet.orbitCandidateCount.toNat ≤ s.validators.data.size := by
    unfold computeUpgradeAttestingSet at setOk
    obtain ⟨candidates, candidatesOk, setOk⟩ := bind_ok_iff.mp setOk
    obtain ⟨_, -, setOk⟩ := bind_ok_iff.mp setOk
    exact Nat.le_trans (computeAttestingSet_count_le setOk)
      (getAttestingCandidates_length_le candidatesOk)
  exact counted.of_writeCircular ringOk setEpoch count

/-- The upgrade to PQ gives attesting sets whose counts are within the registry. -/
theorem upgradeToPq_attestingSetsCounted {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    AttestingSetsCounted post := by
  unfold upgradeToPq at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨merged, -, mid, upgraded, restarted⟩ := ok
  have held : AttestingSetsCounted mid := by
    unfold upgradeToPqMerged at upgraded
    obtain ⟨validators, -, upgraded⟩ := bind_ok_iff.mp upgraded
    obtain ⟨payments, -, upgraded⟩ := bind_ok_iff.mp upgraded
    obtain ⟨withdrawals, -, upgraded⟩ := bind_ok_iff.mp upgraded
    dsimp only at upgraded
    split at upgraded
    case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at upgraded
    simp only [pure, Except.pure, bind, Except.bind] at upgraded
    split at upgraded
    · cases upgraded
    rename_i sets setsOk
    split at upgraded
    · cases upgraded
    simp only [Except.ok.injEq] at upgraded
    subst upgraded
    rw [liftAccessor, mapError_ok_iff] at setsOk
    -- The lookahead writes no read of a set and keeps the registry.
    have sets := upgradeAttestingSets_attestingSetsCounted setsOk (fun _ => rfl)
    exact fun pq epoch attestingSet readOk => sets pq epoch attestingSet readOk
  unfold restartDepartureQueues at restarted
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at restarted
  obtain ⟨_, -, _, -, _, -, rfl⟩ := restarted
  exact held

/-- One step of a run keeps the counts within the registry.

Before PQ no set is read, and the upgrade to PQ writes sets within the registry. -/
theorem Step.attestingSetsCounted {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (counted : AttestingSetsCounted x.state) :
    AttestingSetsCounted y.state := by
  by_cases late : Fork.pq ≤ y.fork
  case neg => exact .of_lt (Nat.lt_of_not_le late) _
  by_cases early : Fork.pq ≤ x.fork
  · cases step with
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) early upgraded
      exact counted.of_advanceSlot early advancedOk
    | block engine signed due computed =>
      have chain := Step.chainStep (.block engine signed due computed)
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps computed
      have sets : SetsKept _ _ := setsKept_processBlock blockRun.processedOk
      rw [show blockRun.processed = _ from same.symm] at sets
      exact counted.of_kept sets chain.registryGrows
  · cases step with
    | slot computed =>
      obtain ⟨advanced, -, upgraded⟩ := bind_ok_iff.mp computed
      have reached := processUpgrades_induction
        (property := fun u : ForkedBeaconState preset =>
          u.fork < .pq ∨ AttestingSetsCounted u.state)
        (fun {pre post} _ stepOk => by
          by_cases crossed : Fork.pq ≤ post.val.fork
          · obtain ⟨_, upgraded, -, reached, ok⟩ := upgradeNext_toPq stepOk crossed
            rw [reached]
            exact .inr (upgradeToPq_attestingSetsCounted ok)
          · exact .inl (Nat.lt_of_not_le crossed))
        (forked := ⟨x.fork, advanced⟩) (.inl (Nat.lt_of_not_le early)) upgraded
      rcases reached with before | held
      · exact absurd late (Nat.not_le_of_lt before)
      · exact held
    | block => exact absurd late early

/-- A run keeps the counts of its attesting sets within the registry. -/
theorem Run.attestingSetsCounted {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (start : AttestingSetsCounted first.state) :
    AttestingSetsCounted last.state := by
  induction run with
  | nil => exact start
  | snoc _ step held => exact step.attestingSetsCounted held

end EthLib.Consensus
