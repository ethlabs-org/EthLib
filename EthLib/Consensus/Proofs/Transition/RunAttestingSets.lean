module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.SetsKeptBlock
public import EthLib.Consensus.Proofs.Transition.SetsKeptEpoch
public import EthLib.Consensus.Proofs.UpgradeAttestingSets
public import EthLib.Consensus.Proofs.Transition.Trace

/-!
# Proofs: a run keeps its attesting sets well formed

Before PQ no set is read.

The upgrade to PQ writes well formed sets.

From PQ only the attesting set update writes a set, and it writes a well formed one.

Every other step keeps each read of a set, grows the registry and does not lower the epoch.

It also keeps activity up to `MAX_SEED_LOOKAHEAD` epochs ahead.

Every set with a member is at most `MIN_SEED_LOOKAHEAD + 1` epochs ahead.

So each member stays active at the epoch of its set when `MIN_SEED_LOOKAHEAD < MAX_SEED_LOOKAHEAD`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- A step that keeps every set read keeps the sets well formed, given three facts.

It grows the registry and does not lower the current epoch.

It keeps activity up to the fixed epoch. -/
theorem AttestingSetsWellFormed.of_kept
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {state after : BeaconState preset fork} (sets : SetsKept state after)
    (grows : state.validators.data.size ≤ after.validators.data.size)
    (later : getCurrentEpoch state ≤ getCurrentEpoch after)
    (kept : ActiveKept (activityFixedEpoch state) state after)
    (wellFormed : AttestingSetsWellFormed state) : AttestingSetsWellFormed after := by
  have reads := sets.getAttestingSet_eq
  refine ⟨fun pq epoch attestingSet readOk => ?_, fun pq epoch attestingSet readOk => ?_,
    fun pq epoch attestingSet readOk => ?_, ?_⟩
  · rw [reads] at readOk
    exact wellFormed.nodup pq epoch attestingSet readOk
  · rw [reads] at readOk
    intro index member
    exact Nat.lt_of_lt_of_le (wellFormed.inRange pq epoch attestingSet readOk index member) grows
  · rw [reads] at readOk
    intro index member validator found
    -- The set is at most `MIN_SEED_LOOKAHEAD + 1` epochs ahead, inside the fixed epoch.
    have nonempty : attestingSet.members ≠ [] := List.ne_nil_of_mem member
    have window := wellFormed.tagged.read_le readOk nonempty
    have inside : epoch ≤ activityFixedEpoch state := by
      rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
      have := epoch.toNat_lt
      omega
    obtain ⟨old, oldFound, oldActive⟩ : ∃ old, state.validators.data[index.toNat]? = some old ∧
        isActiveValidator old epoch = true := by
      have position := wellFormed.inRange pq epoch attestingSet readOk index member
      refine ⟨_, Array.getElem?_eq_getElem position, ?_⟩
      exact wellFormed.active pq epoch attestingSet readOk index member _
        (Array.getElem?_eq_getElem position)
    have same := kept epoch inside index.toNat
    simp only [isActiveAt, found, oldFound, Option.map_some, Option.getD_some, oldActive] at same
    exact same
  · have later' := UInt64.le_iff_toNat_le.mp later
    exact AttestingSetsTagged.of_kept sets.2 later' wellFormed.tagged

/-- From PQ, an epoch keeps the attesting sets well formed.

The stages before the update keep every set read.

The update writes a well formed set, and the stages after keep every set read again. -/
theorem AttestingSetsWellFormed.of_processEpoch
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (pq : .pq ≤ fork) {state after : BeaconState preset fork}
    (computed : processEpoch config checks state = .ok after)
    (wellFormed : AttestingSetsWellFormed state) : AttestingSetsWellFormed after := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨before, next, head, updated, tail⟩ := processEpoch_cut .attestingSetUpdate computed
  -- The stages before the update.
  have headSets : SetsKept state before :=
    head.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  have headKeeps := stepKeeps_epochTrace altair head
  have atUpdate := wellFormed.of_kept lookahead headSets headKeeps.1
    (UInt64.le_of_eq (by simp only [getCurrentEpoch, headKeeps.2.1])) headKeeps.2.2
  -- The update writes a well formed set.
  have edge := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  have written : AttestingSetsWellFormed next :=
    ⟨.of_processAttestingSetUpdate edge atUpdate.nodup,
      .of_processAttestingSetUpdate edge atUpdate.inRange,
      .of_processAttestingSetUpdate edge atUpdate.active,
      .of_processAttestingSetUpdate edge atUpdate.tagged⟩
  -- The stages after the update.
  have tailSets : SetsKept next after :=
    tail.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  have tailKeeps := stepKeeps_epochTrace altair tail
  exact written.of_kept lookahead tailSets tailKeeps.1
    (UInt64.le_of_eq (by simp only [getCurrentEpoch, tailKeeps.2.1])) tailKeeps.2.2

/-- From PQ, a slot keeps the attesting sets well formed. -/
theorem AttestingSetsWellFormed.of_advanceSlot
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (pq : .pq ≤ fork) {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after)
    (wellFormed : AttestingSetsWellFormed state) : AttestingSetsWellFormed after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  -- Caching the slot writes roots, the header and the availability bits.
  have cached : AttestingSetsWellFormed run.cached :=
    wellFormed.of_kept lookahead (by rw [cachedEq]; exact .of_eq)
      (by rw [cachedEq]; exact Nat.le_refl _)
      (UInt64.le_of_eq (by simp only [getCurrentEpoch, cachedEq]))
      (ActiveKept.of_validators (by rw [cachedEq]) _)
  -- The epoch, when it runs, keeps the slot.
  have epoched : AttestingSetsWellFormed run.epoched ∧ run.epoched.slot = run.cached.slot := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · have keeps := stepKeeps_epochTrace (Nat.le_trans (by decide) pq)
        (processEpoch_trace epochedOk)
      exact ⟨cached.of_processEpoch lookahead pq epochedOk, keeps.2.1⟩
    · exact ⟨same ▸ cached, by rw [same]⟩
  -- The slot moves on by one, which does not lower the current epoch.
  refine epoched.1.of_kept (state := run.epoched) (after := run.result) lookahead .of_eq
    (Nat.le_refl _) ?_ (ActiveKept.of_validators rfl _)
  apply UInt64.le_iff_toNat_le.mpr
  rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
  have next := run.next_toNat
  have slot : run.cached.slot = state.slot := by rw [cachedEq]
  show run.epoched.slot.toNat / _ ≤ run.next.toNat / _
  rw [epoched.2, slot, next]
  exact Nat.div_le_div_right (Nat.le_succ _)

/-- One step of a run keeps the attesting sets well formed.

Before PQ no set is read, and the upgrade to PQ writes well formed sets.

From PQ each slot and block keeps them. -/
theorem Step.attestingSetsWellFormed
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {x y : ForkedBeaconState preset} (step : Step config checks x y)
    (held : AttestingSetsWellFormed x.state) : AttestingSetsWellFormed y.state := by
  by_cases late : Fork.pq ≤ y.fork
  case neg => exact .of_lt (Nat.lt_of_not_le late) _
  by_cases early : Fork.pq ≤ x.fork
  · cases step with
    | slot computed =>
      -- From PQ no upgrade is due, so the step is one slot.
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) early upgraded
      exact held.of_advanceSlot lookahead early advancedOk
    | block engine signed due computed =>
      -- A block keeps every set read, the registry, the epoch order and activity.
      have chain := Step.chainStep (.block engine signed due computed)
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps computed
      have sets : SetsKept _ _ := setsKept_processBlock blockRun.processedOk
      rw [show blockRun.processed = _ from same.symm] at sets
      exact held.of_kept lookahead sets chain.registryGrows chain.currentEpoch_le
        (chain.activeKept_of_pq early)
  · cases step with
    | slot computed =>
      -- The upgrades of the slot cross into PQ through `upgradeToPq`.
      obtain ⟨advanced, -, upgraded⟩ := bind_ok_iff.mp computed
      have reached := processUpgrades_induction
        (property := fun u : ForkedBeaconState preset =>
          u.fork < .pq ∨ AttestingSetsWellFormed u.state)
        (fun {pre post} _ stepOk => by
          by_cases crossed : Fork.pq ≤ post.val.fork
          · obtain ⟨_, upgraded, -, reached, ok⟩ := upgradeNext_toPq stepOk crossed
            rw [reached]
            exact .inr (upgradeToPq_attestingSetsWellFormed ok)
          · exact .inl (Nat.lt_of_not_le crossed))
        (forked := ⟨x.fork, advanced⟩) (.inl (Nat.lt_of_not_le early)) upgraded
      rcases reached with before | wellFormed
      · exact absurd late (Nat.not_le_of_lt before)
      · exact wellFormed
    | block => exact absurd late early

/-- A run keeps its attesting sets well formed.

It needs `MIN_SEED_LOOKAHEAD + 1 ≤ MAX_SEED_LOOKAHEAD`, which holds on mainnet and minimal. -/
theorem Run.attestingSetsWellFormed
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {first last : ForkedBeaconState preset} (run : Run config checks first last)
    (start : AttestingSetsWellFormed first.state) : AttestingSetsWellFormed last.state := by
  induction run with
  | nil => exact start
  | snoc _ step held => exact step.attestingSetsWellFormed lookahead held

/-! ## The range alone

A run keeps every member of its attesting sets in the registry, without the lookahead bound. -/

/-- A step that keeps every set read and grows the registry keeps the members in range. -/
theorem AttestingSetsInRange.of_kept {state after : BeaconState preset fork}
    (sets : SetsKept state after)
    (grows : state.validators.data.size ≤ after.validators.data.size)
    (inRange : AttestingSetsInRange state) : AttestingSetsInRange after := by
  intro pq epoch attestingSet readOk index member
  rw [sets.getAttestingSet_eq] at readOk
  exact Nat.lt_of_lt_of_le (inRange pq epoch attestingSet readOk index member) grows

/-- From PQ, an epoch keeps the members of the attesting sets in range. -/
theorem AttestingSetsInRange.of_processEpoch (pq : .pq ≤ fork)
    {state after : BeaconState preset fork}
    (computed : processEpoch config checks state = .ok after)
    (inRange : AttestingSetsInRange state) : AttestingSetsInRange after := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨before, next, head, updated, tail⟩ := processEpoch_cut .attestingSetUpdate computed
  have headSets : SetsKept state before :=
    head.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  have atUpdate := inRange.of_kept headSets (stepKeeps_epochTrace altair head).1
  have edge := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  have tailSets : SetsKept next after :=
    tail.transport SetsKept SetsKept.refl (fun one two => one.trans two)
      fun k member _ _ ok => setsKept_epochStage (fun same => by
        subst same; exact absurd member (by decide)) ok
  exact (AttestingSetsInRange.of_processAttestingSetUpdate edge atUpdate).of_kept tailSets
    (stepKeeps_epochTrace altair tail).1

/-- From PQ, a slot keeps the members of the attesting sets in range. -/
theorem AttestingSetsInRange.of_advanceSlot (pq : .pq ≤ fork)
    {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after)
    (inRange : AttestingSetsInRange state) : AttestingSetsInRange after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cached : AttestingSetsInRange run.cached :=
    inRange.of_kept (by rw [cachedEq]; exact .of_eq) (by rw [cachedEq]; exact Nat.le_refl _)
  have epoched : AttestingSetsInRange run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact cached.of_processEpoch pq epochedOk
    · exact same ▸ cached
  exact epoched.of_kept (state := run.epoched) (after := run.result) .of_eq (Nat.le_refl _)

/-- One step of a run keeps the members of the attesting sets in range.

Before PQ no set is read, and the upgrade to PQ writes well formed sets. -/
theorem Step.attestingSetsInRange {x y : ForkedBeaconState preset}
    (step : Step config checks x y) (inRange : AttestingSetsInRange x.state) :
    AttestingSetsInRange y.state := by
  by_cases late : Fork.pq ≤ y.fork
  case neg => exact .of_lt (Nat.lt_of_not_le late) _
  by_cases early : Fork.pq ≤ x.fork
  · cases step with
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, advanced⟩) early upgraded
      exact inRange.of_advanceSlot early advancedOk
    | block engine signed due computed =>
      have chain := Step.chainStep (.block engine signed due computed)
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps computed
      have sets : SetsKept _ _ := setsKept_processBlock blockRun.processedOk
      rw [show blockRun.processed = _ from same.symm] at sets
      exact inRange.of_kept sets chain.registryGrows
  · cases step with
    | slot computed =>
      obtain ⟨advanced, -, upgraded⟩ := bind_ok_iff.mp computed
      have reached := processUpgrades_induction
        (property := fun u : ForkedBeaconState preset =>
          u.fork < .pq ∨ AttestingSetsWellFormed u.state)
        (fun {pre post} _ stepOk => by
          by_cases crossed : Fork.pq ≤ post.val.fork
          · obtain ⟨_, upgraded, -, reached, ok⟩ := upgradeNext_toPq stepOk crossed
            rw [reached]
            exact .inr (upgradeToPq_attestingSetsWellFormed ok)
          · exact .inl (Nat.lt_of_not_le crossed))
        (forked := ⟨x.fork, advanced⟩) (.inl (Nat.lt_of_not_le early)) upgraded
      rcases reached with before | wellFormed
      · exact absurd late (Nat.not_le_of_lt before)
      · exact wellFormed.inRange
    | block => exact absurd late early

/-- A run keeps every member of its attesting sets in the registry. -/
theorem Run.attestingSetsInRange {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (start : AttestingSetsInRange first.state) :
    AttestingSetsInRange last.state := by
  induction run with
  | nil => exact start
  | snoc _ step held => exact step.attestingSetsInRange held

/-! ## No repeated member

A run keeps its attesting sets without repeated members, without the lookahead bound. -/

/-- A step that keeps every set read keeps the sets without repeats. -/
theorem AttestingSetsNodup.of_kept {state after : BeaconState preset fork}
    (sets : SetsKept state after) (nodup : AttestingSetsNodup state) :
    AttestingSetsNodup after := by
  intro pq epoch attestingSet readOk
  rw [sets.getAttestingSet_eq] at readOk
  exact nodup pq epoch attestingSet readOk

/-- From PQ, an epoch keeps the attesting sets without repeats. -/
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

/-- From PQ, a slot keeps the attesting sets without repeats. -/
theorem AttestingSetsNodup.of_advanceSlot (pq : .pq ≤ fork)
    {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after)
    (nodup : AttestingSetsNodup state) : AttestingSetsNodup after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cached : AttestingSetsNodup run.cached := nodup.of_kept (by rw [cachedEq]; exact .of_eq)
  have epoched : AttestingSetsNodup run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact cached.of_processEpoch pq epochedOk
    · exact same ▸ cached
  exact epoched.of_kept (state := run.epoched) (after := run.result) .of_eq

/-- One step of a run keeps the attesting sets without repeats.

Before PQ no set is read, and the upgrade to PQ writes well formed sets. -/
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
          u.fork < .pq ∨ AttestingSetsWellFormed u.state)
        (fun {pre post} _ stepOk => by
          by_cases crossed : Fork.pq ≤ post.val.fork
          · obtain ⟨_, upgraded, -, reached, ok⟩ := upgradeNext_toPq stepOk crossed
            rw [reached]
            exact .inr (upgradeToPq_attestingSetsWellFormed ok)
          · exact .inl (Nat.lt_of_not_le crossed))
        (forked := ⟨x.fork, advanced⟩) (.inl (Nat.lt_of_not_le early)) upgraded
      rcases reached with before | wellFormed
      · exact absurd late (Nat.not_le_of_lt before)
      · exact wellFormed.nodup
    | block => exact absurd late early

/-- A run keeps its attesting sets without repeated members. -/
theorem Run.attestingSetsNodup {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (start : AttestingSetsNodup first.state) :
    AttestingSetsNodup last.state := by
  induction run with
  | nil => exact start
  | snoc _ step held => exact step.attestingSetsNodup held

end EthLib.Consensus
