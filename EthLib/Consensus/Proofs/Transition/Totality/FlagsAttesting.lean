module

public import EthLib.Consensus.Proofs.Transition.Totality.FlagsActive
public import EthLib.Consensus.Proofs.Transition.AttestingKept
import EthLib.Consensus.Proofs.Transition.EligibilityAppended
public import EthLib.Consensus.Proofs.Transition.Totality.Quiet
public import EthLib.Consensus.Proofs.Transition.Chain
public import EthLib.Consensus.Proofs.Transition.RingHolds

/-!
# Proofs: from PQ, participation flags are set only at attesting validators, along a chain

From PQ a validator attests at an epoch when it is in the epoch's set (`isAttestingAtFork`).

Each step of a chain keeps every set flag at a validator that attests at the flag's epoch.

A previous flag counts only once the previous epoch is at or after the PQ fork epoch.

The flags carried over by the upgrade to PQ are from the epoch before it.

A slot needs the ring window (`RingWindow`), so that the epoch transition keeps the set it ends.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}
  {state after : BeaconState preset fork}

/-- From PQ, each validator with a flag set attests at the epoch of the flag.

A previous flag counts only from the PQ fork epoch on.

Before PQ it holds vacuously. -/
def FlagsAttesting (state : BeaconState preset fork) : Prop :=
  ∀ (pq : .pq ≤ fork) (i : Nat) (flags : ParticipationFlags) (validator : Validator), flags ≠ 0 →
    state.validators.data[i]? = some validator →
    ((state.previousEpochParticipation (Nat.le_trans (by decide) pq)).data[i]? = some flags →
      state.forkVersions.epoch ≤ getPreviousEpoch state →
      isAttestingAtFork state i.toUInt64 validator (getPreviousEpoch state) = true) ∧
    ((state.currentEpochParticipation (Nat.le_trans (by decide) pq)).data[i]? = some flags →
      isAttestingAtFork state i.toUInt64 validator (getCurrentEpoch state) = true)

/-- Before PQ the flags attest vacuously. -/
theorem FlagsAttesting.of_lt_pq (before : fork < .pq) (state : BeaconState preset fork) :
    FlagsAttesting state :=
  fun pq => absurd pq (Nat.not_le_of_lt before)

/-- From PQ, a validator attests at an epoch when its index is in the epoch's active indices. -/
private theorem isAttestingAtFork_pq (pq : .pq ≤ fork) {index : ValidatorIndex}
    {validator : Validator} {epoch : Epoch} :
    isAttestingAtFork state index validator epoch = true ↔
      index ∈ getActiveValidatorIndices state epoch := by
  unfold isAttestingAtFork
  rw [dite_eq_left pq]
  simp

/-- A step that keeps the sets keeps the active indices from PQ. -/
private theorem SetsKept.getActiveValidatorIndices_eq (kept : SetsKept state after)
    (pq : .pq ≤ fork) (epoch : Epoch) :
    getActiveValidatorIndices after epoch = getActiveValidatorIndices state epoch := by
  unfold getActiveValidatorIndices
  rw [dite_eq_left pq, dite_eq_left pq, kept.getAttestingSet_eq]

/-- Each flag that counts sits at a validator active at the epoch of the flag.

From PQ a member of an attesting set is active only through `AttestingSetsActive`. -/
theorem FlagsAttesting.flagsActive_at (holds : FlagsAttesting state) (pq : .pq ≤ fork)
    (indexable : state.RegistryIndexable) (active : AttestingSetsActive state) {i : Nat}
    {flags : ParticipationFlags} (nonzero : flags ≠ 0) (inside : i < state.validators.data.size) :
    ((state.previousEpochParticipation (Nat.le_trans (by decide) pq)).data[i]? = some flags →
      state.forkVersions.epoch ≤ getPreviousEpoch state →
      isActiveAt state (getPreviousEpoch state) i = true) ∧
    ((state.currentEpochParticipation (Nat.le_trans (by decide) pq)).data[i]? = some flags →
      isActiveAt state (getCurrentEpoch state) i = true) := by
  have index : i.toUInt64.toNat = i := by
    simpa using Nat.lt_of_lt_of_le inside indexable
  have found := Array.getElem?_eq_getElem inside
  have activeAt {epoch : Epoch}
      (attesting : isAttestingAtFork state i.toUInt64 state.validators.data[i] epoch = true) :
      isActiveAt state epoch i = true :=
    isActiveAt_eq_true_iff.mpr ⟨_, found,
      isActiveValidator_of_isAttestingAtFork active (by rw [index]; exact found) attesting⟩
  exact ⟨fun previous started => activeAt ((holds pq i flags _ nonzero found).1 previous started),
    fun current => activeAt ((holds pq i flags _ nonzero found).2 current)⟩

/-! ## The upgrade to PQ -/

/-- The upgrade to PQ carries both lists of flags, and starts the fork at the current epoch. -/
private theorem upgradeToPq_flagsFork {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    (post.previousEpochParticipation (by decide)).data =
        (pre.previousEpochParticipation (by decide)).data ∧
      (post.currentEpochParticipation (by decide)).data =
        (pre.currentEpochParticipation (by decide)).data ∧
      post.forkVersions.epoch = getCurrentEpoch pre ∧ post.slot = pre.slot := by
  obtain ⟨merged, mid, merge, upgraded, midPost⟩ := upgradeToPq_merged ok
  -- The merge writes neither list nor the slot, nor do the set writes or the queue restart.
  obtain ⟨_, _, _, _, _, rfl⟩ := mergeConsolidationRegistrations_shape merge
  subst midPost
  replace upgraded := upgradeToPqMerged_redraw upgraded
  obtain ⟨_, _, upgraded, -, rfl⟩ := upgraded
  unfold upgradeToPqMergedLookahead at upgraded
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
  rw [upgradeAttestingSets_frame setsOk]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The upgrade to PQ keeps the flags attesting.

The epoch transition before it must have cleared the current flags.

The previous flags are from before the fork epoch, so they do not count yet.

That needs the fork epoch to be after genesis: at epoch 0 the previous epoch is the fork epoch. -/
theorem FlagsAttesting.of_upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq}
    (fresh : ∀ flags ∈ (pre.currentEpochParticipation (by decide)).data, flags = 0)
    (started : 0 < (getCurrentEpoch pre).toNat)
    (computed : upgradeToPq config pre = .ok post) : FlagsAttesting post := by
  obtain ⟨-, current, forkEpoch, slot⟩ := upgradeToPq_flagsFork computed
  have epoch : getCurrentEpoch post = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, slot]
  intro pq i flags _ nonzero _
  refine ⟨fun _ late => ?_, fun found => ?_⟩
  · -- The previous epoch comes before the fork epoch.
    rw [forkEpoch, getPreviousEpoch, epoch] at late
    have := UInt64.le_iff_toNat_le.mp late
    rw [Uint64.toNat_saturatingSub, UInt64.toNat_one] at this
    omega
  · rw [current] at found
    exact absurd (fresh _ (Array.mem_of_getElem? found)) nonzero

/-! ## Blocks -/

/-- Setting the flags of attesters changes only the positions of the attesters. -/
private theorem foldlM_addAttesterFlags_positions {total : Gwei} {earned : List UInt64}
    {target : Epoch}
    {attesters : List ValidatorIndex} {participation updated : EpochParticipation preset fork}
    {numerator numerator' : Gwei}
    (computed : attesters.foldlM (addAttesterFlags state total earned target)
      (participation, numerator) =
      .ok (updated, numerator')) (j : Nat) (flags : ParticipationFlags)
    (found : updated.data[j]? = some flags) :
    participation.data[j]? = some flags ∨ ∃ attester ∈ attesters, attester.toNat = j := by
  refine foldlM_ok_invariant_of_mem
    (fun (carried : EpochParticipation preset fork × Gwei) => ∀ j flags,
      carried.1.data[j]? = some flags →
        participation.data[j]? = some flags ∨ ∃ attester ∈ attesters, attester.toNat = j)
    (fun ⟨list, _⟩ attester ⟨list', _⟩ mem holds ok => ?_) (fun _ _ found => .inl found)
    computed j flags found
  intro position value present
  unfold addAttesterFlags at ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨_, _, rfl, _⟩ := ok
    dsimp only at present
    rw [Array.getElem?_set] at present
    split at present
    · exact .inr ⟨attester, mem, by assumption⟩
    · exact holds position value present
  · cases ok

/-- A step that keeps the registry, the slot and every read of the attesting sets.

From PQ it sets flags only at validators in the attesting set of the flag's epoch. -/
private def VoteStep (state after : BeaconState preset fork) : Prop :=
  after.validators = state.validators ∧ after.slot = state.slot ∧ SetsKept state after ∧
    ∀ (pq : .pq ≤ fork) (j : Nat) (flags : ParticipationFlags), flags ≠ 0 →
      ((after.previousEpochParticipation (Nat.le_trans (by decide) pq)).data[j]? = some flags →
        (state.previousEpochParticipation (Nat.le_trans (by decide) pq)).data[j]? = some flags ∨
          j.toUInt64 ∈ getActiveValidatorIndices state (getPreviousEpoch state)) ∧
      ((after.currentEpochParticipation (Nat.le_trans (by decide) pq)).data[j]? = some flags →
        (state.currentEpochParticipation (Nat.le_trans (by decide) pq)).data[j]? = some flags ∨
          j.toUInt64 ∈ getActiveValidatorIndices state (getCurrentEpoch state))

private theorem VoteStep.refl (state : BeaconState preset fork) : VoteStep state state :=
  ⟨rfl, rfl, SetsKept.refl state, fun _ _ _ _ => ⟨.inl, .inl⟩⟩

private theorem VoteStep.trans {first second third : BeaconState preset fork}
    (one : VoteStep first second) (two : VoteStep second third) : VoteStep first third := by
  obtain ⟨validators, slot, sets, votes⟩ := one
  obtain ⟨validators', slot', sets', votes'⟩ := two
  have current : getCurrentEpoch second = getCurrentEpoch first := by
    simp only [getCurrentEpoch, slot]
  have previous : getPreviousEpoch second = getPreviousEpoch first := by
    simp only [getPreviousEpoch, current]
  refine ⟨validators'.trans validators, slot'.trans slot, sets.trans sets',
    fun pq j value nonzero => ⟨fun found => ?_, fun found => ?_⟩⟩
  · rcases (votes' pq j value nonzero).1 found with old | fresh
    · exact (votes pq j value nonzero).1 old
    · exact .inr (by rwa [sets.getActiveValidatorIndices_eq pq, previous] at fresh)
  · rcases (votes' pq j value nonzero).2 found with old | fresh
    · exact (votes pq j value nonzero).2 old
    · exact .inr (by rwa [sets.getActiveValidatorIndices_eq pq, current] at fresh)

/-- From PQ, an attestation sets flags only at its signers.

They are members of committees of its target epoch, so they are in the attesting set of it. -/
private theorem voteStep_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    VoteStep state after := by
  refine ⟨(processAttestation_registry computed).1, (frame_processAttestation computed).slot,
    setsKept_processAttestation computed, fun pq => ?_⟩
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  rw [processAttestation_of_altair altair] at computed
  obtain ⟨⟨recent, slotEpoch, -⟩, _, _, _, attesters, updated, _, _, raised, -, -, -, -,
    attestersOk, fold, -, raisedOk, written⟩ := processAttestationAltair_reads computed
  have kept : after.previousEpochParticipation altair = raised.previousEpochParticipation altair ∧
      after.currentEpochParticipation altair = raised.currentEpochParticipation altair := by
    rw [written]
    exact ⟨rfl, rfl⟩
  obtain ⟨_, set⟩ := increaseBalance_ok raisedOk
  obtain ⟨_, rfl⟩ := setBalance_ok set
  -- Each signer is in a committee of the target epoch, so it is in the set of that epoch.
  have attesting : ∀ attester ∈ attesters,
      attester ∈ getActiveValidatorIndices state attestation.data.target.epoch :=
    fun _ mem => by
      obtain ⟨_, _, -, committeeOk, inCommittee⟩ :=
        exists_mem_getBeaconCommittee_of_getAttestingIndices attestersOk mem
      rw [slotEpoch]
      exact mem_getActiveValidatorIndices_of_getBeaconCommittee committeeOk inCommittee
  rw [kept.1, kept.2]
  simp only [BeaconState.putBalance]
  clear kept written set raisedOk
  generalize chosen : (attestation.data.target.epoch == getCurrentEpoch state) = same
    at fold
  intro j value nonzero
  have positions := foldlM_addAttesterFlags_positions fold j value
  cases same
  · have previous : attestation.data.target.epoch = getPreviousEpoch state :=
      recent.resolve_right fun same => by simp [same] at chosen
    refine ⟨fun found => ?_, fun found => .inl found⟩
    rcases positions found with old | ⟨attester, mem, rfl⟩
    · exact .inl (by simpa using old)
    · exact .inr (by simpa [previous] using attesting attester mem)
  · have current : attestation.data.target.epoch = getCurrentEpoch state := by
      simpa using chosen
    refine ⟨fun found => .inl found, fun found => ?_⟩
    rcases positions found with old | ⟨attester, mem, rfl⟩
    · exact .inl (by simpa using old)
    · exact .inr (by simpa [current] using attesting attester mem)

/-- A block keeps the flags attesting.

Its attestations set flags only at members of committees, who are in the set of the target epoch.

The block keeps every read of the attesting sets, and from PQ it appends no validator. -/
theorem FlagsAttesting.of_processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} (holds : FlagsAttesting state)
    (computed : processBlock config checks engine state block = .ok after) :
    FlagsAttesting after := by
  obtain ⟨input, proposersDone, voting, attested, started, proposersOk, slashingsOk, votesOk,
    tail⟩ := processBlock_folds computed
  -- Before the attestations: a block frame that keeps the sets.
  have head : BlockFrame state voting :=
    (frame_operationsInput started).trans <|
      (foldlM_ok_rel BlockFrame BlockFrame.refl BlockFrame.trans
        (fun _ _ _ ok => frame_processProposerSlashing ok) proposersOk).trans <|
      foldlM_ok_rel BlockFrame BlockFrame.refl BlockFrame.trans
        (fun _ _ _ ok => frame_processAttesterSlashing ok) slashingsOk
  have headSets : SetsKept state voting :=
    (setsKept_operationsInput started).trans <|
      (foldlM_ok_rel SetsKept SetsKept.refl SetsKept.trans
        (fun _ _ _ ok => setsKept_processProposerSlashing ok) proposersOk).trans <|
      foldlM_ok_rel SetsKept SetsKept.refl SetsKept.trans
        (fun _ _ _ ok => setsKept_processAttesterSlashing ok) slashingsOk
  have votes : VoteStep voting attested :=
    foldlM_ok_rel VoteStep VoteStep.refl VoteStep.trans
      (fun _ _ _ ok => voteStep_processAttestation ok) votesOk
  have sets := setsKept_processBlock computed
  have slot := (frame_processBlock computed).slot
  have headSlot := head.slot
  have current : getCurrentEpoch after = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  have previous : getPreviousEpoch after = getPreviousEpoch state := by
    simp only [getPreviousEpoch, current]
  have headCurrent : getCurrentEpoch voting = getCurrentEpoch state := by
    simp only [getCurrentEpoch, headSlot]
  have headPrevious : getPreviousEpoch voting = getPreviousEpoch state := by
    simp only [getPreviousEpoch, headCurrent]
  have forkVersions : after.forkVersions = state.forkVersions :=
    (frame_processBlock computed).forkVersions
  intro pq j flags validator nonzero present
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  -- From PQ a block appends no validator, so a flagged position was in the registry before.
  have before : j < state.validators.data.size := by
    rw [← processBlock_validators_size pq computed]
    exact (Array.getElem?_eq_some_iff.mp present).1
  have found := Array.getElem?_eq_getElem before
  rw [isAttestingAtFork_pq pq, isAttestingAtFork_pq pq, sets.getActiveValidatorIndices_eq pq,
    sets.getActiveValidatorIndices_eq pq, previous, current]
  refine ⟨fun flagged late => ?_, fun flagged => ?_⟩
  · rw [forkVersions] at late
    rcases (tail.flags altair j flags).1 flagged with flagged' | ⟨zero, -⟩
    · rcases (votes.2.2.2 pq j flags nonzero).1 flagged' with old | fresh
      · rcases (head.flags altair j flags).1 old with old' | ⟨zero, -⟩
        · exact (isAttestingAtFork_pq pq).mp ((holds pq j flags _ nonzero found).1 old' late)
        · exact absurd zero nonzero
      · rwa [headPrevious, headSets.getActiveValidatorIndices_eq pq] at fresh
    · exact absurd zero nonzero
  · rcases (tail.flags altair j flags).2 flagged with flagged' | ⟨zero, -⟩
    · rcases (votes.2.2.2 pq j flags nonzero).2 flagged' with old | fresh
      · rcases (head.flags altair j flags).2 old with old' | ⟨zero, -⟩
        · exact (isAttestingAtFork_pq pq).mp ((holds pq j flags _ nonzero found).2 old')
        · exact absurd zero nonzero
      · rwa [headCurrent, headSets.getActiveValidatorIndices_eq pq] at fresh
    · exact absurd zero nonzero

/-! ## Slots -/

/-- From PQ, one slot keeps the flags attesting.

Under the ring window the epoch transition keeps who attests at the epoch that ends. -/
theorem FlagsAttesting.of_advanceSlot (holds : FlagsAttesting state) (pq : .pq ≤ fork)
    (window : RingWindow preset)
    (computed : advanceSlot config checks state = .ok after) : FlagsAttesting after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochOk := run.epochedOk
  rw [cachedEq] at epochOk
  have sum : run.next.toNat = state.slot.toNat + 1 := run.next_toNat
  -- The caching of the slot writes no flag, set, validator or slot.
  have cachedHolds : FlagsAttesting (writes.apply state) := holds
  obtain ⟨boundary, epochOk⟩ | ⟨notBoundary, same⟩ := epochIfLast_cases epochOk
  · have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
    -- The epoch moves the current flags to the previous epoch and unsets the current ones.
    have moved {j : Nat} {flags : ParticipationFlags} (nonzero : flags ≠ 0)
        (inside : j < run.epoched.validators.data.size) :=
      processEpoch_flags altair epochOk nonzero inside
    -- Under the ring window, the set that the transition writes is in another slot.
    have kept : getAttestingSet run.epoched pq (getCurrentEpoch state) =
        getAttestingSet (writes.apply state) pq (getCurrentEpoch state) :=
      processEpoch_getAttestingSet pq epochOk (by
        obtain ⟨lookahead, three⟩ := window
        show (getCurrentEpoch state).toNat % _ ≠ ((getCurrentEpoch state).toNat + _ + 1) % _
        rw [lookahead, three]
        simp only [UInt64.reduceToNat]
        omega)
    -- The new previous epoch is the epoch that ends.
    have previous : getPreviousEpoch run.result = getCurrentEpoch state := by
      apply UInt64.toNat_inj.mp
      rw [getPreviousEpoch_toNat, getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact (congrArg (· - 1) (nextSlot_epoch_of_boundary sum boundary)).trans
        (Nat.add_sub_cancel _ _)
    intro pq' j flags validator nonzero present
    have inside : j < run.epoched.validators.data.size :=
      (Array.getElem?_eq_some_iff.mp present).1
    refine ⟨fun found _ => ?_, fun found => absurd found (moved nonzero inside).2⟩
    obtain ⟨old, inside'⟩ := (moved nonzero inside).1 found
    have held := (cachedHolds pq j flags _ nonzero (Array.getElem?_eq_getElem inside')).2 old
    rw [isAttestingAtFork_pq pq] at held ⊢
    rw [previous]
    show j.toUInt64 ∈ getActiveValidatorIndices run.epoched (getCurrentEpoch state)
    unfold getActiveValidatorIndices at held ⊢
    rw [dite_eq_left pq] at held ⊢
    rwa [kept]
  · have current : getCurrentEpoch run.result = getCurrentEpoch state := by
      apply UInt64.toNat_inj.mp
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_inside sum notBoundary
    have previous : getPreviousEpoch run.result = getPreviousEpoch state := by
      simp only [getPreviousEpoch, current]
    rw [AdvanceSlotRun.result, same] at current previous ⊢
    intro pq' j flags validator nonzero present
    rw [current, previous]
    exact cachedHolds pq' j flags validator nonzero present

/-! ## Chains -/

/-- One step of a chain keeps the flags attesting.

At the slot that crosses to PQ, the epoch transition has just unset the current flags.

The fork epoch is after genesis, since the slot is the first of its epoch and is not genesis. -/
theorem ChainStep.flagsAttesting {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) (holds : FlagsAttesting forked.state)
    (window : RingWindow preset) :
    FlagsAttesting after.state := by
  cases step with
  | block _ _ _ computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    exact holds.of_processBlock blockRun.processedOk
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    by_cases pq : .pq ≤ forked.fork
    · -- From PQ no fork is scheduled, so the slot is the whole step.
      have notDue : upgradeDue config ⟨forked.fork, advanced⟩ = false := by
        obtain ⟨fork, _⟩ := forked
        cases fork <;> first
          | exact absurd pq (by dsimp only; decide)
          | simp [upgradeDue, Config.nextFork]
      rw [processUpgrades_of_not_due notDue] at upgraded
      cases upgraded
      exact holds.of_advanceSlot pq window advancedOk
    have early : forked.fork < .pq := Nat.lt_of_not_le pq
    obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
    have sum := run.next_toNat
    -- A due upgrade starts an epoch after genesis, whose current flags the slot unset.
    have dueFacts (due : upgradeDue config ⟨forked.fork, run.result⟩ = true) :
        QuietCurrent run.result ∧ 0 < (getCurrentEpoch run.result).toNat := by
      have boundary : run.next % preset.SLOTS_PER_EPOCH = 0 := by
        simpa [upgradeDue] using (Bool.and_eq_true_iff.mp due).1
      have epochs := nextSlot_epoch_of_boundary sum boundary
      have current : (getCurrentEpoch run.result).toNat =
          (getCurrentEpoch forked.state).toNat + 1 := by
        rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
        exact epochs
      refine ⟨advanceSlot_quietCurrent_of_lt advancedOk (by omega), by omega⟩
    -- Each due upgrade keeps the slot, and before PQ it keeps the current flags unset.
    --
    -- The upgrade to PQ starts the flags attesting.
    by_cases late : .pq ≤ after.fork
    swap
    · exact .of_lt_pq (Nat.lt_of_not_le late) _
    -- An upgrade ran, so one was due at the slot reached.
    have due : upgradeDue config ⟨forked.fork, run.result⟩ = true := by
      cases notDue : upgradeDue config ⟨forked.fork, run.result⟩
      · rw [processUpgrades_of_not_due notDue] at upgraded
        cases upgraded
        exact absurd late pq
      · rfl
    obtain ⟨quiet, started⟩ := dueFacts due
    -- The upgrades keep the slot and the current flags unset, and PQ starts at the current epoch.
    have quietAfter := QuietCurrent.of_processUpgrades quiet upgraded
    have slotAfter := processUpgrades_slot upgraded
    have forkEpoch := (processUpgrades_induction_due
      (property := fun f => .pq ≤ f.fork → f.state.forkVersions.epoch = getCurrentEpoch f.state)
      (forked := ⟨forked.fork, run.result⟩) ?_ (fun late' => absurd late' pq) upgraded) late
    · have current : getCurrentEpoch after.state = getCurrentEpoch run.result := by
        simp only [getCurrentEpoch, slotAfter]
      intro pq' j flags _ nonzero _
      refine ⟨fun _ guard => ?_, fun found => ?_⟩
      · -- The previous epoch comes before the fork epoch, which is after genesis.
        rw [forkEpoch, getPreviousEpoch, current] at guard
        have := UInt64.le_iff_toNat_le.mp guard
        rw [Uint64.toNat_saturatingSub, UInt64.toNat_one] at this
        omega
      · exact absurd (quietAfter.2 _ _ (Array.mem_of_getElem? found)) nonzero
    intro pre post preDue held stepOk postLate
    by_cases latePre : .pq ≤ pre.fork
    · exact absurd preDue (by
        obtain ⟨fork, _⟩ := pre
        cases fork <;> first | exact absurd latePre (by dsimp only; decide) |
          simp [upgradeDue, Config.nextFork])
    -- Only the upgrade from Heze reaches PQ.
    obtain ⟨fork, state⟩ := pre
    cases fork
    case hegota =>
      simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at stepOk
      obtain ⟨_, upgradedOk, rfl⟩ := stepOk
      obtain ⟨-, -, forkEpoch, slot⟩ := upgradeToPq_flagsFork upgradedOk
      simp only [getCurrentEpoch, slot] at forkEpoch ⊢
      exact forkEpoch
    all_goals first
      | exact absurd latePre (by dsimp only; decide)
      | (simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at stepOk
         obtain ⟨_, _, rfl⟩ := stepOk
         exact absurd postLate (by dsimp only; decide))
      | cases stepOk

/-- A run of steps of a chain keeps the flags attesting. -/
theorem flagsAttesting_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (holds : FlagsAttesting first.state) (window : RingWindow preset) :
    FlagsAttesting last.state := by
  induction steps with
  | refl => exact holds
  | tail _ step held => exact step.flagsAttesting held window

/-- A run of steps of a chain that starts before PQ keeps the flags attesting.

The flags attest vacuously at its start. -/
theorem flagsAttesting_of_chainSteps_of_lt_pq {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (early : first.fork < .pq) (window : RingWindow preset) : FlagsAttesting last.state :=
  flagsAttesting_of_chainSteps steps (.of_lt_pq early _) window

end EthLib.Consensus
