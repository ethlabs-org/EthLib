module

public import EthLib.Consensus.Proofs.Transition.Totality.FlagsActive
public import EthLib.Consensus.Proofs.Transition.AttestingKept
import EthLib.Consensus.Proofs.Transition.SetsKeptBlock
import EthLib.Consensus.Proofs.Transition.EligibilityAppended
public import EthLib.Consensus.Proofs.Transition.Totality.Quiet
public import EthLib.Consensus.Proofs.Transition.Chain

/-!
# Proofs: from PQ, participation flags are set only at attesting validators, along a chain

From PQ a validator attests at an epoch when it is in the attesting set of the epoch: the ring
reader `isAttestingValidator` returns `.ok true`.

Each step of a chain keeps every set flag at a validator that attests at the flag's epoch. The epoch
transition writes only the slot of `c + MIN_SEED_LOOKAHEAD + 1`, so it keeps who attests at the
epoch that ends when that slot is another (`MIN_SEED_LOOKAHEAD + 1 < ATTESTING_SET_EPOCHS`).

A previous flag counts only once the previous epoch is at or after the PQ fork epoch.

The flags carried over by the upgrade to PQ are from the epoch before it.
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
  ∀ (pq : .pq ≤ fork) (i : Nat) (flags : ParticipationFlags), flags ≠ 0 →
    i < state.validators.data.size →
    ((state.previousEpochParticipation (Nat.le_trans (by decide) pq)).data[i]? = some flags →
      state.forkVersions.epoch ≤ getPreviousEpoch state →
      isAttestingValidator state i.toUInt64 (getPreviousEpoch state) = .ok true) ∧
    ((state.currentEpochParticipation (Nat.le_trans (by decide) pq)).data[i]? = some flags →
      isAttestingValidator state i.toUInt64 (getCurrentEpoch state) = .ok true)

/-- Before PQ the flags attest vacuously. -/
theorem FlagsAttesting.of_lt_pq (before : fork < .pq) (state : BeaconState preset fork) :
    FlagsAttesting state :=
  fun pq => absurd pq (Nat.not_le_of_lt before)

/-- From PQ an attesting validator is active at the epoch, at its position in the registry, when
the members of each attesting set are active at its epoch. -/
private theorem isActiveAt_of_isAttestingValidator (pq : .pq ≤ fork) {i : Nat} {epoch : Epoch}
    (inRange : AttestingSetsInRange state) (active : AttestingSetsActive state) (fits : i < 2 ^ 64)
    (attesting : isAttestingValidator state i.toUInt64 epoch = .ok true) :
    isActiveAt state epoch i = true := by
  have index : i.toUInt64.toNat = i := by
    simpa using fits
  unfold isAttestingValidator getActiveValidatorIndicesChecked at attesting
  simp only [pq, ↓reduceDIte, bind, Except.bind] at attesting
  split at attesting
  · cases attesting
  · rename_i attestingSet held
    simp only [pure, Except.pure, Except.ok.injEq, List.contains_iff_mem] at attesting
    cases found : state.validators.data[i]? with
    | none =>
      have below := inRange pq epoch attestingSet held _ attesting
      rw [index] at below
      have inside := Array.getElem?_eq_none_iff.mp found
      omega
    | some validator =>
      have := active pq epoch attestingSet held _ attesting validator (by rwa [index])
      simp [isActiveAt, found, this]

/-- Each flag that counts sits at a validator active at the epoch of the flag. -/
theorem FlagsAttesting.flagsActive_at (holds : FlagsAttesting state) (pq : .pq ≤ fork)
    (indexable : state.RegistryIndexable) (inRange : AttestingSetsInRange state)
    (active : AttestingSetsActive state) {i : Nat}
    {flags : ParticipationFlags}
    (nonzero : flags ≠ 0) (inside : i < state.validators.data.size) :
    ((state.previousEpochParticipation (Nat.le_trans (by decide) pq)).data[i]? = some flags →
      state.forkVersions.epoch ≤ getPreviousEpoch state →
      isActiveAt state (getPreviousEpoch state) i = true) ∧
    ((state.currentEpochParticipation (Nat.le_trans (by decide) pq)).data[i]? = some flags →
      isActiveAt state (getCurrentEpoch state) i = true) :=
  have fits : i < 2 ^ 64 := Nat.lt_of_lt_of_le inside indexable
  ⟨fun found started => isActiveAt_of_isAttestingValidator pq inRange active fits
      ((holds pq i flags nonzero inside).1 found started),
    fun found => isActiveAt_of_isAttestingValidator pq inRange active fits
      ((holds pq i flags nonzero inside).2 found)⟩

/-! ## The upgrade to PQ -/

/-- The upgrade to PQ carries both lists of flags, and starts the fork at the current epoch. -/
private theorem upgradeToPq_flagsFork {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    (post.previousEpochParticipation (by decide)).data =
        (pre.previousEpochParticipation (by decide)).data ∧
      (post.currentEpochParticipation (by decide)).data =
        (pre.currentEpochParticipation (by decide)).data ∧
      post.forkVersions.epoch = getCurrentEpoch pre ∧ post.slot = pre.slot := by
  unfold upgradeToPq at ok
  rw [bind_ok_iff] at ok
  obtain ⟨validators, -, ok⟩ := ok
  rw [bind_ok_iff] at ok
  obtain ⟨records, -, ok⟩ := ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨_, -, _, -, rfl⟩ := ok
    exact ⟨rfl, rfl, rfl, rfl⟩
  · simp [liftSsz, Except.mapError, bind, Except.bind] at ok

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
  intro pq i flags nonzero _
  refine ⟨fun _ late => ?_, fun found => ?_⟩
  · -- The previous epoch comes before the fork epoch.
    rw [forkEpoch, getPreviousEpoch, epoch] at late
    have := UInt64.le_iff_toNat_le.mp late
    rw [Uint64.toNat_saturatingSub, UInt64.toNat_one] at this
    omega
  · rw [current] at found
    exact absurd (fresh _ (Array.mem_of_getElem? found)) nonzero

/-! ## Attesting depends on the ring -/

/-- From PQ, two states with the same ring and fork epoch agree on who attests at every epoch. -/
private theorem isAttestingValidator_congr {post : BeaconState preset fork} (pq : .pq ≤ fork)
    (sets : SetsKept state post) (index : ValidatorIndex) (epoch : Epoch) :
    isAttestingValidator post index epoch = isAttestingValidator state index epoch := by
  unfold isAttestingValidator getActiveValidatorIndicesChecked
  simp only [pq, ↓reduceDIte, sets.getAttestingSet_eq pq epoch]

/-- From PQ, an attester of an attestation attests at the epoch of its slot: the attesting indices
are cut from that epoch's attesting set. -/
private theorem isAttestingValidator_of_getAttestingIndices (pq : .pq ≤ fork)
    {attestation : Attestation preset fork} {attesters : List ValidatorIndex}
    (attestersOk : getAttestingIndices state attestation = .ok attesters)
    {attester : ValidatorIndex} (member : attester ∈ attesters) :
    isAttestingValidator state attester (computeEpochAtSlot preset attestation.data.slot) =
      .ok true := by
  have active := mem_getActiveValidatorIndices_of_getAttestingIndices attestersOk member
  unfold getAttestingIndices at attestersOk
  split at attestersOk
  · cases attestersOk
    simp at member
  · obtain ⟨⟨_, _⟩, shuffleOk, -⟩ := bind_ok_iff.mp attestersOk
    unfold isAttestingValidator
    rw [getActiveValidatorIndicesChecked_of_attesterShuffle shuffleOk]
    simp [bind, Except.bind, pure, Except.pure, active]

/-! ## Blocks -/

/-- Setting the flags of attesters changes only the positions of the attesters. -/
private theorem foldlM_addAttesterFlags_positions {total : Gwei} {earned : List UInt64}
    {attesters : List ValidatorIndex} {participation updated : EpochParticipation preset fork}
    {numerator numerator' : Gwei}
    (computed : attesters.foldlM (addAttesterFlags state total earned) (participation, numerator) =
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

/-- A step that keeps the registry, the slot and the ring.

It sets flags only at validators that attest at the epoch of the flag. -/
private def VoteStep (state after : BeaconState preset fork) : Prop :=
  after.validators = state.validators ∧ after.slot = state.slot ∧ SetsKept state after ∧
    ∀ pq : .pq ≤ fork, ∀ (j : Nat) (flags : ParticipationFlags), flags ≠ 0 →
      ((after.previousEpochParticipation (Nat.le_trans (by decide) pq)).data[j]? = some flags →
        (state.previousEpochParticipation (Nat.le_trans (by decide) pq)).data[j]? = some flags ∨
          isAttestingValidator state j.toUInt64 (getPreviousEpoch state) = .ok true) ∧
      ((after.currentEpochParticipation (Nat.le_trans (by decide) pq)).data[j]? = some flags →
        (state.currentEpochParticipation (Nat.le_trans (by decide) pq)).data[j]? = some flags ∨
          isAttestingValidator state j.toUInt64 (getCurrentEpoch state) = .ok true)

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
    · exact .inr (by rwa [isAttestingValidator_congr pq sets, previous] at fresh)
  · rcases (votes' pq j value nonzero).2 found with old | fresh
    · exact (votes pq j value nonzero).2 old
    · exact .inr (by rwa [isAttestingValidator_congr pq sets, current] at fresh)

/-- From PQ, an attestation sets flags only at its signers, who attest at its target epoch. -/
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
  -- Each signer is in a committee of the target epoch, so it attests at it.
  have attesting : ∀ attester ∈ attesters,
      isAttestingValidator state attester attestation.data.target.epoch = .ok true :=
    fun _ mem => by
      rw [slotEpoch]
      exact isAttestingValidator_of_getAttestingIndices pq attestersOk mem
  rw [kept.1, kept.2]
  simp only [BeaconState.putBalance]
  clear kept written set raisedOk
  generalize chosen : (attestation.data.target.epoch == getCurrentEpoch state) = same
    at fold
  -- The flags only change at the signers.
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

Its attestations set flags only at members of committees, who attest at the target epoch.

The block writes no record, and keeps activity up to the current epoch. -/
theorem FlagsAttesting.of_processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} (holds : FlagsAttesting state)
    (computed : processBlock config checks engine state block = .ok after) :
    FlagsAttesting after := by
  obtain ⟨input, proposersDone, voting, attested, started, proposersOk, slashingsOk, votesOk,
    tail⟩ := processBlock_folds computed
  -- Before the attestations: a block frame that keeps activity.
  have head : BlockFrame state voting :=
    (frame_operationsInput started).trans <|
      (foldlM_ok_rel BlockFrame BlockFrame.refl BlockFrame.trans
        (fun _ _ _ ok => frame_processProposerSlashing ok) proposersOk).trans <|
      foldlM_ok_rel BlockFrame BlockFrame.refl BlockFrame.trans
        (fun _ _ _ ok => frame_processAttesterSlashing ok) slashingsOk
  have votes : VoteStep voting attested :=
    foldlM_ok_rel VoteStep VoteStep.refl VoteStep.trans
      (fun _ _ _ ok => voteStep_processAttestation ok) votesOk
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
  -- The block keeps the ring and the fork epoch, so who attests is the same throughout.
  have sets : SetsKept state after := setsKept_processBlock computed
  have headSets : SetsKept state voting :=
    (setsKept_operationsInput started).trans <|
      (foldlM_ok_rel SetsKept SetsKept.refl (fun one two => one.trans two)
        (fun _ _ _ ok => setsKept_processProposerSlashing ok) proposersOk).trans <|
      foldlM_ok_rel SetsKept SetsKept.refl (fun one two => one.trans two)
        (fun _ _ _ ok => setsKept_processAttesterSlashing ok) slashingsOk
  have forkVersions : after.forkVersions = state.forkVersions :=
    (frame_processBlock computed).forkVersions
  intro pq j flags nonzero inside
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  -- From PQ a block appends no validator, so a flagged position was in the registry before.
  have before : j < state.validators.data.size := by
    rwa [← processBlock_validators_size pq computed]
  refine ⟨fun found late => ?_, fun found => ?_⟩
  · rw [previous, isAttestingValidator_congr pq sets]
    rw [forkVersions, previous] at late
    rcases (tail.flags altair j flags).1 found with found' | ⟨zero, -⟩
    · rcases (votes.2.2.2 pq j flags nonzero).1 found' with old | fresh
      · rcases (head.flags altair j flags).1 old with old' | ⟨zero, -⟩
        · exact (holds pq j flags nonzero before).1 old' late
        · exact absurd zero nonzero
      · rwa [headPrevious, isAttestingValidator_congr pq headSets] at fresh
    · exact absurd zero nonzero
  · rw [current, isAttestingValidator_congr pq sets]
    rcases (tail.flags altair j flags).2 found with found' | ⟨zero, -⟩
    · rcases (votes.2.2.2 pq j flags nonzero).2 found' with old | fresh
      · rcases (head.flags altair j flags).2 old with old' | ⟨zero, -⟩
        · exact (holds pq j flags nonzero before).2 old'
        · exact absurd zero nonzero
      · rwa [headCurrent, isAttestingValidator_congr pq headSets] at fresh
    · exact absurd zero nonzero


/-! ## Slots -/

/-- From PQ, one slot keeps the flags attesting.

At the end of an epoch the current flags move to the previous epoch.

They sit at validators that still attest at the epoch that ends, and the current flags start unset.
-/
theorem FlagsAttesting.of_advanceSlot (holds : FlagsAttesting state) (pq : .pq ≤ fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.ATTESTING_SET_EPOCHS.toNat)
    (computed : advanceSlot config checks state = .ok after) : FlagsAttesting after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochOk := run.epochedOk
  rw [cachedEq] at epochOk
  have sum : run.next.toNat = state.slot.toNat + 1 := run.next_toNat
  -- The caching of the slot writes no flag, validator, ring or slot.
  have cachedHolds : FlagsAttesting (writes.apply state) := holds
  obtain ⟨boundary, epochOk⟩ | ⟨notBoundary, same⟩ := epochIfLast_cases epochOk
  · have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
    -- The epoch moves the current flags to the previous epoch and unsets the current ones.
    have moved {j : Nat} {flags : ParticipationFlags} (nonzero : flags ≠ 0)
        (inside : j < run.epoched.validators.data.size) :=
      processEpoch_flags altair epochOk nonzero inside
    -- A validator attesting at the epoch that ends still attests at it.
    -- The update writes the slot of `c + MIN_SEED_LOOKAHEAD + 1`, which is not that of `c`.
    have attesting {index : ValidatorIndex}
        (held : isAttestingValidator (writes.apply state) index (getCurrentEpoch state) =
          .ok true) :
        isAttestingValidator run.epoched index (getCurrentEpoch state) = .ok true := by
      rw [processEpoch_attesting pq epochOk (by
        simp only [getCurrentEpoch] at *
        intro same
        have := Nat.sub_mod_eq_zero_of_mod_eq same.symm
        rw [show (getCurrentEpoch (writes.apply state)).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
            1 - (getCurrentEpoch (writes.apply state)).toNat =
            preset.MIN_SEED_LOOKAHEAD.toNat + 1 by omega,
          Nat.mod_eq_of_lt lookahead] at this
        omega)]
      exact held
    -- The new previous epoch is the epoch that ends.
    have previous : getPreviousEpoch run.result = getCurrentEpoch state := by
      apply UInt64.toNat_inj.mp
      rw [getPreviousEpoch_toNat, getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact (congrArg (· - 1) (nextSlot_epoch_of_boundary sum boundary)).trans
        (Nat.add_sub_cancel _ _)
    intro pq' j flags nonzero inside
    refine ⟨fun found _ => ?_, fun found => absurd found (moved nonzero inside).2⟩
    obtain ⟨old, inside'⟩ := (moved nonzero inside).1 found
    rw [previous]
    exact attesting ((cachedHolds pq j flags nonzero inside').2 old)
  · have current : getCurrentEpoch run.result = getCurrentEpoch state := by
      apply UInt64.toNat_inj.mp
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_inside sum notBoundary
    have previous : getPreviousEpoch run.result = getPreviousEpoch state := by
      simp only [getPreviousEpoch, current]
    rw [AdvanceSlotRun.result, same] at current previous ⊢
    intro pq' j flags nonzero inside
    rw [current, previous]
    exact cachedHolds pq' j flags nonzero inside

/-! ## Chains -/

/-- One step of a chain keeps the flags attesting.

At the slot that crosses to PQ, the epoch transition has just unset the current flags.

The fork epoch is after genesis, since the slot is the first of its epoch and is not genesis. -/
theorem ChainStep.flagsAttesting {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) (holds : FlagsAttesting forked.state)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.ATTESTING_SET_EPOCHS.toNat) :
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
      exact holds.of_advanceSlot pq lookahead advancedOk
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
      intro pq' j flags nonzero _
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
    (holds : FlagsAttesting first.state)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.ATTESTING_SET_EPOCHS.toNat) :
    FlagsAttesting last.state := by
  induction steps with
  | refl => exact holds
  | tail _ step held => exact step.flagsAttesting held lookahead

/-- A run of steps of a chain that starts before PQ keeps the flags attesting.

The flags attest vacuously at its start. -/
theorem flagsAttesting_of_chainSteps_of_lt_pq {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (early : first.fork < .pq)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 < preset.ATTESTING_SET_EPOCHS.toNat) :
    FlagsAttesting last.state :=
  flagsAttesting_of_chainSteps steps (.of_lt_pq early _) lookahead

end EthLib.Consensus
