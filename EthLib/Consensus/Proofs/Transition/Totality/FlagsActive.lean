module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.Totality.FlagWeight
public import EthLib.Consensus.Proofs.Transition.Totality.PendingBlock
public import EthLib.Consensus.Proofs.Transition.Totality.Quiet
public import EthLib.Consensus.Proofs.Transition.AttestingKept
public import EthLib.Consensus.Proofs.Transition.RunAttestingSets

/-!
# Proofs: participation flags are set only at active validators, along a chain

From Altair, a state records the participation flags of each validator in two epochs.

Each step of a chain keeps these flags set only at validators active at their epoch:

- An attestation sets flags only at members of a committee of its target epoch.
  - That epoch is the previous or the current one, and each member is active at it.
- A new validator gets no flag.
- At the end of an epoch the current flags move to the previous epoch, and new ones start unset.
- The upgrade to Altair sets flags only at the attesters of the pending attestations.

The upgrade needs their slots in the previous epoch, which well-formed pending attestations ensure.

Each step also keeps which validators are active in each epoch up to the current one.

That bounds the weight of the flags by the active balances of the two epochs.

## The upgrade to PQ

The upgrade to PQ keeps both flag arrays, and `upgradePqValidator` can still cap an exit.

It caps the exit of every unregistered validator at the upgrade epoch.

The merge of the consolidation entries before it sets an exit only at the upgrade epoch too.

So the upgrade keeps the flags only at active validators from a fresh start.

A fresh start has no current flag set, and an upgrade epoch after genesis.

A chain step reaches PQ only at the first slot of an epoch after genesis.

The epoch transition at that slot has just unset the current flags.

So `ChainStep.flagsActive` and `flagsActive_of_chainSteps` need no premise about the upgrade.

The partial result at an upgrade from an arbitrary state is retired.

It was `FlagsActive.of_upgradeNext_except`, with `FlagsActiveExcept` and `PqDeactivated`.

Its exception `PqExitCapped` is retired too, though the upgrade can still cap an exit.

Two slot results are retired with it: `FlagsActive.of_advanceSlot_except` and `_of_unflagged`.

So are `FlagsActive.except`, `FlagsActiveExcept.flagsActive`, `HandedOver` and `SlotExcepted`.

So are `SlotActivityKept` and `slotActivityKept_of_beforePq`.

Two controls show that each part of a fresh start is needed.

Each uses an unregistered validator with BLS credentials, active from genesis with no exit:

- With upgrade epoch 10 and a current flag at the validator, the upgrade sets its exit to 10.
  The validator is then inactive at the current epoch 10, where the flag is.
- With upgrade epoch 0 and a previous flag at the validator, the upgrade sets its exit to 0.
  The previous epoch is also 0, so the flag sits at an inactive validator.

Examples after `FlagsActive.of_upgradeToPq` check both on the validator in Lean.

The two whole states are source-level counterexamples, not checked in Lean.

Each also holds a registered proposer that stays active, so the upgrade has a proposer.

A validator with execution credentials instead stays active, so it separates neither part.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}
  {state after : BeaconState preset fork}

/-- Each validator with a flag set in an epoch is active at that epoch.

The epochs are the previous and the current one.

Before Altair a state has no flags, so it always holds. -/
def FlagsActive (state : BeaconState preset fork) : Prop :=
  ∀ altair : .altair ≤ fork, ∀ (j : Nat) (flags : ParticipationFlags) (validator : Validator),
    state.validators.data[j]? = some validator → flags ≠ 0 →
      ((state.previousEpochParticipation altair).data[j]? = some flags →
        isActiveValidator validator (getPreviousEpoch state)) ∧
      ((state.currentEpochParticipation altair).data[j]? = some flags →
        isActiveValidator validator (getCurrentEpoch state))

/-- A state with no flag set has its flags only at active validators. -/
theorem FlagsActive.of_unset
    (unset : ∀ altair : .altair ≤ fork,
      (∀ flags ∈ (state.previousEpochParticipation altair).data, flags = 0) ∧
        ∀ flags ∈ (state.currentEpochParticipation altair).data, flags = 0) :
    FlagsActive state := fun altair _ _ _ _ nonzero =>
  ⟨fun found => absurd ((unset altair).1 _ (Array.mem_of_getElem? found)) nonzero,
    fun found => absurd ((unset altair).2 _ (Array.mem_of_getElem? found)) nonzero⟩

/-! ## Frames of the flags -/

/-- A position active at an epoch holds a validator active at it. -/
private theorem isActiveValidator_of_isActiveAt {epoch : Epoch} {j : Nat} {validator : Validator}
    (present : state.validators.data[j]? = some validator)
    (active : isActiveAt state epoch j = true) : isActiveValidator validator epoch = true := by
  simpa [isActiveAt, present] using active

/-- A step after which each set flag was set at that position before, inside the registry. -/
private def FlagsFrame (state after : BeaconState preset fork) : Prop :=
  ∀ (altair : .altair ≤ fork) (j : Nat) (flags : ParticipationFlags), flags ≠ 0 →
    j < after.validators.data.size →
    ((after.previousEpochParticipation altair).data[j]? = some flags →
      (state.previousEpochParticipation altair).data[j]? = some flags ∧
        j < state.validators.data.size) ∧
    ((after.currentEpochParticipation altair).data[j]? = some flags →
      (state.currentEpochParticipation altair).data[j]? = some flags ∧
        j < state.validators.data.size)

/-- Every state is a frame of the flags to itself. -/
private theorem FlagsFrame.refl (state : BeaconState preset fork) : FlagsFrame state state :=
  fun _ _ _ _ inside => ⟨fun found => ⟨found, inside⟩, fun found => ⟨found, inside⟩⟩

/-- Two frames of the flags in a row are one. -/
private theorem FlagsFrame.trans {first second third : BeaconState preset fork}
    (one : FlagsFrame first second) (two : FlagsFrame second third) : FlagsFrame first third :=
  fun altair j flags nonzero inside =>
    ⟨fun found =>
      let ⟨middle, inside'⟩ := (two altair j flags nonzero inside).1 found
      (one altair j flags nonzero inside').1 middle,
    fun found =>
      let ⟨middle, inside'⟩ := (two altair j flags nonzero inside).2 found
      (one altair j flags nonzero inside').2 middle⟩

/-- A step that keeps each flag or zeroes it, and does not grow the registry, is a frame. -/
private theorem FlagsFrame.of_kept (flags : FlagsKeptOrZero state after)
    (le : after.validators.data.size ≤ state.validators.data.size) : FlagsFrame state after :=
  fun altair j value nonzero inside =>
    ⟨fun found => ⟨((flags altair j value).1 found).resolve_right (nonzero ∘ And.left), by omega⟩,
      fun found => ⟨((flags altair j value).2 found).resolve_right (nonzero ∘ And.left), by omega⟩⟩

/-- A step that keeps each flag or zeroes it, and keeps the sizes, is a frame of the flags. -/
private theorem FlagsFrame.of_sizes (flags : FlagsKeptOrZero state after)
    (sizes : SameSizes state after) : FlagsFrame state after :=
  .of_kept flags (Nat.le_of_eq sizes.1)

/-- A block frame that keeps the registry is a frame of the flags. -/
private theorem FlagsFrame.keep (frame : BlockFrame state after)
    (validators : after.validators = state.validators) : FlagsFrame state after :=
  .of_kept frame.flags (Nat.le_of_eq (by rw [validators]))

/-- A new validator gets no flag, and keeps the flags at the other positions. -/
private theorem flagsFrame_addValidatorToRegistry {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount = .ok after) :
    FlagsFrame state after := by
  have pushed := addValidatorToRegistry_validators_eq_push computed
  intro altair j flags nonzero inside
  rw [pushed, Array.size_push] at inside
  unfold addValidatorToRegistry at computed
  simp only [altair, ↓reduceDIte, addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff,
    pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨index, indexOk, _, _, _, _, previous, previousOk, current, currentOk, _, _, rfl⟩ :=
    computed
  have atEnd := (getIndexForNewValidator_ok_iff.mp indexOk).2
  refine ⟨fun found => ?_, fun found => ?_⟩
  · rw [show _ = _ from setOrAppendList_getElem? previousOk j] at found
    split at found
    · exact absurd (Option.some.inj found).symm nonzero
    · exact ⟨found, by omega⟩
  · rw [show _ = _ from setOrAppendList_getElem? currentOk j] at found
    split at found
    · exact absurd (Option.some.inj found).symm nonzero
    · exact ⟨found, by omega⟩

/-- The frame of the flags meets the frame laws of the steps of an epoch. -/
private theorem flagsFrameLaws : EpochFrameLaws (@FlagsFrame preset fork) where
  refl := FlagsFrame.refl
  trans := FlagsFrame.trans
  setValidatorAt := fun set found key flag le whole =>
    .of_sizes (mutatorEpochFrameLaws.setValidatorAt set found key flag le whole).flags
      (sameSizes_setValidatorAt set)
  increaseBalance := fun ok =>
    .of_sizes (frame_increaseBalance ok).flags (sameSizes_increaseBalance ok)
  decreaseBalance := fun ok =>
    .of_sizes (frame_decreaseBalance ok).flags (sameSizes_decreaseBalance ok)
  initiateValidatorExit := fun ok =>
    .of_sizes (frame_initiateValidatorExit ok).flags (sameSizes_initiateValidatorExit ok)
  addValidatorToRegistry := fun ok _ => flagsFrame_addValidatorToRegistry ok
  eth1DataVotes _ _ := .refl _
  inactivityScores _ _ := .refl _
  slashings _ _ := .refl _
  randaoMixes _ _ := .refl _
  historicalRoots _ _ := .refl _
  historicalSummaries _ _ := .refl _
  participationRecords _ := .refl _
  pendingDeposits _ _ _ := .refl _
  pendingConsolidations _ _ := .refl _
  syncCommittees _ _ _ := .refl _
  proposerLookahead _ _ := .refl _
  ptcWindow _ _ := .refl _
  -- From PQ these steps write neither the registry nor the flags.
  preregistrationExpiry _ _ := .refl _
  bookConsolidation _ _ _ _ _ _ _ _ _ := .refl _
  -- From PQ, the attester record writes touch only the attester records.
  coreEntryBalance _ _ := .refl _
  attestingSets _ _ := .refl _
  registerDepositIdentity _ _ _ _ _ _ _ := .refl _

/-! ## Attestations -/

/-- From PQ, every member of the attesting set of an epoch is active at it, at its position. -/
private def SetsActiveAt (state : BeaconState preset fork) (epoch : Epoch) : Prop :=
  ∀ (pq : .pq ≤ fork) (attestingSet : AttestingSet preset),
    getAttestingSet state pq epoch = .ok attestingSet →
      ∀ index ∈ attestingSet.members, isActiveAt state epoch index.toNat = true

/-- Attesting sets in range and active are active at every epoch, at their positions. -/
private theorem SetsActiveAt.of_active (inRange : AttestingSetsInRange state)
    (active : AttestingSetsActive state) (epoch : Epoch) : SetsActiveAt state epoch :=
  fun pq attestingSet read index member => by
    have inside := inRange pq epoch attestingSet read index member
    exact isActiveAt_eq_true_iff.mpr ⟨_, Array.getElem?_eq_getElem inside,
      active pq epoch attestingSet read index member _ (Array.getElem?_eq_getElem inside)⟩

/-- Two states with the same set reads and the same activity at an epoch agree on it. -/
private theorem SetsActiveAt.of_kept {epoch : Epoch} (holds : SetsActiveAt state epoch)
    (sets : SetsKept state after)
    (active : ∀ j, isActiveAt after epoch j = isActiveAt state epoch j) :
    SetsActiveAt after epoch := fun pq attestingSet read index member => by
  rw [sets.getAttestingSet_eq] at read
  rw [active]
  exact holds pq attestingSet read index member

/-- Each member of a committee is active at the epoch of its slot, at its own position.

From PQ the committee is cut from the attesting set of that epoch, whose members must be active. -/
private theorem isActiveAt_of_getBeaconCommittee {slot : Slot} {index : CommitteeIndex}
    {committee : Array ValidatorIndex}
    (setsActive : SetsActiveAt state (computeEpochAtSlot preset slot))
    (computed : getBeaconCommittee state slot index = .ok committee)
    {member : ValidatorIndex} (mem : member ∈ committee) :
    isActiveAt state (computeEpochAtSlot preset slot) member.toNat = true := by
  have listed := mem_getActiveValidatorIndices_of_getBeaconCommittee computed mem
  by_cases pq : Fork.pq ≤ fork
  · obtain ⟨attestingSet, read, inSet⟩ := (mem_getActiveValidatorIndices_pq pq).mp listed
    exact setsActive pq attestingSet read member inSet
  · have before := Nat.lt_of_not_le pq
    obtain ⟨_, _, shuffleOk⟩ := attesterShuffle_ok_of_getBeaconCommittee computed
    simp only [attesterShuffle, bind_ok_iff] at shuffleOk
    obtain ⟨_, _, indices, indicesOk, _⟩ := shuffleOk
    rw [← getActiveValidatorIndicesChecked_ok indicesOk] at listed
    obtain ⟨validator, present, active⟩ :=
      (mem_iff_of_getActiveValidatorIndicesChecked_ok (AttestingSetsInRange.of_lt before state)
        indicesOk).mp listed
    exact isActiveAt_eq_true_iff.mpr ⟨validator, present,
      isActiveValidator_of_isAttestingAtFork (fun pq => absurd pq (Nat.not_le_of_lt before))
        present active⟩

/-- Setting the flags of attesters changes only the positions of the attesters. -/
private theorem foldlM_addAttesterFlags_positions {total : Gwei} {earned : List UInt64}
    {target : Epoch} {attesters : List ValidatorIndex}
    {participation updated : EpochParticipation preset fork}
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

/-- Each signer of an attestation is active at the epoch of its slot, at its own position.

From PQ each member of an attesting set must be a registry position, active at the set's epoch. -/
theorem isActiveAt_of_getAttestingIndices {attestation : Attestation preset fork}
    {attesters : List ValidatorIndex} (inRange : AttestingSetsInRange state)
    (active : AttestingSetsActive state)
    (computed : getAttestingIndices state attestation = .ok attesters)
    {attester : ValidatorIndex} (mem : attester ∈ attesters) :
    isActiveAt state (computeEpochAtSlot preset attestation.data.slot) attester.toNat = true := by
  obtain ⟨_, _, -, committeeOk, inCommittee⟩ :=
    exists_mem_getBeaconCommittee_of_getAttestingIndices computed mem
  exact isActiveAt_of_getBeaconCommittee (.of_active inRange active _) committeeOk inCommittee

/-- A step that keeps the registry and the slot, and sets flags only at active positions. -/
private def VoteStep (state after : BeaconState preset fork) : Prop :=
  after.validators = state.validators ∧ after.slot = state.slot ∧
    ∀ (altair : .altair ≤ fork) (j : Nat) (flags : ParticipationFlags), flags ≠ 0 →
      ((after.previousEpochParticipation altair).data[j]? = some flags →
        (state.previousEpochParticipation altair).data[j]? = some flags ∨
          isActiveAt state (getPreviousEpoch state) j = true) ∧
      ((after.currentEpochParticipation altair).data[j]? = some flags →
        (state.currentEpochParticipation altair).data[j]? = some flags ∨
          isActiveAt state (getCurrentEpoch state) j = true)

/-- Every state is a step of votes to itself. -/
private theorem VoteStep.refl (state : BeaconState preset fork) : VoteStep state state :=
  ⟨rfl, rfl, fun _ _ _ _ => ⟨.inl, .inl⟩⟩

/-- Two steps of votes in a row are one. -/
private theorem VoteStep.trans {first second third : BeaconState preset fork}
    (one : VoteStep first second) (two : VoteStep second third) : VoteStep first third := by
  obtain ⟨validators, slot, flags⟩ := one
  obtain ⟨validators', slot', flags'⟩ := two
  have active (epoch : Epoch) (j : Nat) : isActiveAt second epoch j = isActiveAt first epoch j := by
    simp only [isActiveAt, validators]
  have current : getCurrentEpoch second = getCurrentEpoch first := by
    simp only [getCurrentEpoch, slot]
  have previous : getPreviousEpoch second = getPreviousEpoch first := by
    simp only [getPreviousEpoch, current]
  refine ⟨validators'.trans validators, slot'.trans slot, fun altair j value nonzero =>
    ⟨fun found => ?_, fun found => ?_⟩⟩
  · rcases (flags' altair j value nonzero).1 found with old | fresh
    · exact (flags altair j value nonzero).1 old
    · exact .inr (by rwa [active, previous] at fresh)
  · rcases (flags' altair j value nonzero).2 found with old | fresh
    · exact (flags altair j value nonzero).2 old
    · exact .inr (by rwa [active, current] at fresh)

/-- An attestation sets flags only at its signers, who are active at its target epoch. -/
private theorem voteStep_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (setsActive : ∀ epoch ≤ getCurrentEpoch state, SetsActiveAt state epoch)
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    VoteStep state after := by
  refine ⟨(processAttestation_registry computed).1, (frame_processAttestation computed).slot,
    fun altair j value nonzero => ?_⟩
  rw [processAttestation_of_altair altair] at computed
  obtain ⟨⟨recent, slotEpoch, -⟩, _, _, _, attesters, updated, _, _, raised, -, -, -, -,
    attestersOk, fold, -, raisedOk, written⟩ := processAttestationAltair_reads computed
  have kept : after.previousEpochParticipation altair = raised.previousEpochParticipation altair ∧
      after.currentEpochParticipation altair = raised.currentEpochParticipation altair := by
    rw [written]
    exact ⟨rfl, rfl⟩
  obtain ⟨_, set⟩ := increaseBalance_ok raisedOk
  obtain ⟨_, rfl⟩ := setBalance_ok set
  have active : ∀ attester ∈ attesters,
      isActiveAt state attestation.data.target.epoch attester.toNat = true := fun _ mem => by
    -- The target is the previous or the current epoch, the epoch of the slot.
    have atMost : attestation.data.target.epoch ≤ getCurrentEpoch state := by
      rcases recent with same | same <;> rw [same]
      · exact getPreviousEpoch_le state
      · exact UInt64.le_refl _
    rw [slotEpoch] at atMost ⊢
    obtain ⟨_, _, -, committeeOk, inCommittee⟩ :=
      exists_mem_getBeaconCommittee_of_getAttestingIndices attestersOk mem
    exact isActiveAt_of_getBeaconCommittee (setsActive _ atMost) committeeOk inCommittee
  have positions := foldlM_addAttesterFlags_positions fold j value
  rw [kept.1, kept.2]
  simp only [BeaconState.putBalance]
  clear kept written set raisedOk
  generalize chosen : (attestation.data.target.epoch == getCurrentEpoch state) = same
    at fold positions
  cases same
  · have previous : attestation.data.target.epoch = getPreviousEpoch state :=
      recent.resolve_right fun same => by simp [same] at chosen
    refine ⟨fun found => ?_, fun found => .inl found⟩
    rcases positions found with old | ⟨attester, mem, rfl⟩
    · exact .inl (by simpa using old)
    · exact .inr (previous ▸ active attester mem)
  · have current : attestation.data.target.epoch = getCurrentEpoch state := by
      simpa using chosen
    refine ⟨fun found => .inl found, fun found => ?_⟩
    rcases positions found with old | ⟨attester, mem, rfl⟩
    · exact .inl (by simpa using old)
    · exact .inr (current ▸ active attester mem)

/-! ## Activity at the epochs of the flags -/

/-- A set flag of the previous epoch, inside the registry, marks a position active at that epoch. -/
private theorem FlagsActive.previous_at (holds : FlagsActive state) {altair : .altair ≤ fork}
    {j : Nat} {flags : ParticipationFlags}
    (found : (state.previousEpochParticipation altair).data[j]? = some flags)
    (nonzero : flags ≠ 0) (inside : j < state.validators.data.size) :
    isActiveAt state (getPreviousEpoch state) j = true := by
  have present := Array.getElem?_eq_getElem inside
  simpa [isActiveAt, present] using (holds altair j flags _ present nonzero).1 found

/-- A set flag of the current epoch, inside the registry, marks a position active at that epoch. -/
private theorem FlagsActive.current_at (holds : FlagsActive state) {altair : .altair ≤ fork}
    {j : Nat} {flags : ParticipationFlags}
    (found : (state.currentEpochParticipation altair).data[j]? = some flags)
    (nonzero : flags ≠ 0) (inside : j < state.validators.data.size) :
    isActiveAt state (getCurrentEpoch state) j = true := by
  have present := Array.getElem?_eq_getElem inside
  simpa [isActiveAt, present] using (holds altair j flags _ present nonzero).2 found

/-- A position active at an epoch up to the current one stays active at it after a kept step. -/
private theorem isActiveValidator_of_activeKept {post : Fork} {other : BeaconState preset post}
    (kept : ActiveKept (activityFixedEpoch state) state other) {epoch : Epoch}
    (le : epoch ≤ getCurrentEpoch state) {j : Nat} (active : isActiveAt state epoch j = true)
    {validator : Validator} (present : other.validators.data[j]? = some validator) :
    isActiveValidator validator epoch = true := by
  have same := kept epoch (UInt64.le_trans le (getCurrentEpoch_le_activityFixedEpoch state)) j
  rw [← same] at active
  simpa [isActiveAt, present] using active

/-! ## Slots -/

/-- From Altair, an epoch moves the current flags to the previous epoch and unsets the current. -/
theorem processEpoch_flags (altair : .altair ≤ fork)
    (computed : processEpoch config checks state = .ok after) {j : Nat}
    {flags : ParticipationFlags} (nonzero : flags ≠ 0) (inside : j < after.validators.data.size) :
    ((after.previousEpochParticipation altair).data[j]? = some flags →
      (state.currentEpochParticipation altair).data[j]? = some flags ∧
        j < state.validators.data.size) ∧
    (after.currentEpochParticipation altair).data[j]? ≠ some flags := by
  rw [processEpoch_of_altair altair] at computed
  obtain ⟨justified, rooted, justifiedOk, head, tail⟩ :=
    flagsFrameLaws.processEpochAltair_rotationSplit (fun _ ok => by
      rw [processBuilderPendingPayments_eq ok]
      exact FlagsFrame.refl _) computed
  have keeps := processJustificationAndFinalization_keeps justifiedOk
  have first : FlagsFrame state justified :=
    .of_sizes (FlagsKeptOrZero.of_eq keeps.2.2.2.2.2.2.2.2.1 keeps.2.2.2.2.2.2.2.2.2)
      (sameSizes_processJustificationAndFinalization justifiedOk)
  refine ⟨fun found => ?_, fun found => ?_⟩
  · obtain ⟨rotated, inside'⟩ := (tail altair j flags nonzero inside).1 found
    rw [processParticipationFlagUpdates_previous] at rotated
    obtain ⟨rooted', inside''⟩ := (head altair j flags nonzero inside').2 rotated
    exact (first altair j flags nonzero inside'').2 rooted'
  · obtain ⟨rotated, -⟩ := (tail altair j flags nonzero inside).2 found
    rw [processParticipationFlagUpdates_current, Array.getElem?_replicate] at rotated
    split at rotated
    · exact nonzero (Option.some.inj rotated).symm
    · cases rotated

/-! ## Blocks -/

/-- From PQ an exit request by an XMSS key is a frame of the flags. -/
private theorem flagsFrame_processVoluntaryExitRequest {pq : .pq ≤ fork}
    {request : VoluntaryExitRequest}
    (computed : processVoluntaryExitRequest config state pq request = .ok after) :
    FlagsFrame state after := by
  rcases processVoluntaryExitRequest_cases computed with rfl | ⟨_, exit⟩
  · exact .refl _
  · exact .of_sizes (frame_initiateValidatorExit exit).flags (sameSizes_initiateValidatorExit exit)

/-- A block frame that keeps the registry keeps the slot and activity. -/
private theorem activeStep_keep {state after : BeaconState preset fork}
    (frame : BlockFrame state after) (validators : after.validators = state.validators) :
    ActiveStep state after :=
  ActiveStep.of_validators (congrArg (·.data) validators) frame.slot

/-- The steps of a block before its operations are a frame of the flags. -/
private theorem flagsFrame_operationsInput {block : BeaconBlock preset fork}
    {input : BeaconState preset fork}
    (started : OperationsInput config checks engine state block input) :
    FlagsFrame state input :=
  started.step_of FlagsFrame FlagsFrame.refl FlagsFrame.trans
    (fun _ ok => processParentExecutionPayload_step_of FlagsFrame FlagsFrame.refl
      FlagsFrame.trans FlagsFrame.keep (flagsFrameLaws.processWithdrawalRequest FlagsFrame.keep)
      (flagsFrameLaws.processConsolidationRequest FlagsFrame.keep)
      flagsFrame_processVoluntaryExitRequest ok)
    (fun ok => .of_sizes (frame_processBlockHeader ok).flags (sameSizes_processBlockHeader ok))
    (fun _ ok => processBlockExecution_step_of FlagsFrame FlagsFrame.refl FlagsFrame.trans
      FlagsFrame.keep (flagsFrameLaws.processWithdrawals FlagsFrame.keep) ok)
    (fun ok => .of_sizes (frame_processRandao ok).flags (sameSizes_processRandao ok))
    (fun _ ok => .of_sizes (frame_processEth1Data ok).flags (sameSizes_processEth1Data ok))

/-- The steps of a block before its operations keep the slot and activity. -/
theorem activeStep_operationsInput {block : BeaconBlock preset fork}
    {input : BeaconState preset fork}
    (started : OperationsInput config checks engine state block input) :
    ActiveStep state input :=
  started.step_of ActiveStep ActiveStep.refl ActiveStep.trans
    (fun _ ok => processParentExecutionPayload_step_of ActiveStep ActiveStep.refl
      ActiveStep.trans activeStep_keep activeStep_processWithdrawalRequest
      activeStep_processConsolidationRequest activeStep_processVoluntaryExitRequest ok)
    activeStep_processBlockHeader (fun _ ok => activeStep_processBlockExecution ok)
    activeStep_processRandao (fun _ ok => activeStep_processEth1Data ok)

/-- Flags set only at active validators keep their weight within the active balances. -/
theorem FlagsWithinActive.of_flagsActive (holds : FlagsActive state) :
    FlagsWithinActive config state :=
  FlagsWithinActive.of_active
    (fun altair j flags found nonzero validator present =>
      (holds altair j flags validator present nonzero).1 found)
    (fun altair j flags found nonzero validator present =>
      (holds altair j flags validator present nonzero).2 found)

/-! ## Slots -/

/-- One slot keeps the flags set only at active validators, at every fork.

At the end of an epoch the current flags become the previous ones, and the current ones start unset.

The validators active at the epoch that ends stay active at it.

A slot that does not end an epoch keeps every flag and every validator. -/
theorem FlagsActive.of_advanceSlot (holds : FlagsActive state)
    (computed : advanceSlot config checks state = .ok after) : FlagsActive after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochOk := run.epochedOk
  rw [cachedEq] at epochOk
  intro altair j flags validator present nonzero
  have inside : j < run.epoched.validators.data.size := (Array.getElem?_eq_some_iff.mp present).1
  obtain ⟨boundary, epochOk⟩ | ⟨notBoundary, same⟩ := epochIfLast_cases epochOk
  · -- The new previous epoch is the epoch that ends.
    have previous : getPreviousEpoch run.result = getCurrentEpoch state := by
      apply UInt64.toNat_inj.mp
      rw [getPreviousEpoch_toNat, getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact (congrArg (· - 1) (nextSlot_epoch_of_boundary run.next_toNat boundary)).trans
        (Nat.add_sub_cancel _ _)
    obtain ⟨moved, unset⟩ := processEpoch_flags altair epochOk nonzero inside
    refine ⟨fun found => ?_, fun found => absurd found unset⟩
    obtain ⟨old, inside'⟩ := moved found
    have active := holds.current_at (state := writes.apply state) old nonzero inside'
    -- The epoch keeps activity at the epoch that ends.
    have kept := activeKept_processEpoch epochOk
    rw [previous]
    exact isActiveValidator_of_activeKept kept (UInt64.le_refl _) active present
  · rw [AdvanceSlotRun.result, same] at present ⊢
    have epoch : computeEpochAtSlot preset run.next = computeEpochAtSlot preset state.slot := by
      unfold computeEpochAtSlot
      rw [← UInt64.toNat_inj, UInt64.toNat_div, UInt64.toNat_div]
      exact nextSlot_epoch_of_inside run.next_toNat notBoundary
    have := holds altair j flags validator present nonzero
    simp only [getPreviousEpoch, getCurrentEpoch] at this ⊢
    rw [epoch]
    exact this

/-- A block keeps the flags set only at active validators.

Its attestations set flags only at members of a committee of the previous or the current epoch.

From PQ each member of an attesting set must be a registry position, active at the set's epoch. -/
theorem FlagsActive.of_processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} (holds : FlagsActive state)
    (inRange : AttestingSetsInRange state) (active : AttestingSetsActive state)
    (computed : processBlock config checks engine state block = .ok after) : FlagsActive after := by
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput computed
  obtain ⟨proposersDone, slashingsDone, attested, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds_of FlagsFrame FlagsFrame.refl FlagsFrame.trans
      (flagsFrameLaws.processDeposit FlagsFrame.keep) flagsFrameLaws.processVoluntaryExit
      flagsFrameLaws.processBlsToExecutionChange
      (flagsFrameLaws.processExecutionRequests FlagsFrame.keep) operated
  -- Before the attestations: a frame of the flags that keeps activity.
  have headFrame : FlagsFrame state slashingsDone :=
    (flagsFrame_operationsInput started).trans <|
      (flagsFrameLaws.foldlM (fun _ _ _ ok => .of_sizes (frame_processProposerSlashing ok).flags
        (sameSizes_processProposerSlashing ok)) proposersOk).trans <|
      flagsFrameLaws.foldlM (fun _ _ _ ok => .of_sizes (frame_processAttesterSlashing ok).flags
        (sameSizes_processAttesterSlashing ok)) slashingsOk
  have headActive : ActiveStep state slashingsDone :=
    (activeStep_operationsInput started).trans <|
      (foldlM_ok_rel ActiveStep ActiveStep.refl ActiveStep.trans
        (fun _ _ _ ok => activeStep_processProposerSlashing ok) proposersOk).trans <|
      foldlM_ok_rel ActiveStep ActiveStep.refl ActiveStep.trans
        (fun _ _ _ ok => activeStep_processAttesterSlashing ok) slashingsOk
  -- The steps before the attestations keep every set read.
  have headSets : SetsKept state slashingsDone :=
    (setsKept_operationsInput started).trans <|
      (foldlM_ok_invariant (SetsKept input)
        (fun _ _ _ before ok => before.trans (setsKept_processProposerSlashing ok))
        (SetsKept.refl _) proposersOk).trans <|
      foldlM_ok_invariant (SetsKept proposersDone)
        (fun _ _ _ before ok => before.trans (setsKept_processAttesterSlashing ok))
        (SetsKept.refl _) slashingsOk
  have headCurrent' : getCurrentEpoch slashingsDone = getCurrentEpoch state := by
    simp only [getCurrentEpoch, headActive.1]
  -- So the members of the sets of each epoch up to the current one are active there.
  have headSetsActive : ∀ epoch ≤ getCurrentEpoch slashingsDone,
      SetsActiveAt slashingsDone epoch := fun epoch atMost =>
    (SetsActiveAt.of_active inRange active epoch).of_kept headSets fun j =>
      headActive.2 epoch (UInt64.le_trans (headCurrent' ▸ atMost)
        (getCurrentEpoch_le_activityFixedEpoch state)) j
  -- The attestations set flags only at active positions, and keep the sets and the registry.
  have votes : VoteStep slashingsDone attested :=
    (foldlM_ok_invariant (fun t => VoteStep slashingsDone t ∧ SetsKept slashingsDone t)
      (fun t _ _ ⟨step, kept⟩ ok => by
        have current : getCurrentEpoch t = getCurrentEpoch slashingsDone := by
          simp only [getCurrentEpoch, step.2.1]
        refine ⟨step.trans (voteStep_processAttestation (fun epoch atMost =>
          (headSetsActive epoch (current ▸ atMost)).of_kept kept fun j => by
            simp only [isActiveAt, step.1]) ok),
          kept.trans (setsKept_processAttestation ok)⟩)
      ⟨VoteStep.refl _, SetsKept.refl _⟩ attestedOk).1
  -- After them: a frame of the flags.
  have tailFrame : FlagsFrame attested after := rest.trans <| by
    split at synced
    · exact flagsFrameLaws.processSyncAggregate synced
    · cases synced
      exact FlagsFrame.refl _
  have kept := activeKept_processBlock computed
  have slot := (frame_processBlock computed).slot
  have current : getCurrentEpoch after = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  have previous : getPreviousEpoch after = getPreviousEpoch state := by
    simp only [getPreviousEpoch, current]
  have headCurrent : getCurrentEpoch slashingsDone = getCurrentEpoch state := by
    simp only [getCurrentEpoch, headActive.1]
  have headPrevious : getPreviousEpoch slashingsDone = getPreviousEpoch state := by
    simp only [getPreviousEpoch, headCurrent]
  have headKept (epoch : Epoch) (le : epoch ≤ getCurrentEpoch state) (j : Nat) :
      isActiveAt slashingsDone epoch j = isActiveAt state epoch j :=
    headActive.2 epoch (UInt64.le_trans le (getCurrentEpoch_le_activityFixedEpoch state)) j
  have sizes : attested.validators.data.size = slashingsDone.validators.data.size := by
    rw [votes.1]
  intro altair j flags validator present nonzero
  have inside : j < after.validators.data.size := (Array.getElem?_eq_some_iff.mp present).1
  refine ⟨fun found => ?_, fun found => ?_⟩
  · rw [previous]
    refine isActiveValidator_of_activeKept kept (getPreviousEpoch_le state) ?_ present
    obtain ⟨found', inside'⟩ := (tailFrame altair j flags nonzero inside).1 found
    rcases (votes.2.2 altair j flags nonzero).1 found' with old | fresh
    · obtain ⟨old', inside''⟩ := (headFrame altair j flags nonzero (sizes ▸ inside')).1 old
      exact holds.previous_at old' nonzero inside''
    · rwa [headPrevious, headKept _ (getPreviousEpoch_le state)] at fresh
  · rw [current]
    refine isActiveValidator_of_activeKept kept (UInt64.le_refl _) ?_ present
    obtain ⟨found', inside'⟩ := (tailFrame altair j flags nonzero inside).2 found
    rcases (votes.2.2 altair j flags nonzero).2 found' with old | fresh
    · obtain ⟨old', inside''⟩ := (headFrame altair j flags nonzero (sizes ▸ inside')).2 old
      exact holds.current_at old' nonzero inside''
    · rwa [headCurrent, headKept _ (UInt64.le_refl _)] at fresh

/-! ## Upgrades -/

/-- Equal lists keep each flag. -/
private theorem kept_of_eq {xs ys : Array ParticipationFlags} (same : ys = xs) :
    ∀ (i : Nat) flags, ys[i]? = some flags → xs[i]? = some flags ∨ flags = 0 :=
  fun _ _ found => .inl (same ▸ found)

/-- An upgrade that keeps the slot, activity, and each flag or a zero keeps the flags active. -/
private theorem FlagsActive.of_upgrade {post : Fork} {other : BeaconState preset post}
    (holds : FlagsActive state) (altair : .altair ≤ fork)
    (kept : ActiveKept (activityFixedEpoch state) state other) (slot : other.slot = state.slot)
    (le : other.validators.data.size ≤ state.validators.data.size)
    (previous : ∀ altair' : .altair ≤ post, ∀ (i : Nat) flags,
      (other.previousEpochParticipation altair').data[i]? = some flags →
        (state.previousEpochParticipation altair).data[i]? = some flags ∨ flags = 0)
    (current : ∀ altair' : .altair ≤ post, ∀ (i : Nat) flags,
      (other.currentEpochParticipation altair').data[i]? = some flags →
        (state.currentEpochParticipation altair).data[i]? = some flags ∨ flags = 0) :
    FlagsActive other := by
  have currentEq : getCurrentEpoch other = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  have previousEq : getPreviousEpoch other = getPreviousEpoch state := by
    simp only [getPreviousEpoch, currentEq]
  intro altair' j flags validator present nonzero
  have inside : j < state.validators.data.size :=
    Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp present).1 le
  refine ⟨fun found => ?_, fun found => ?_⟩
  · rw [previousEq]
    exact isActiveValidator_of_activeKept kept (getPreviousEpoch_le state)
      (holds.previous_at ((previous altair' j flags found).resolve_right nonzero) nonzero inside)
      present
  · rw [currentEq]
    exact isActiveValidator_of_activeKept kept (UInt64.le_refl _)
      (holds.current_at ((current altair' j flags found).resolve_right nonzero) nonzero inside)
      present

/-- Each signer of a pending attestation is active at the epoch of its slot, at its position. -/
private theorem isActiveAt_of_getPendingAttestingIndices {attestation : PendingAttestation preset}
    {attesters : List ValidatorIndex}
    (setsActive : SetsActiveAt state (computeEpochAtSlot preset attestation.data.slot))
    (computed : getPendingAttestingIndices state attestation = .ok attesters)
    {attester : ValidatorIndex} (mem : attester ∈ attesters) :
    isActiveAt state (computeEpochAtSlot preset attestation.data.slot) attester.toNat = true := by
  simp only [getPendingAttestingIndices, bind_ok_iff] at computed
  obtain ⟨_, committeeOk, listedOk⟩ := computed
  exact isActiveAt_of_getBeaconCommittee setsActive committeeOk
    (mem_of_committeeAttesters listedOk mem)

/-- A translated attestation sets flags of the previous epoch only at its signers. -/
private theorem translateAttestation_positions {altair : .altair ≤ fork}
    {attestation : PendingAttestation preset}
    (computed : translateAttestation state altair attestation = .ok after) {j : Nat}
    {flags : ParticipationFlags}
    (found : (after.previousEpochParticipation altair).data[j]? = some flags) :
    (state.previousEpochParticipation altair).data[j]? = some flags ∨
      ∃ attesters, getPendingAttestingIndices state attestation = .ok attesters ∧
        ∃ attester ∈ attesters, attester.toNat = j := by
  simp only [translateAttestation, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, -, attesters, attestersOk, participation, folded, rfl⟩ := computed
  have positions := foldlM_ok_invariant_of_mem
    (fun (list : EpochParticipation preset fork) => ∀ j flags, list.data[j]? = some flags →
      (state.previousEpochParticipation altair).data[j]? = some flags ∨
        ∃ attester ∈ attesters, attester.toNat = j)
    (fun list attester list' mem holds step => by
      split at step
      · cases step
        intro position value present
        dsimp only at present
        rw [Array.getElem?_set] at present
        split at present
        · exact .inr ⟨attester, mem, by assumption⟩
        · exact holds position value present
      · cases step)
    (fun _ _ present => .inl present) folded j flags found
  rcases positions with old | ⟨attester, mem, place⟩
  · exact .inl old
  · exact .inr ⟨attesters, liftAccessor_ok.mp attestersOk, attester, mem, place⟩

/-- The upgrade to Altair sets flags only at active signers of previous pending attestations. -/
private theorem flagsActive_upgradeToAltair {pre : BeaconState preset .phase0}
    {middle post : BeaconState preset .altair} (wellFormed : PendingWellFormed pre)
    (folded : (pre.previousEpochAttestations (by decide)).data.toList.foldlM
      (fun state attestation => translateAttestation state (by decide) attestation)
      (carryFields config .altair pre (by decide) (by decide)) = .ok middle)
    (validators : post.validators = middle.validators) (slot : post.slot = pre.slot)
    (previous : post.previousEpochParticipation = middle.previousEpochParticipation)
    (current : post.currentEpochParticipation = middle.currentEpochParticipation) :
    FlagsActive post := by
  obtain ⟨zeros, zeros', -⟩ := carryFields_of_lt_altair (config := config) (post := .altair) pre
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨participation, rfl, -⟩ := foldlM_translateAttestation folded
  have epochs := (wellFormed (by decide)).1
  obtain ⟨-, -, translated⟩ := foldlM_ok_invariant_of_mem
    (fun (step : BeaconState preset .altair) =>
      step.validators = (carryFields config .altair pre (by decide) (by decide)).validators ∧
      step.slot = (carryFields config .altair pre (by decide) (by decide)).slot ∧
      ∀ j flags, flags ≠ 0 →
        (step.previousEpochParticipation (by decide)).data[j]? = some flags →
          isActiveAt (carryFields config .altair pre (by decide) (by decide))
            (getPreviousEpoch pre) j = true)
    (fun step attestation next mem ⟨validatorsEq, slotEq, flagged⟩ ok => by
      have positions := fun j flags => translateAttestation_positions (j := j) (flags := flags) ok
      obtain ⟨_, rfl, -⟩ := translateAttestation_spec ok
      refine ⟨validatorsEq, slotEq, fun j flags nonzero found => ?_⟩
      rcases positions j flags found with old | ⟨attesters, attestersOk, attester, chosen, rfl⟩
      · exact flagged j flags nonzero old
      · have active := isActiveAt_of_getPendingAttestingIndices
          (fun pq => absurd pq (by decide)) attestersOk chosen
        rw [(epochs attestation (Array.mem_toList_iff.mp mem)).1] at active
        simpa only [isActiveAt, validatorsEq] using active)
    ⟨rfl, rfl, fun j flags nonzero found => by
      rw [show _ = _ from zeros, Array.getElem?_replicate] at found
      split at found
      · exact absurd (Option.some.inj found).symm nonzero
      · cases found⟩
    folded
  have previousEq : getPreviousEpoch post = getPreviousEpoch pre := by
    simp only [getPreviousEpoch, getCurrentEpoch, slot]
  intro altair j flags validator present nonzero
  refine ⟨fun found => ?_, fun found => ?_⟩
  · rw [previousEq]
    rw [previous] at found
    refine isActiveValidator_of_isActiveAt present ?_
    simpa only [isActiveAt, validators] using translated j flags nonzero found
  · rw [current] at found
    rw [show _ = _ from zeros', Array.getElem?_replicate] at found
    split at found
    · exact absurd (Option.some.inj found).symm nonzero
    · cases found

/-- The upgrade to PQ carries both lists of flags.

The merge of the consolidation entries writes neither list, nor does the restart of the queues. -/
private theorem upgradeToPq_participation {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    (post.previousEpochParticipation (by decide)).data =
        (pre.previousEpochParticipation (by decide)).data ∧
      (post.currentEpochParticipation (by decide)).data =
        (pre.currentEpochParticipation (by decide)).data := by
  obtain ⟨merged, mid, mergedOk, upgraded, restarted⟩ := upgradeToPq_merged ok
  obtain ⟨_, _, _, _, rfl⟩ := restartDepartureQueues_frame restarted
  obtain ⟨_, _, _, _, _, rfl⟩ := mergeConsolidationRegistrations_shape mergedOk
  unfold upgradeToPqMerged at upgraded
  obtain ⟨_, -, upgraded⟩ := bind_ok_iff.mp upgraded
  obtain ⟨_, -, upgraded⟩ := bind_ok_iff.mp upgraded
  obtain ⟨_, -, upgraded⟩ := bind_ok_iff.mp upgraded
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
  have frame := upgradeAttestingSets_frame setsOk
  constructor <;> rw [frame] <;> rfl

/-! ## The upgrade to PQ -/

/-- The upgrade to PQ keeps a validator active at each epoch before the upgrade epoch.

It keeps the activation epoch, and caps an exit epoch at the upgrade epoch. -/
private theorem isActiveValidator_upgradePqValidator {v w : Validator}
    {epoch delay e : Epoch} {registered : Bool}
    (ok : upgradePqValidator epoch delay registered v = .ok w) (before : e < epoch)
    (active : isActiveValidator v e = true) : isActiveValidator w e = true := by
  rw [upgradePqValidator_eq ok]
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
  split
  · simp [isActiveValidator, active.1, active.2]
  · simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨active.1, ?_⟩
    rw [UInt64.min_def]
    split
    · exact active.2
    · exact before

/-- The merge of the consolidation entries keeps a validator active before the current epoch.

It keeps the activation epoch, and an exit it sets is at the current epoch. -/
private theorem isActiveValidator_mergeKeep {v w : Validator} {e epoch : Epoch}
    (keep : MergeKeep (preset := preset) epoch v w) (before : e < epoch)
    (active : isActiveValidator v e = true) : isActiveValidator w e = true := by
  obtain ⟨-, -, activation, -, -, exits, -⟩ := keep
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active ⊢
  rw [activation]
  rcases exits with ⟨same, -⟩ | ⟨capped, -⟩
  · exact ⟨active.1, same ▸ active.2⟩
  · exact ⟨active.1, capped ▸ before⟩

/-- At the upgrade to PQ, each set previous flag sits at a validator active at the previous epoch.

The upgrade epoch must be after genesis, so that the previous epoch comes before it. -/
theorem FlagsActive.previous_of_upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (holds : FlagsActive pre)
    (started : 0 < (getCurrentEpoch pre).toNat)
    (computed : upgradeToPq config pre = .ok post) (j : Nat) (flags : ParticipationFlags)
    (validator : Validator) (present : post.validators.data[j]? = some validator)
    (nonzero : flags ≠ 0)
    (found : (post.previousEpochParticipation (by decide)).data[j]? = some flags) :
    isActiveValidator validator (getPreviousEpoch post) = true := by
  have lists := upgradeToPq_participation computed
  obtain ⟨merged, -, mergedOk, -, -⟩ := upgradeToPq_merged computed
  obtain ⟨size, spec⟩ := computeValidators_spec (upgradeToPq_validators computed mergedOk)
  obtain ⟨mergedSize, -, positions⟩ := mergeConsolidationRegistrations_positions mergedOk
  have mergedEpoch := mergeConsolidationRegistrations_epoch mergedOk
  have slot := (upgradeToPq_builderFields computed mergedOk).1
  have previousEq : getPreviousEpoch post = getPreviousEpoch pre := by
    simp only [getPreviousEpoch, getCurrentEpoch, slot]
  -- The previous epoch comes before the upgrade epoch, which is after genesis.
  have earlier : getPreviousEpoch pre < getCurrentEpoch pre := by
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [getPreviousEpoch_toNat]
    omega
  have insideNew := (Array.getElem?_eq_some_iff.mp present).1
  have insideMerged : j < merged.validators.data.size := by rw [← size]; exact insideNew
  have inside : j < pre.validators.data.size := by rw [← mergedSize]; exact insideMerged
  have old := Array.getElem?_eq_getElem inside
  rw [show (post.previousEpochParticipation (by decide)).data = _ from lists.1] at found
  have active := (holds (by decide) j flags _ old nonzero).1 found
  -- The merge keeps the validator active at the previous epoch.
  obtain ⟨w, wFound, keep⟩ := positions j _ old
  have mergedActive := isActiveValidator_mergeKeep keep earlier active
  obtain ⟨_, rfl⟩ := Array.getElem?_eq_some_iff.mp wFound
  obtain ⟨_, rfl⟩ := Array.getElem?_eq_some_iff.mp present
  rw [previousEq]
  exact isActiveValidator_upgradePqValidator (spec j insideMerged insideNew)
    (mergedEpoch ▸ earlier) mergedActive

/-- The upgrade to PQ keeps the flags set only at active validators.

The epoch transition before it must have cleared the current flags.

The upgrade epoch must be after genesis. -/
theorem FlagsActive.of_upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (holds : FlagsActive pre)
    (fresh : ∀ flags ∈ (pre.currentEpochParticipation (by decide)).data, flags = 0)
    (started : 0 < (getCurrentEpoch pre).toNat)
    (computed : upgradeToPq config pre = .ok post) : FlagsActive post := by
  have lists := upgradeToPq_participation computed
  intro altair j flags validator present nonzero
  refine ⟨fun found => holds.previous_of_upgradeToPq started computed j flags validator present
    nonzero found, fun found => ?_⟩
  rw [show (post.currentEpochParticipation altair).data = _ from lists.2] at found
  exact absurd (fresh _ (Array.mem_of_getElem? found)) nonzero

/-- An unregistered validator with the given credentials, active from genesis with no exit. -/
private abbrev controlValidator (credentials : Bytes32) : Validator :=
  ⟨⟨Vector.replicate 48 0⟩, credentials, 32000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

-- Before the upgrade, the validator with BLS credentials is active at epochs 0 and 10.
example : isActiveValidator (controlValidator (Vector.replicate 32 0)) 0 = true := by decide

example : isActiveValidator (controlValidator (Vector.replicate 32 0)) 10 = true := by decide

-- Control for unset current flags: an upgrade at epoch 10 makes it inactive at epoch 10.
example : (match upgradePqValidator 10 256 false (controlValidator (Vector.replicate 32 0)) with
    | .ok w => isActiveValidator w 10
    | .error _ => true) = false := by decide

-- Control for an epoch after genesis: an upgrade at epoch 0 makes it inactive at epoch 0.
example : (match upgradePqValidator 0 256 false (controlValidator (Vector.replicate 32 0)) with
    | .ok w => isActiveValidator w 0
    | .error _ => true) = false := by decide

/-- An upgrade keeps the flags set only at active validators.

The upgrade to Altair sets flags only at the attesters of the previous-epoch pending attestations.

The pending attestations must be well formed, which puts their slots in the previous epoch.

The upgrade to PQ needs the current flags unset, as the epoch transition before it leaves them.

It also needs an upgrade epoch after genesis. -/
theorem FlagsActive.of_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : FlagsActive pre.state) (wellFormed : PendingWellFormed pre.state)
    (fresh : .pq ≤ post.val.fork →
      QuietCurrent pre.state ∧ 0 < (getCurrentEpoch pre.state).toNat)
    (computed : upgradeNext config checks pre = .ok post) : FlagsActive post.val.state := by
  -- Every upgrade but the one to PQ keeps activity.
  have kept (beforePq : post.val.fork < .pq) := activeKept_upgradeNext computed beforePq
  have slot := (upgradeFrame_upgradeNext computed).slot
  obtain ⟨fork, pre⟩ := pre
  cases fork with
  | phase0 =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨after, afterOk, rfl⟩ := computed
    obtain ⟨middle, folded, _, rfl⟩ := upgradeToAltair_ok afterOk
    exact flagsActive_upgradeToAltair wellFormed folded rfl slot rfl rfl
  | altair =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact holds.of_upgrade (show Fork.altair ≤ .altair by decide) (kept (by dsimp only; decide))
      slot
      (Nat.le_refl _) (fun _ => kept_of_eq rfl)
      (fun _ => kept_of_eq rfl)
  | bellatrix =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact holds.of_upgrade (show Fork.altair ≤ .bellatrix by decide) (kept (by dsimp only; decide))
      slot
      (Nat.le_refl _) (fun _ => kept_of_eq rfl)
      (fun _ => kept_of_eq rfl)
  | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact holds.of_upgrade (show Fork.altair ≤ .shapella by decide) (kept (by dsimp only; decide))
      slot
      (Nat.le_refl _) (fun _ => kept_of_eq rfl)
      (fun _ => kept_of_eq rfl)
  | dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨after, afterOk, rfl⟩ := computed
    have sizes := (upgradeToElectra_spec afterOk).1
    simp only [upgradeToElectra, bind_ok_iff] at afterOk
    obtain ⟨_, -, _, -, _, -, _, -, middle, queued, compounded⟩ := afterOk
    -- Both folds keep each flag or zero it.
    have frame := (BlockFrame.foldlM (fun _ _ _ ok => frame_queuePreActivation ok) queued).trans
      (BlockFrame.foldlM (fun _ _ _ ok => frame_queueCompoundingExcess ok) compounded)
    exact holds.of_upgrade (show Fork.altair ≤ .dencun by decide) (kept (by dsimp only; decide))
      slot
      (Nat.le_of_eq sizes)
      (fun _ i flags found => ((frame.flags (by decide) i flags).1 found).imp_right And.left)
      (fun _ i flags found => ((frame.flags (by decide) i flags).2 found).imp_right And.left)
  | pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨after, afterOk, rfl⟩ := computed
    have validators := (upgradeToFulu_spec afterOk).1
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at afterOk
    obtain ⟨_, -, rfl⟩ := afterOk
    exact holds.of_upgrade (show Fork.altair ≤ .pectra by decide) (kept (by dsimp only; decide))
      slot
      (Nat.le_of_eq (by rw [validators]))
      (fun _ => kept_of_eq rfl) (fun _ => kept_of_eq rfl)
  | fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨after, afterOk, rfl⟩ := computed
    have validators := (upgradeToGloas_spec afterOk).1
    unfold upgradeToGloas at afterOk
    obtain ⟨_, -, rest⟩ := bind_ok_iff.mp afterOk
    obtain ⟨_, -, onboarded⟩ := bind_ok_iff.mp rest
    obtain ⟨⟨_, _, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
    exact holds.of_upgrade (show Fork.altair ≤ .fusaka by decide) (kept (by dsimp only; decide))
      slot
      (Nat.le_of_eq (by rw [validators]))
      (fun _ => kept_of_eq rfl) (fun _ => kept_of_eq rfl)
  | glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨after, afterOk, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp afterOk
    have lists := upgradeHezeFields_lists (config := config) pre
    exact holds.of_upgrade (show Fork.altair ≤ .glamsterdam by decide)
      (kept (by dsimp only; decide)) slot
      (Nat.le_of_eq (by rw [lists.1]))
      (fun _ => kept_of_eq lists.2.2.1) (fun _ => kept_of_eq lists.2.2.2.1)
  | hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨quiet, started⟩ := fresh (by dsimp only; decide)
    exact holds.of_upgradeToPq (quiet.2 (by dsimp only; decide)) started upgraded
  | _ => cases computed

/-- The upgrades due at a slot keep the flags set only at active validators.

The pending attestations before them must be well formed.

An upgrade to PQ needs the current flags unset before the upgrades.

It also needs an upgrade epoch after genesis. -/
theorem FlagsActive.of_processUpgrades {forked after : ForkedBeaconState preset}
    (holds : FlagsActive forked.state) (wellFormed : PendingWellFormed forked.state)
    (fresh : forked.fork < .pq → .pq ≤ after.fork →
      QuietCurrent forked.state ∧ 0 < (getCurrentEpoch forked.state).toNat)
    (computed : processUpgrades config checks forked = .ok after) : FlagsActive after.state := by
  by_cases late : .pq ≤ after.fork
  swap
  · exact (processUpgrades_induction
      (property := fun forked => forked.fork < .pq →
        FlagsActive forked.state ∧ PendingWellFormed forked.state)
      (fun {_ post} held stepOk early =>
        ⟨(held (Nat.lt_trans post.2 early)).1.of_upgradeNext
          (held (Nat.lt_trans post.2 early)).2 (fun pq => absurd pq (Nat.not_le_of_lt early))
          stepOk,
        PendingWellFormed.of_altair (upgradeNext_altair stepOk).1 _⟩)
      (fun _ => ⟨holds, wellFormed⟩) computed (Nat.lt_of_not_le late)).1
  by_cases early : forked.fork < .pq
  swap
  · -- From PQ no fork is scheduled, so no upgrade is due.
    have notDue : upgradeDue config forked = false := by
      obtain ⟨fork, _⟩ := forked
      cases fork <;> first
        | exact absurd (Nat.le_of_not_lt early) (by dsimp only; decide)
        | simp [upgradeDue, Config.nextFork]
    rw [processUpgrades_of_not_due notDue] at computed
    cases computed
    exact holds
  -- The upgrades keep the current flags unset and the slot.
  obtain ⟨quiet, started⟩ := fresh early late
  have quietAfter := QuietCurrent.of_processUpgrades quiet computed
  have slot := processUpgrades_slot computed
  -- Before PQ each upgrade keeps the flags active, and the upgrade to PQ keeps the previous ones.
  have previous := (processUpgrades_induction
    (property := fun f => (f.fork < .pq → FlagsActive f.state ∧ PendingWellFormed f.state) ∧
      ∀ (altair : .altair ≤ f.fork) (j : Nat) (flags : ParticipationFlags) (validator : Validator),
        f.state.validators.data[j]? = some validator → flags ≠ 0 →
          (f.state.previousEpochParticipation altair).data[j]? = some flags →
          f.state.slot = forked.state.slot →
          isActiveValidator validator (getPreviousEpoch f.state) = true)
    (fun {pre post} held stepOk => by
      by_cases postEarly : post.val.fork < .pq
      · have preEarly := Nat.lt_trans post.2 postEarly
        have active := (held.1 preEarly).1.of_upgradeNext (held.1 preEarly).2
          (fun pq => absurd pq (Nat.not_le_of_lt postEarly)) stepOk
        exact ⟨fun _ => ⟨active, PendingWellFormed.of_altair (upgradeNext_altair stepOk).1 _⟩,
          fun altair j flags validator present nonzero found _ =>
            (active altair j flags validator present nonzero).1 found⟩
      refine ⟨fun early' => absurd early' postEarly, ?_⟩
      intro altair j flags validator present nonzero found sameSlot
      have frameSlot := (upgradeFrame_upgradeNext stepOk).slot
      obtain ⟨fork, state⟩ := pre
      cases fork
      case hegota =>
        simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at stepOk
        obtain ⟨_, upgradedOk, rfl⟩ := stepOk
        have epochs : getCurrentEpoch state = getCurrentEpoch forked.state := by
          simp only [getCurrentEpoch, ← sameSlot]
          exact congrArg _ frameSlot.symm
        exact (held.1 (by dsimp only; decide)).1.previous_of_upgradeToPq
          (by rw [epochs]; exact started)
          upgradedOk j flags validator present nonzero found
      all_goals first
        | exact absurd postEarly (by
            simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at stepOk
            obtain ⟨_, _, rfl⟩ := stepOk
            dsimp only; decide)
        | cases stepOk)
    ⟨fun _ => ⟨holds, wellFormed⟩, fun altair j flags validator present nonzero found _ =>
      (holds altair j flags validator present nonzero).1 found⟩ computed).2
  intro altair j flags validator present nonzero
  refine ⟨fun found => previous altair j flags validator present nonzero found slot,
    fun found => absurd (quietAfter.2 altair _ (Array.mem_of_getElem? found)) nonzero⟩

/-- One step of a chain keeps the flags set only at active validators.

The pending attestations of the state before must be well formed.

At the slot that crosses to PQ, the epoch transition has just unset the current flags.

The fork epoch is after genesis, since the slot is the first of its epoch and is not genesis.

From PQ each member of an attesting set must be a registry position, active at the set's epoch. -/
theorem ChainStep.flagsActive {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) (holds : FlagsActive forked.state)
    (wellFormed : PendingWellFormed forked.state) (inRange : AttestingSetsInRange forked.state)
    (active : AttestingSetsActive forked.state) : FlagsActive after.state := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    refine FlagsActive.of_processUpgrades (forked := ⟨_, advanced⟩)
      (holds.of_advanceSlot advancedOk) (wellFormed.of_advanceSlot advancedOk)
      (fun early late => ?_) upgraded
    -- An upgrade ran, so one was due at the slot reached: the first slot of an epoch.
    have due : upgradeDue config ⟨forked.fork, advanced⟩ = true := by
      cases notDue : upgradeDue config ⟨forked.fork, advanced⟩
      · rw [processUpgrades_of_not_due notDue] at upgraded
        cases upgraded
        exact absurd late (Nat.not_le_of_lt early)
      · rfl
    obtain ⟨run, rfl⟩ := advanceSlot_steps advancedOk
    have boundary : run.next % preset.SLOTS_PER_EPOCH = 0 := by
      simpa [upgradeDue] using (Bool.and_eq_true_iff.mp due).1
    have current : (getCurrentEpoch run.result).toNat =
        (getCurrentEpoch forked.state).toNat + 1 := by
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_boundary run.next_toNat boundary
    refine ⟨advanceSlot_quietCurrent_of_lt advancedOk ?_, ?_⟩
    · change _ < (getCurrentEpoch run.result).toNat
      omega
    · change 0 < (getCurrentEpoch run.result).toNat
      omega
  | block _ _ _ computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    exact holds.of_processBlock inRange active blockRun.processedOk

/-- A run of steps of a chain keeps the pending attestations well formed.

The least inclusion delay must be positive; it is one slot on mainnet and minimal. -/
theorem pendingWellFormed_of_chainSteps
    (delay : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (wellFormed : PendingWellFormed first.state) : PendingWellFormed last.state := by
  induction steps with
  | refl => exact wellFormed
  | tail _ step held =>
    cases step with
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      exact (held.of_advanceSlot advancedOk).of_processUpgrades upgraded
    | block _ _ _ computed =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
      exact held.of_processBlock delay blockRun.processedOk

/-- One step of a chain keeps the attesting sets well formed.

Before PQ no set is read, and the upgrade to PQ writes well formed sets.

From PQ each slot and block keeps them. -/
private theorem ChainStep.attestingSetsWellFormed
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {x y : ForkedBeaconState preset} (step : ChainStep config checks x y)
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
    | block engine signed validateResult computed =>
      -- A block keeps every set read, the registry, the epoch order and activity.
      have chain : ChainStep config checks _ _ := .block engine signed validateResult computed
      obtain ⟨blockRun, same⟩ := applySignedBlock_steps computed
      have kept : SetsKept _ _ := setsKept_processBlock blockRun.processedOk
      rw [show blockRun.processed = _ from same.symm] at kept
      exact held.of_kept lookahead kept chain.registryGrows chain.currentEpoch_le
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

/-- A run of steps of a chain keeps the flags set only at active validators, at every fork.

The pending attestations and the attesting sets at its start must be well formed.

The least inclusion delay must be positive; it is one slot on mainnet and minimal.

It needs `MIN_SEED_LOOKAHEAD + 1 ≤ MAX_SEED_LOOKAHEAD`, as on mainnet and minimal. -/
theorem flagsActive_of_chainSteps (delay : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (holds : FlagsActive first.state) (wellFormed : PendingWellFormed first.state)
    (sets : AttestingSetsWellFormed first.state) : FlagsActive last.state := by
  have both : FlagsActive last.state ∧ AttestingSetsWellFormed last.state := by
    induction steps with
    | refl => exact ⟨holds, sets⟩
    | tail before step held =>
      exact ⟨step.flagsActive held.1 (pendingWellFormed_of_chainSteps delay before wellFormed)
        held.2.inRange held.2.active, step.attestingSetsWellFormed lookahead held.2⟩
  exact both.1

end EthLib.Consensus
