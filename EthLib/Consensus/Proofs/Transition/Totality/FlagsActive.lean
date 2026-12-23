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

It caps the exit at the upgrade epoch.

It caps every unregistered validator.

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

A registered validator instead stays active, so it separates neither part.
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
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {withdrawalCredentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry state pubkey withdrawalCredentials amount xmssPubkey vrfRoot
      = .ok after) :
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
  bookConsolidation _ _ _ _ _ _ _ _ _ := .refl _
  -- From PQ, the attester record writes touch only the attester records.
  coreEntryBalance _ _ := .refl _
  attestingSets _ _ := .refl _

/-! ## Attestations -/

/-- Each member of a committee is active at the epoch of its slot, at its own position.

From PQ the committee comes from the attesting set of the epoch, whose members must be active. -/
private theorem isActiveAt_of_getBeaconCommittee {slot : Slot} {index : CommitteeIndex}
    {committee : Array ValidatorIndex}
    (computed : getBeaconCommittee state slot index = .ok committee)
    {member : ValidatorIndex} (mem : member ∈ committee)
    (attesting : ∀ (pq : .pq ≤ fork) set,
      getAttestingSet state pq (computeEpochAtSlot preset slot) = .ok set → member ∈ set.members →
        isActiveAt state (computeEpochAtSlot preset slot) member.toNat = true) :
    isActiveAt state (computeEpochAtSlot preset slot) member.toNat = true := by
  have listed := mem_getActiveValidatorIndices_of_getBeaconCommittee computed mem
  by_cases pq : Fork.pq ≤ fork
  · obtain ⟨set, read, listedSet⟩ := (mem_getActiveValidatorIndices_pq pq).mp listed
    exact attesting pq set read listedSet
  -- Before PQ the active indices are the active validators.
  have before := Nat.lt_of_not_le pq
  obtain ⟨_, _, shuffleOk⟩ := attesterShuffle_ok_of_getBeaconCommittee computed
  simp only [attesterShuffle, bind_ok_iff] at shuffleOk
  obtain ⟨_, _, indices, indicesOk, _⟩ := shuffleOk
  rw [← getActiveValidatorIndicesChecked_ok indicesOk] at listed
  obtain ⟨validator, present, active⟩ :=
    (mem_iff_of_getActiveValidatorIndicesChecked_ok (.of_lt before _) indicesOk).mp listed
  rw [isAttestingAtFork_of_lt before] at active
  exact isActiveAt_eq_true_iff.mpr ⟨validator, present, active⟩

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

/-- Each signer of an attestation is active at the epoch of its slot, at its own position.

It needs the members of the attesting set of that epoch active there. -/
theorem isActiveAt_of_getAttestingIndices_of {attestation : Attestation preset fork}
    {attesters : List ValidatorIndex}
    (computed : getAttestingIndices state attestation = .ok attesters)
    {attester : ValidatorIndex} (mem : attester ∈ attesters)
    (attesting : ∀ (pq : .pq ≤ fork) set,
      getAttestingSet state pq (computeEpochAtSlot preset attestation.data.slot) = .ok set →
      attester ∈ set.members →
        isActiveAt state (computeEpochAtSlot preset attestation.data.slot) attester.toNat = true) :
    isActiveAt state (computeEpochAtSlot preset attestation.data.slot) attester.toNat = true := by
  obtain ⟨_, _, -, committeeOk, inCommittee⟩ :=
    exists_mem_getBeaconCommittee_of_getAttestingIndices computed mem
  exact isActiveAt_of_getBeaconCommittee committeeOk inCommittee attesting

/-- Each signer of an attestation is active at the epoch of its slot, at its own position.

From PQ the members of the attesting sets must be in the registry and active at their epochs.

Before PQ both premises hold by `.of_lt`. -/
theorem isActiveAt_of_getAttestingIndices {attestation : Attestation preset fork}
    {attesters : List ValidatorIndex}
    (computed : getAttestingIndices state attestation = .ok attesters)
    {attester : ValidatorIndex} (mem : attester ∈ attesters)
    (inRange : AttestingSetsInRange state) (active : AttestingSetsActive state) :
    isActiveAt state (computeEpochAtSlot preset attestation.data.slot) attester.toNat = true :=
  isActiveAt_of_getAttestingIndices_of computed mem fun pq set read listed => by
    have inside := inRange pq _ set read attester listed
    exact isActiveAt_eq_true_iff.mpr ⟨_, Array.getElem?_eq_getElem inside,
      active pq _ set read attester listed _ (Array.getElem?_eq_getElem inside)⟩

/-- From PQ, the members of each attesting set of an epoch up to the current one are active there.
-/
private def MembersActive (state : BeaconState preset fork) : Prop :=
  ∀ (pq : .pq ≤ fork) (epoch : Epoch) set, epoch ≤ getCurrentEpoch state →
    getAttestingSet state pq epoch = .ok set → ∀ member ∈ set.members,
      isActiveAt state epoch member.toNat = true

/-- A step that keeps the sets, the registry and the slot keeps the members active. -/
private theorem MembersActive.of_same {after : BeaconState preset fork}
    (sets : SetsKept state after) (validators : after.validators = state.validators)
    (slot : after.slot = state.slot) (holds : MembersActive state) : MembersActive after := by
  intro pq epoch set le read member listed
  have current : getCurrentEpoch after = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  rw [sets.getAttestingSet_eq] at read
  have active := holds pq epoch set (current ▸ le) read member listed
  simpa only [isActiveAt, validators] using active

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
    (computed : processAttestation config checks state parentSlot attestation = .ok after)
    (members : MembersActive state) :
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
  -- The target is the previous or the current epoch.
  have targetLe : attestation.data.target.epoch ≤ getCurrentEpoch state := by
    rcases recent with same | same <;> rw [same]
    · exact getPreviousEpoch_le state
    · exact UInt64.le_refl _
  have active : ∀ attester ∈ attesters,
      isActiveAt state attestation.data.target.epoch attester.toNat = true := fun _ mem => by
    rw [slotEpoch]
    exact isActiveAt_of_getAttestingIndices_of attestersOk mem fun pq set read listed =>
      members pq _ set (slotEpoch ▸ targetLe) read _ listed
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
private theorem flagsFrame_processVoluntaryExitRequest {pq : .izar ≤ fork}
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
      flagsFrame_processVoluntaryExitRequest
      (fun ok => flagsFrameLaws.toEpochCoreLaws.processSetSweepThresholdRequest ok) ok)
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
      activeStep_processConsolidationRequest activeStep_processVoluntaryExitRequest
      activeStep_processSetSweepThresholdRequest ok)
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

From PQ those committees come from the attesting sets.

So the members of the sets must be in the registry and active at their epochs.

Before PQ both premises hold by `.of_lt`. -/
theorem FlagsActive.of_processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} (holds : FlagsActive state)
    (computed : processBlock config checks engine state block = .ok after)
    (inRange : AttestingSetsInRange state) (active : AttestingSetsActive state) :
    FlagsActive after := by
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
  have headSets : SetsKept state slashingsDone :=
    (setsKept_operationsInput started).trans <|
      (foldlM_ok_rel SetsKept SetsKept.refl SetsKept.trans
        (fun _ _ _ ok => setsKept_processProposerSlashing ok) proposersOk).trans <|
      foldlM_ok_rel SetsKept SetsKept.refl SetsKept.trans
        (fun _ _ _ ok => setsKept_processAttesterSlashing ok) slashingsOk
  have headCurrent : getCurrentEpoch slashingsDone = getCurrentEpoch state := by
    simp only [getCurrentEpoch, headActive.1]
  have headKept (epoch : Epoch) (le : epoch ≤ getCurrentEpoch state) (j : Nat) :
      isActiveAt slashingsDone epoch j = isActiveAt state epoch j :=
    headActive.2 epoch (UInt64.le_trans le (getCurrentEpoch_le_activityFixedEpoch state)) j
  -- From PQ the attestations read the sets of the block's input, whose members are active.
  have members : MembersActive slashingsDone := by
    intro pq epoch set le read member listed
    rw [headCurrent] at le
    rw [headSets.getAttestingSet_eq] at read
    have inside := inRange pq epoch set read member listed
    rw [headKept epoch le]
    exact isActiveAt_eq_true_iff.mpr ⟨_, Array.getElem?_eq_getElem inside,
      active pq epoch set read member listed _ (Array.getElem?_eq_getElem inside)⟩
  -- The attestations set flags only at active positions.
  have votes : VoteStep slashingsDone attested :=
    (foldlM_ok_rel (fun s t => MembersActive s → VoteStep s t ∧ MembersActive t)
      (fun s held => ⟨VoteStep.refl s, held⟩)
      (fun one two held =>
        let ⟨first, middle⟩ := one held
        let ⟨second, last⟩ := two middle
        ⟨first.trans second, last⟩)
      (fun _ _ _ ok held =>
        let step := voteStep_processAttestation ok held
        ⟨step, held.of_same (setsKept_processAttestation ok) step.1 step.2.1⟩)
      attestedOk members).1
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
  have headPrevious : getPreviousEpoch slashingsDone = getPreviousEpoch state := by
    simp only [getPreviousEpoch, headCurrent]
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
    (before : fork < .pq) {attesters : List ValidatorIndex}
    (computed : getPendingAttestingIndices state attestation = .ok attesters)
    {attester : ValidatorIndex} (mem : attester ∈ attesters) :
    isActiveAt state (computeEpochAtSlot preset attestation.data.slot) attester.toNat = true := by
  simp only [getPendingAttestingIndices, bind_ok_iff] at computed
  obtain ⟨_, committeeOk, listedOk⟩ := computed
  exact isActiveAt_of_getBeaconCommittee committeeOk (mem_of_committeeAttesters listedOk mem)
    fun pq => absurd pq (Nat.not_le_of_lt before)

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
      · have active := isActiveAt_of_getPendingAttestingIndices (by decide) attestersOk chosen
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

/-- The upgrade to Izar carries both lists of flags. -/
private theorem upgradeToIzar_participation {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post) :
    (post.previousEpochParticipation (by decide)).data =
        (pre.previousEpochParticipation (by decide)).data ∧
      (post.currentEpochParticipation (by decide)).data =
        (pre.currentEpochParticipation (by decide)).data := by
  obtain ⟨merged, mid, merge, upgraded, midPost⟩ := upgradeToIzar_merged ok
  -- The filter writes neither list.
  obtain ⟨_, _, _, _, _, _, rfl⟩ := removeUnfinalizedPqRegistrations_shape merge
  subst midPost
  replace upgraded := upgradeToIzarMerged_redraw upgraded
  obtain ⟨_, _, upgraded, -, rfl⟩ := upgraded
  unfold upgradeToIzarMergedLookahead at upgraded
  obtain ⟨validators, -, upgraded⟩ := bind_ok_iff.mp upgraded
  obtain ⟨payments, -, upgraded⟩ := bind_ok_iff.mp upgraded
  obtain ⟨withdrawals, -, upgraded⟩ := bind_ok_iff.mp upgraded
  dsimp only at upgraded
  split at upgraded
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at upgraded
  simp only [pure, Except.pure, bind, Except.bind] at upgraded
  split at upgraded
  · cases upgraded
  simp only [Except.ok.injEq] at upgraded
  subst upgraded
  exact ⟨rfl, rfl⟩

/-! ## The upgrade to Izar -/

/-- The upgrade to Izar keeps a validator active at each epoch before the upgrade epoch.

It only lowers an activation epoch to the upgrade epoch, or caps an exit epoch at it. -/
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

/-- At the upgrade to Izar, each set previous flag sits at a validator active at the previous epoch.

The upgrade epoch must be after genesis, so that the previous epoch comes before it. -/
theorem FlagsActive.previous_of_upgradeToIzar {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (holds : FlagsActive pre)
    (started : 0 < (getCurrentEpoch pre).toNat)
    (computed : upgradeToIzar config pre = .ok post) (j : Nat) (flags : ParticipationFlags)
    (validator : Validator) (present : post.validators.data[j]? = some validator)
    (nonzero : flags ≠ 0)
    (found : (post.previousEpochParticipation (by decide)).data[j]? = some flags) :
    isActiveValidator validator (getPreviousEpoch post) = true := by
  have lists := upgradeToIzar_participation computed
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToIzar_merged computed
  obtain ⟨-, -, keeps⟩ := removeUnfinalizedPqRegistrations_positions merge
  obtain ⟨size, spec⟩ := computeValidators_spec (upgradeToIzar_validators computed merge)
  have slot := (upgradeToIzar_builderFields computed merge).1
  have previousEq : getPreviousEpoch post = getPreviousEpoch pre := by
    simp only [getPreviousEpoch, getCurrentEpoch, slot]
  have insideNew := (Array.getElem?_eq_some_iff.mp present).1
  have insideMerged : j < merged.validators.data.size := by rw [← size]; exact insideNew
  have inside : j < pre.validators.data.size := by
    rw [← (removeUnfinalizedPqRegistrations_positions merge).1]; exact insideMerged
  have old := Array.getElem?_eq_getElem inside
  rw [show (post.previousEpochParticipation (by decide)).data = _ from lists.1] at found
  have active := (holds (by decide) j flags _ old nonzero).1 found
  -- The epoch before the upgrade is below it.
  have below : getPreviousEpoch pre < getCurrentEpoch pre := by
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [getPreviousEpoch_toNat]
    omega
  -- The filter keeps the activation and the exit.
  obtain ⟨m, mRead, keep⟩ := keeps j _ old
  have mActive : isActiveValidator m (getPreviousEpoch pre) = true := by
    obtain ⟨-, -, activation, -, -, exits, -⟩ := keep
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active ⊢
    rw [activation]
    rcases exits with ⟨exit, -⟩ | ⟨exit, -⟩
    · exact ⟨active.1, exit ▸ active.2⟩
    · exact ⟨active.1, exit ▸ below⟩
  obtain ⟨u, stepped, keys⟩ := spec j insideMerged insideNew
  rw [show merged.validators.data[j] = m from
    Option.some.inj ((Array.getElem?_eq_getElem insideMerged).symm.trans mRead),
    removeUnfinalizedPqRegistrations_epoch merge] at stepped
  obtain ⟨_, rfl⟩ := Array.getElem?_eq_some_iff.mp present
  rw [previousEq, keys]
  -- The keys are fields that activity does not read.
  exact (isActiveValidator_upgradePqValidator stepped below mActive :)

/-- The upgrade to Izar keeps the flags set only at active validators.

The epoch transition before it must have cleared the current flags.

The upgrade epoch must be after genesis. -/
theorem FlagsActive.of_upgradeToIzar {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (holds : FlagsActive pre)
    (fresh : ∀ flags ∈ (pre.currentEpochParticipation (by decide)).data, flags = 0)
    (started : 0 < (getCurrentEpoch pre).toNat)
    (computed : upgradeToIzar config pre = .ok post) : FlagsActive post := by
  have lists := upgradeToIzar_participation computed
  intro altair j flags validator present nonzero
  refine ⟨fun found => holds.previous_of_upgradeToIzar started computed j flags validator present
    nonzero found, fun found => ?_⟩
  rw [show (post.currentEpochParticipation altair).data = _ from lists.2] at found
  exact absurd (fresh _ (Array.mem_of_getElem? found)) nonzero

/-! ## The upgrade to PQ -/

/-- The upgrade to PQ keeps each set flag at an active validator.

It carries the registry, both lists of flags and the slot of the Izar state. -/
theorem FlagsActive.of_upgradeToPq {pre : BeaconState preset .izar}
    {post : BeaconState preset .pq} (holds : FlagsActive pre)
    (computed : upgradeToPq config pre = .ok post) : FlagsActive post := by
  obtain ⟨validators, -, previous, current, -, -, -, -, slot, -⟩ := upgradeToPq_carry computed
  have previousEq : getPreviousEpoch post = getPreviousEpoch pre := by
    simp only [getPreviousEpoch, getCurrentEpoch, slot]
  have currentEq : getCurrentEpoch post = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, slot]
  intro _ j flags validator present nonzero
  rw [validators] at present
  have old := holds (by decide) j flags validator present nonzero
  rw [previousEq, currentEq]
  exact ⟨fun found => old.1 (by rw [← previous]; exact found),
    fun found => old.2 (by rw [← current]; exact found)⟩

/-- An unregistered validator with the given credentials, active from genesis with no exit. -/
private abbrev controlValidator (credentials : Bytes32) : Validator :=
  ⟨⟨Vector.replicate 48 0⟩, credentials, 32000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH, Validator.zeroKey, Validator.zeroKey⟩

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

-- A registered validator stays active at epoch 10, so it separates neither part.
example : (match upgradePqValidator 10 256 true
      (controlValidator ((Vector.replicate 32 0).set 0 1)) with
    | .ok w => isActiveValidator w 10
    | .error _ => false) = true := by decide

/-- An upgrade keeps the flags set only at active validators.

The upgrade to Altair sets flags only at the attesters of the previous-epoch pending attestations.

The pending attestations must be well formed, which puts their slots in the previous epoch.

The upgrade to Izar needs the current flags unset, as the epoch transition before it leaves them.

It also needs an upgrade epoch after genesis. -/
theorem FlagsActive.of_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : FlagsActive pre.state) (wellFormed : PendingWellFormed pre.state)
    (fresh : pre.fork = .hegota →
      QuietCurrent pre.state ∧ 0 < (getCurrentEpoch pre.state).toNat)
    (computed : upgradeNext config checks pre = .ok post) : FlagsActive post.val.state := by
  -- Every upgrade before Izar keeps activity.
  have kept (beforeIzar : post.val.fork < .izar) := activeKept_upgradeNext computed beforeIzar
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
    obtain ⟨quiet, started⟩ := fresh rfl
    exact holds.of_upgradeToIzar (quiet.2 (by dsimp only; decide)) started upgraded
  | izar =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact holds.of_upgradeToPq upgraded
  | _ => cases computed

/-- An upgrade from Heze reaches Izar, so an upgrade that stays before Izar is not from Heze. -/
private theorem ne_hegota_of_lt_izar {a b : Fork} (lt : a < b) (early : b < .izar) :
    a ≠ .hegota := by
  rintro rfl
  exact Nat.not_lt_of_le (Nat.succ_le_of_lt lt) early

/-- The upgrades due at a slot keep the flags set only at active validators.

The pending attestations before them must be well formed.

An upgrade to Izar needs the current flags unset before the upgrades.

It also needs an upgrade epoch after genesis. -/
theorem FlagsActive.of_processUpgrades {forked after : ForkedBeaconState preset}
    (holds : FlagsActive forked.state) (wellFormed : PendingWellFormed forked.state)
    (fresh : forked.fork < .izar → .izar ≤ after.fork →
      QuietCurrent forked.state ∧ 0 < (getCurrentEpoch forked.state).toNat)
    (computed : processUpgrades config checks forked = .ok after) : FlagsActive after.state := by
  by_cases late : .izar ≤ after.fork
  swap
  · exact (processUpgrades_induction
      (property := fun forked => forked.fork < .izar →
        FlagsActive forked.state ∧ PendingWellFormed forked.state)
      (fun {_ post} held stepOk early =>
        ⟨(held (Nat.lt_trans post.2 early)).1.of_upgradeNext
          (held (Nat.lt_trans post.2 early)).2
          (fun heze => absurd heze (ne_hegota_of_lt_izar post.2 early)) stepOk,
        PendingWellFormed.of_altair (upgradeNext_altair stepOk).1 _⟩)
      (fun _ => ⟨holds, wellFormed⟩) computed (Nat.lt_of_not_le late)).1
  by_cases early : forked.fork < .izar
  swap
  · -- From Izar the only upgrade is the one to PQ, which carries the flags.
    exact (processUpgrades_induction
      (property := fun f => .izar ≤ f.fork ∧ FlagsActive f.state)
      (fun {pre post} held stepOk =>
        ⟨Nat.le_trans held.1 (Nat.le_of_lt post.2),
          held.2.of_upgradeNext (PendingWellFormed.of_altair
            (Nat.le_trans (by decide) held.1) _)
            (fun heze => absurd (heze ▸ held.1) (by decide)) stepOk⟩)
      ⟨Nat.le_of_not_lt early, holds⟩ computed).2
  -- The upgrades keep the current flags unset and the slot.
  obtain ⟨quiet, started⟩ := fresh early late
  have quietAfter := QuietCurrent.of_processUpgrades quiet computed
  have slot := processUpgrades_slot computed
  -- Before Izar each upgrade keeps the flags active.
  --
  -- The upgrade to Izar keeps the previous ones, and the upgrade to PQ carries them.
  have previous := (processUpgrades_induction
    (property := fun f => (f.fork < .izar → FlagsActive f.state ∧ PendingWellFormed f.state) ∧
      ∀ (altair : .altair ≤ f.fork) (j : Nat) (flags : ParticipationFlags) (validator : Validator),
        f.state.validators.data[j]? = some validator → flags ≠ 0 →
          (f.state.previousEpochParticipation altair).data[j]? = some flags →
          f.state.slot = forked.state.slot →
          isActiveValidator validator (getPreviousEpoch f.state) = true)
    (fun {pre post} held stepOk => by
      by_cases postEarly : post.val.fork < .izar
      · have preEarly := Nat.lt_trans post.2 postEarly
        have active := (held.1 preEarly).1.of_upgradeNext (held.1 preEarly).2
          (fun heze => absurd heze (ne_hegota_of_lt_izar post.2 postEarly)) stepOk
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
        exact (held.1 (by dsimp only; decide)).1.previous_of_upgradeToIzar
          (by change 0 < (getCurrentEpoch state).toNat; rw [epochs]; exact started)
          upgradedOk j flags validator present nonzero found
      case izar =>
        simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at stepOk
        obtain ⟨upgraded, upgradedOk, rfl⟩ := stepOk
        obtain ⟨validators, -, previousList, -, -, -, -, -, slotEq, -⟩ :=
          upgradeToPq_carry upgradedOk
        have previousEq : getPreviousEpoch upgraded = getPreviousEpoch state := by
          simp only [getPreviousEpoch, getCurrentEpoch, slotEq]
        dsimp only at present found sameSlot ⊢
        rw [previousEq]
        rw [validators] at present
        exact held.2 (show Fork.altair ≤ Fork.izar by decide) j flags validator present nonzero
          (by rw [← previousList]; exact found) (by rw [← slotEq]; exact sameSlot)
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

From PQ, a block needs the set members of the state before in the registry and active.

At the slot that crosses to PQ, the epoch transition has just unset the current flags.

The fork epoch is after genesis, since the slot is the first of its epoch and is not genesis. -/
theorem ChainStep.flagsActive {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) (holds : FlagsActive forked.state)
    (wellFormed : PendingWellFormed forked.state)
    (inRange : AttestingSetsInRange forked.state) (active : AttestingSetsActive forked.state) :
    FlagsActive after.state := by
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
    exact holds.of_processBlock blockRun.processedOk inRange active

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
        (chain.activeKept_of_pq (Nat.le_trans (by decide : Fork.izar ≤ .pq) early))
  · cases step with
    | slot computed =>
      -- The upgrades of the slot cross into PQ through `upgradeToIzar` and `upgradeToPq`.
      obtain ⟨advanced, -, upgraded⟩ := bind_ok_iff.mp computed
      have reached := processUpgrades_induction
        (property := fun u : ForkedBeaconState preset =>
          u.fork < .pq ∨ AttestingSetsWellFormed u.state)
        (fun {pre post} _ stepOk => by
          by_cases crossed : Fork.pq ≤ post.val.fork
          · obtain ⟨_, upgraded, -, reached, ok⟩ := upgradeNext_toPq stepOk crossed
            rw [reached]
            exact .inr (upgradeToIzar1880_attestingSetsWellFormed ok)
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
