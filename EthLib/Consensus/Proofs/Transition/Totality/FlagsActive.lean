module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.Totality.FlagWeight
public import EthLib.Consensus.Proofs.Transition.Totality.PendingBlock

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
  bookConsolidation _ _ _ _ _ _ _ _ _ _ := .refl _
  registerDepositIdentity _ _ _ _ _ _ _ := .refl _

/-! ## Attestations -/

/-- Each member of a committee is active at the epoch of its slot, at its own position. -/
private theorem isActiveAt_of_getBeaconCommittee {slot : Slot} {index : CommitteeIndex}
    {committee : Array ValidatorIndex}
    (computed : getBeaconCommittee state slot index = .ok committee)
    {member : ValidatorIndex} (mem : member ∈ committee) :
    isActiveAt state (computeEpochAtSlot preset slot) member.toNat = true := by
  obtain ⟨_, _, shuffleOk⟩ := attesterShuffle_ok_of_getBeaconCommittee computed
  simp only [attesterShuffle, bind_ok_iff] at shuffleOk
  obtain ⟨_, _, indices, indicesOk, _⟩ := shuffleOk
  have listed := mem_getActiveValidatorIndices_of_getBeaconCommittee computed mem
  rw [← getActiveValidatorIndicesChecked_ok indicesOk] at listed
  -- From PQ the active indices also leave out replaced signers, which are still active.
  obtain ⟨validator, present, active⟩ :=
    (mem_iff_of_getActiveValidatorIndicesChecked_ok indicesOk).mp listed
  refine isActiveAt_eq_true_iff.mpr ⟨validator, present, ?_⟩
  unfold isActiveValidatorAtFork at active
  split at active
  · exact (Bool.and_eq_true_iff.mp active).2
  · exact active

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

/-- Each signer of an attestation is active at the epoch of its slot, at its own position. -/
theorem isActiveAt_of_getAttestingIndices {attestation : Attestation preset fork}
    {attesters : List ValidatorIndex}
    (computed : getAttestingIndices state attestation = .ok attesters)
    {attester : ValidatorIndex} (mem : attester ∈ attesters) :
    isActiveAt state (computeEpochAtSlot preset attestation.data.slot) attester.toNat = true := by
  obtain ⟨_, _, -, committeeOk, inCommittee⟩ :=
    exists_mem_getBeaconCommittee_of_getAttestingIndices computed mem
  exact isActiveAt_of_getBeaconCommittee committeeOk inCommittee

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
    rw [slotEpoch]
    exact isActiveAt_of_getAttestingIndices attestersOk mem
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
private theorem processEpoch_flags (altair : .altair ≤ fork)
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
  rcases processVoluntaryExitRequest_cases computed with rfl | ⟨_, fast⟩ | ⟨_, exit⟩
  · exact .refl _
  · obtain ⟨_, _, found, _, set⟩ := PqDeposits.initiateReserveExit_success fast
    exact .of_sizes (frame_setValidator set found rfl id fun _ => UInt64.le_refl _).flags
      (sameSizes_setValidator set)
  · exact .of_sizes (frame_initiateValidatorExit exit).flags (sameSizes_initiateValidatorExit exit)

/-- A fast exit from the reserve is open only to a validator with no activation epoch. -/
private theorem activationEpoch_of_initiateReserveExit {forkEpoch : Epoch} {index : ValidatorIndex}
    {validator : Validator} (found : getValidator state index = .ok validator)
    (fast : PqDeposits.initiateReserveExit forkEpoch state index = .ok (after, true)) :
    validator.activationEpoch = FAR_FUTURE_EPOCH := by
  -- A replaced validator and a validator with a future activation keep their state.
  have kept (same : PqDeposits.initiateReserveExit forkEpoch state index = .ok (state, false)) :
      False := by
    rw [same] at fast
    cases fast
  by_cases old : PqDeposits.replaced validator = true
  · exact (kept (PqDeposits.initiateReserveExit_replaced found old)).elim
  by_cases far : validator.activationEpoch = FAR_FUTURE_EPOCH
  · exact far
  have assigned : validator.activationEpoch < FAR_FUTURE_EPOCH := by
    have bounded : validator.activationEpoch.toNat < 2 ^ 64 := UInt64.toNat_lt_size _
    have differs : validator.activationEpoch.toNat ≠ 2 ^ 64 - 1 :=
      fun same => far (UInt64.toNat_inj.mp same)
    rw [UInt64.lt_iff_toNat_lt]
    change _ < 2 ^ 64 - 1
    omega
  by_cases future : getCurrentEpoch state < validator.activationEpoch
  · exact (kept (PqDeposits.initiateReserveExit_scheduled found future assigned)).elim
  -- An activation in the current epoch or earlier leaves the reserve.
  have unreplaced : ¬ validator.activationEpoch < validator.activationEligibilityEpoch := by
    simpa [PqDeposits.replaced] using old
  simp [PqDeposits.initiateReserveExit, found, PqDeposits.reserve, isReserveValidator,
    unreplaced, old, UInt64.not_lt.mp future, bind, Except.bind, pure, Except.pure] at fast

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
theorem FlagsWithinActive.of_flagsActive (holds : FlagsActive state) : FlagsWithinActive state :=
  FlagsWithinActive.of_active
    (fun altair j flags found nonzero validator present =>
      (holds altair j flags validator present nonzero).1 found)
    (fun altair j flags found nonzero validator present =>
      (holds altair j flags validator present nonzero).2 found)

/-! ## Exceptions from PQ -/

/-- Flags set only at active validators, outside the positions excepted in each epoch.

`skipPrevious` excepts positions in the previous epoch, and `skipCurrent` in the current one. -/
def FlagsActiveExcept (skipPrevious skipCurrent : Nat → Prop)
    (state : BeaconState preset fork) : Prop :=
  ∀ altair : .altair ≤ fork, ∀ (j : Nat) (flags : ParticipationFlags) (validator : Validator),
    state.validators.data[j]? = some validator → flags ≠ 0 →
      (¬ skipPrevious j → (state.previousEpochParticipation altair).data[j]? = some flags →
        isActiveValidator validator (getPreviousEpoch state)) ∧
      (¬ skipCurrent j → (state.currentEpochParticipation altair).data[j]? = some flags →
        isActiveValidator validator (getCurrentEpoch state))

/-- Flags set only at active validators hold outside any exceptions. -/
theorem FlagsActive.except (holds : FlagsActive state) (skipPrevious skipCurrent : Nat → Prop) :
    FlagsActiveExcept skipPrevious skipCurrent state :=
  fun altair j flags validator present nonzero =>
    ⟨fun _ => (holds altair j flags validator present nonzero).1,
      fun _ => (holds altair j flags validator present nonzero).2⟩

/-- With no position excepted, the flags are set only at active validators. -/
theorem FlagsActiveExcept.flagsActive {skipPrevious skipCurrent : Nat → Prop}
    (holds : FlagsActiveExcept skipPrevious skipCurrent state)
    (previous : ∀ j, ¬ skipPrevious j) (current : ∀ j, ¬ skipCurrent j) : FlagsActive state :=
  fun altair j flags validator present nonzero =>
    ⟨(holds altair j flags validator present nonzero).1 (previous j),
      (holds altair j flags validator present nonzero).2 (current j)⟩

/-- A replaced signer at its handover epoch or later.

From PQ an epoch may refill such a signer with a later activation epoch. -/
def HandedOver (state : BeaconState preset fork) (j : Nat) : Prop :=
  ∃ validator, state.validators.data[j]? = some validator ∧
    PqDeposits.replaced validator = true ∧
    validator.activationEligibilityEpoch ≤ getCurrentEpoch state

/-- The positions that a slot excepts in the previous epoch.

From PQ, when the slot ends an epoch, they are the handed-over signers with a current flag. -/
def SlotExcepted (state after : BeaconState preset fork) (j : Nat) : Prop :=
  .pq ≤ fork ∧ getCurrentEpoch after ≠ getCurrentEpoch state ∧ HandedOver state j ∧
    ∃ (altair : .altair ≤ fork) (flags : ParticipationFlags), flags ≠ 0 ∧
      (state.currentEpochParticipation altair).data[j]? = some flags

/-- At an epoch boundary, an active index with a nonzero current flag stays active at that epoch.

From PQ a handed-over signer is the exception.

Before PQ, `slotActivityKept_of_beforePq` proves it.

From PQ its producer is not published, so the slot theorems take it as a premise. -/
def SlotActivityKept (state after : BeaconState preset fork) : Prop :=
  ∀ (altair : .altair ≤ fork) j (flags : ParticipationFlags),
    getCurrentEpoch after ≠ getCurrentEpoch state → ¬ (.pq ≤ fork ∧ HandedOver state j) →
    flags ≠ 0 → (state.currentEpochParticipation altair).data[j]? = some flags →
    isActiveAt state (getCurrentEpoch state) j = true →
    isActiveAt after (getCurrentEpoch state) j = true

/-- Before PQ, an active index with a nonzero current flag stays active at the epoch that ended. -/
theorem slotActivityKept_of_beforePq (beforePq : fork < .pq)
    (computed : advanceSlot config checks state = .ok after) : SlotActivityKept state after :=
  fun _ j _ _ _ _ _ active => (activeKept_advanceSlot_of_beforePq beforePq computed _
    (getCurrentEpoch_le_activityFixedEpoch state) j).trans active

/-- One slot keeps the flags set only at active validators, at every fork, with one exception.

At the end of an epoch the current flags become the previous ones, and the current ones start unset.

The validators active at the epoch that ends stay active at it.

From PQ a refill may move a handed-over signer.

A slot that does not end an epoch keeps every flag and every validator. -/
theorem FlagsActive.of_advanceSlot_except (holds : FlagsActive state)
    (kept : SlotActivityKept state after)
    (computed : advanceSlot config checks state = .ok after) :
    FlagsActiveExcept (SlotExcepted state after) (fun _ => False) after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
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
    have changed : getCurrentEpoch run.result ≠ getCurrentEpoch state := fun eq => by
      have epochs := congrArg UInt64.toNat eq
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat] at epochs
      exact Nat.succ_ne_self _
        ((nextSlot_epoch_of_boundary run.next_toNat boundary).symm.trans epochs)
    obtain ⟨moved, unset⟩ := processEpoch_flags altair epochOk nonzero inside
    refine ⟨fun outside found => ?_, fun _ found => absurd found unset⟩
    obtain ⟨old, inside'⟩ := moved found
    have active := holds.current_at old nonzero inside'
    -- Outside the exception the slot keeps activity at this position.
    have activity := kept altair j flags changed (fun ⟨pq, handed⟩ =>
      outside ⟨pq, changed, handed, altair, flags, nonzero, old⟩) nonzero old active
    rw [previous]
    simpa [isActiveAt, present] using activity
  · rw [AdvanceSlotRun.result, same] at present ⊢
    have epoch : computeEpochAtSlot preset run.next = computeEpochAtSlot preset state.slot := by
      unfold computeEpochAtSlot
      rw [← UInt64.toNat_inj, UInt64.toNat_div, UInt64.toNat_div]
      exact nextSlot_epoch_of_inside run.next_toNat notBoundary
    have := holds altair j flags validator present nonzero
    simp only [getPreviousEpoch, getCurrentEpoch] at this ⊢
    rw [epoch]
    exact ⟨fun _ => this.1, fun _ => this.2⟩

/-- Before PQ, one slot keeps the flags set only at active validators. -/
theorem FlagsActive.of_advanceSlot_of_lt_pq (beforePq : fork < .pq)
    (holds : FlagsActive state)
    (computed : advanceSlot config checks state = .ok after) : FlagsActive after :=
  (holds.of_advanceSlot_except (slotActivityKept_of_beforePq beforePq computed)
    computed).flagsActive (fun _ excepted => Nat.not_le_of_lt beforePq excepted.1) (fun _ => id)

/-- One slot keeps the flags set only at active validators, at every fork.

No handed-over signer may have a current flag. -/
theorem FlagsActive.of_advanceSlot_of_unflagged (holds : FlagsActive state)
    (kept : SlotActivityKept state after)
    (unflagged : ∀ (_ : .pq ≤ fork) (altair : .altair ≤ fork) (j : Nat)
      (flags : ParticipationFlags), HandedOver state j →
        (state.currentEpochParticipation altair).data[j]? = some flags →
        flags = 0)
    (computed : advanceSlot config checks state = .ok after) : FlagsActive after :=
  (holds.of_advanceSlot_except kept computed).flagsActive
    (fun _ ⟨pq, _, handed, altair, flags, nonzero, found⟩ =>
      nonzero (unflagged pq altair _ flags handed found))
    (fun _ => id)

/-- A block keeps the flags set only at active validators.

Its attestations set flags only at members of a committee of the previous or the current epoch. -/
theorem FlagsActive.of_processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} (holds : FlagsActive state)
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
  -- The attestations set flags only at active positions.
  have votes : VoteStep slashingsDone attested :=
    foldlM_ok_rel VoteStep VoteStep.refl VoteStep.trans
      (fun _ _ _ ok => voteStep_processAttestation ok) attestedOk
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
    (computed : getPendingAttestingIndices state attestation = .ok attesters)
    {attester : ValidatorIndex} (mem : attester ∈ attesters) :
    isActiveAt state (computeEpochAtSlot preset attestation.data.slot) attester.toNat = true := by
  simp only [getPendingAttestingIndices, bind_ok_iff] at computed
  obtain ⟨_, committeeOk, listedOk⟩ := computed
  exact isActiveAt_of_getBeaconCommittee committeeOk (mem_of_committeeAttesters listedOk mem)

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
      · have active := isActiveAt_of_getPendingAttestingIndices attestersOk chosen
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

/-- An upgrade keeps the flags set only at active validators.

The upgrade to Altair sets flags only at the attesters of the previous-epoch pending attestations.

The pending attestations must be well formed, which puts their slots in the previous epoch.

The upgrade must end before PQ.

The upgrade to PQ keeps the flags of a validator whose activation it removes. -/
theorem FlagsActive.of_upgradeNext_of_lt_pq {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (beforePq : post.val.fork < .pq)
    (holds : FlagsActive pre.state) (wellFormed : PendingWellFormed pre.state)
    (computed : upgradeNext config checks pre = .ok post) : FlagsActive post.val.state := by
  have kept := activeKept_upgradeNext computed beforePq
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
    exact holds.of_upgrade (show Fork.altair ≤ .altair by decide) kept slot
      (Nat.le_refl _) (fun _ => kept_of_eq rfl)
      (fun _ => kept_of_eq rfl)
  | bellatrix =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact holds.of_upgrade (show Fork.altair ≤ .bellatrix by decide) kept slot
      (Nat.le_refl _) (fun _ => kept_of_eq rfl)
      (fun _ => kept_of_eq rfl)
  | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact holds.of_upgrade (show Fork.altair ≤ .shapella by decide) kept slot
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
    exact holds.of_upgrade (show Fork.altair ≤ .dencun by decide) kept slot
      (Nat.le_of_eq sizes)
      (fun _ i flags found => ((frame.flags (by decide) i flags).1 found).imp_right And.left)
      (fun _ i flags found => ((frame.flags (by decide) i flags).2 found).imp_right And.left)
  | pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨after, afterOk, rfl⟩ := computed
    have validators := (upgradeToFulu_spec afterOk).1
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at afterOk
    obtain ⟨_, -, rfl⟩ := afterOk
    exact holds.of_upgrade (show Fork.altair ≤ .pectra by decide) kept slot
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
    exact holds.of_upgrade (show Fork.altair ≤ .fusaka by decide) kept slot
      (Nat.le_of_eq (by rw [validators]))
      (fun _ => kept_of_eq rfl) (fun _ => kept_of_eq rfl)
  | glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨after, afterOk, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp afterOk
    have lists := upgradeHezeFields_lists (config := config) pre
    exact holds.of_upgrade (show Fork.altair ≤ .glamsterdam by decide) kept slot
      (Nat.le_of_eq (by rw [lists.1]))
      (fun _ => kept_of_eq lists.2.2.1) (fun _ => kept_of_eq lists.2.2.2.1)
  | hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, -, rfl⟩ := computed
    exact absurd beforePq (by dsimp only; decide)
  | _ => cases computed

/-- At the upgrade from Heze to PQ, a position whose activation epoch becomes `FAR_FUTURE_EPOCH`.

Its activation epoch was finite before. -/
def PqDeactivated {f g : Fork} (pre : BeaconState preset f) (post : BeaconState preset g)
    (j : Nat) : Prop :=
  f = .hegota ∧ g = .pq ∧ ∃ v w, pre.validators.data[j]? = some v ∧
    post.validators.data[j]? = some w ∧ v.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
    w.activationEpoch = FAR_FUTURE_EPOCH

/-- At the upgrade from Heze to PQ, a position whose exit epoch moves to an epoch or before.

Its exit epoch was after that epoch before. -/
def PqExitCapped {f g : Fork} (epoch : Epoch) (pre : BeaconState preset f)
    (post : BeaconState preset g) (j : Nat) : Prop :=
  f = .hegota ∧ g = .pq ∧ ∃ v w, pre.validators.data[j]? = some v ∧
    post.validators.data[j]? = some w ∧ epoch < v.exitEpoch ∧ w.exitEpoch ≤ epoch

/-- The upgrade to PQ carries both lists of flags. -/
private theorem upgradeToPq_participation {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    (post.previousEpochParticipation (by decide)).data =
        (pre.previousEpochParticipation (by decide)).data ∧
      (post.currentEpochParticipation (by decide)).data =
        (pre.currentEpochParticipation (by decide)).data := by
  unfold upgradeToPq at ok
  rw [bind_ok_iff] at ok
  obtain ⟨validators, -, ok⟩ := ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, -, _, -, rfl⟩ := ok
    exact ⟨rfl, rfl⟩
  · simp [liftSsz, Except.mapError, bind, Except.bind] at ok

/-- The upgrade to PQ keeps the flags active, except where it ends a flagged activity. -/
private theorem flagsActiveExcept_upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (holds : FlagsActive pre)
    (computed : upgradeToPq config pre = .ok post) (slot : post.slot = pre.slot) :
    FlagsActiveExcept
      (fun j => PqDeactivated pre post j ∨ PqExitCapped (getPreviousEpoch pre) pre post j)
      (fun j => PqDeactivated pre post j ∨ PqExitCapped (getCurrentEpoch pre) pre post j)
      post := by
  have lists := upgradeToPq_participation computed
  obtain ⟨size, spec⟩ := computeValidators_spec (upgradeToPq_validators computed)
  have currentEq : getCurrentEpoch post = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, slot]
  have previousEq : getPreviousEpoch post = getPreviousEpoch pre := by
    simp only [getPreviousEpoch, currentEq]
  -- An epoch at which the old validator is active stays active outside the exceptions.
  have keep (epoch : Epoch) (j : Nat) (v w : Validator)
      (old : pre.validators.data[j]? = some v) (found : post.validators.data[j]? = some w)
      (active : isActiveValidator v epoch = true)
      (outside : ¬ (PqDeactivated pre post j ∨ PqExitCapped epoch pre post j)) :
      isActiveValidator w epoch = true := by
    obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp old
    obtain ⟨insideNew, rfl⟩ := Array.getElem?_eq_some_iff.mp found
    -- The upgrade keeps the activation epoch or sets it to `FAR_FUTURE_EPOCH`.
    have activation : post.validators.data[j].activationEpoch =
        pre.validators.data[j].activationEpoch ∨
          post.validators.data[j].activationEpoch = FAR_FUTURE_EPOCH := by
      rw [upgradePqValidator_eq (spec j inside insideNew)]
      split <;> (try split) <;> (try split) <;> simp
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active ⊢
    obtain ⟨started, ending⟩ := active
    refine ⟨?_, ?_⟩
    · rcases activation with same | far
      · exact same ▸ started
      · -- A validator with no activation epoch is active at no epoch.
        refine (outside (.inl ⟨rfl, rfl, _, _, old, found, fun unset => ?_, far⟩)).elim
        have bounded := UInt64.toNat_lt_size pre.validators.data[j].exitEpoch
        have started' := UInt64.le_iff_toNat_le.mp started
        have ending' := UInt64.lt_iff_toNat_lt.mp ending
        rw [unset] at started'
        change 2 ^ 64 - 1 ≤ _ at started'
        change _ < 2 ^ 64 at bounded
        omega
    · by_cases capped : post.validators.data[j].exitEpoch ≤ epoch
      · exact (outside (.inr ⟨rfl, rfl, _, _, old, found, ending, capped⟩)).elim
      · exact UInt64.not_le.mp capped
  intro altair j flags w found nonzero
  have inside : j < pre.validators.data.size := by
    rw [← size]
    exact (Array.getElem?_eq_some_iff.mp found).1
  have old := Array.getElem?_eq_getElem inside
  refine ⟨fun outside flagged => ?_, fun outside flagged => ?_⟩
  · rw [show (post.previousEpochParticipation altair).data = _ from lists.1] at flagged
    rw [previousEq]
    exact keep _ j _ w old found ((holds (by decide) j flags _ old nonzero).1 flagged) outside
  · rw [show (post.currentEpochParticipation altair).data = _ from lists.2] at flagged
    rw [currentEq]
    exact keep _ j _ w old found ((holds (by decide) j flags _ old nonzero).2 flagged) outside

/-- An upgrade keeps the flags set only at active validators, at every fork, with one exception.

At the upgrade from Heze to PQ the exceptions are where the upgrade ends the activity of a flag.

There a finite activation epoch becomes `FAR_FUTURE_EPOCH`.

Or there an exit epoch moves to the epoch of the flag or before.

Every other upgrade has no exception. -/
theorem FlagsActive.of_upgradeNext_except {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : FlagsActive pre.state) (wellFormed : PendingWellFormed pre.state)
    (computed : upgradeNext config checks pre = .ok post) :
    FlagsActiveExcept
      (fun j => PqDeactivated pre.state post.val.state j ∨
        PqExitCapped (getPreviousEpoch pre.state) pre.state post.val.state j)
      (fun j => PqDeactivated pre.state post.val.state j ∨
        PqExitCapped (getCurrentEpoch pre.state) pre.state post.val.state j)
      post.val.state := by
  by_cases beforePq : post.val.fork < .pq
  · exact (FlagsActive.of_upgradeNext_of_lt_pq beforePq holds wellFormed computed).except _ _
  have slot := (upgradeFrame_upgradeNext computed).slot
  obtain ⟨fork, pre⟩ := pre
  cases fork
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact flagsActiveExcept_upgradeToPq holds upgraded slot
  -- Every other upgrade ends before PQ.
  case phase0 | dencun | pectra | fusaka | glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    exact absurd beforePq (by dsimp only; decide)
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact absurd beforePq (by dsimp only; decide)
  all_goals cases computed

/-- The upgrades due at a slot keep the flags set only at active validators.

The pending attestations before them must be well formed, and the upgrades must end before PQ. -/
theorem FlagsActive.of_processUpgrades_of_lt_pq {forked after : ForkedBeaconState preset}
    (beforePq : after.fork < .pq)
    (holds : FlagsActive forked.state) (wellFormed : PendingWellFormed forked.state)
    (computed : processUpgrades config checks forked = .ok after) : FlagsActive after.state :=
  (processUpgrades_induction
    (property := fun forked => forked.fork < .pq →
      FlagsActive forked.state ∧ PendingWellFormed forked.state)
    (fun {_ post} held stepOk early =>
      ⟨FlagsActive.of_upgradeNext_of_lt_pq early (held (Nat.lt_trans post.2 early)).1
        (held (Nat.lt_trans post.2 early)).2 stepOk,
      PendingWellFormed.of_altair (upgradeNext_altair stepOk).1 _⟩)
    (fun _ => ⟨holds, wellFormed⟩) computed beforePq).1

/-- One step of a chain keeps the flags set only at active validators.

The pending attestations of the state before must be well formed, and the step must end before PQ.
-/
theorem ChainStep.flagsActive_of_lt_pq {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) (beforePq : after.fork < .pq)
    (holds : FlagsActive forked.state)
    (wellFormed : PendingWellFormed forked.state) : FlagsActive after.state := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    exact FlagsActive.of_processUpgrades_of_lt_pq (forked := ⟨_, advanced⟩) beforePq
      (FlagsActive.of_advanceSlot_of_lt_pq (Nat.lt_of_le_of_lt
        (processUpgrades_fork_le (forked := ⟨_, advanced⟩) upgraded) beforePq) holds advancedOk)
      (wellFormed.of_advanceSlot advancedOk) upgraded
  | block _ _ _ computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    exact holds.of_processBlock blockRun.processedOk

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

/-- A run of steps of a chain keeps the flags set only at active validators.

The pending attestations at its start must be well formed.

The least inclusion delay must be positive; it is one slot on mainnet and minimal.

The run must end before PQ. -/
theorem flagsActive_of_chainSteps_of_lt_pq
    (delay : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (beforePq : last.fork < .pq)
    (holds : FlagsActive first.state) (wellFormed : PendingWellFormed first.state) :
    FlagsActive last.state := by
  induction steps with
  | refl => exact holds
  | tail before step held =>
    exact ChainStep.flagsActive_of_lt_pq step beforePq
      (held (Nat.lt_of_le_of_lt step.fork_le beforePq))
      (pendingWellFormed_of_chainSteps delay before wellFormed)

/-! ## The steps at every fork, outside the flags whose activity they end -/

/-- A position where a step leaves a set flag of the previous epoch on an inactive validator.

The position was active at the epoch of the flag before the step, and is not after it. -/
def PreviousLoss {f g : Fork} (s : BeaconState preset f) (t : BeaconState preset g) (j : Nat) :
    Prop :=
  ∃ (altair : .altair ≤ g) (flags : ParticipationFlags), flags ≠ 0 ∧
    (t.previousEpochParticipation altair).data[j]? = some flags ∧
    isActiveAt s (getPreviousEpoch t) j = true ∧ isActiveAt t (getPreviousEpoch t) j = false

/-- A position where a step leaves a set flag of the current epoch on an inactive validator.

The position was active at the epoch of the flag before the step, and is not after it. -/
def CurrentLoss {f g : Fork} (s : BeaconState preset f) (t : BeaconState preset g) (j : Nat) :
    Prop :=
  ∃ (altair : .altair ≤ g) (flags : ParticipationFlags), flags ≠ 0 ∧
    (t.currentEpochParticipation altair).data[j]? = some flags ∧
    isActiveAt s (getCurrentEpoch t) j = true ∧ isActiveAt t (getCurrentEpoch t) j = false

/-- Wider exceptions keep the flags active outside them. -/
theorem FlagsActiveExcept.mono {skipPrevious skipCurrent widerPrevious widerCurrent : Nat → Prop}
    (holds : FlagsActiveExcept skipPrevious skipCurrent state)
    (previous : ∀ j, skipPrevious j → widerPrevious j)
    (current : ∀ j, skipCurrent j → widerCurrent j) :
    FlagsActiveExcept widerPrevious widerCurrent state :=
  fun altair j flags validator present nonzero =>
    ⟨fun outside => (holds altair j flags validator present nonzero).1 (outside ∘ previous j),
      fun outside => (holds altair j flags validator present nonzero).2 (outside ∘ current j)⟩

/-- A flag of the previous epoch outside the losses of a step sits at an active validator. -/
private theorem isActiveValidator_of_not_previousLoss {f g : Fork} {s : BeaconState preset f}
    {t : BeaconState preset g} {altair : .altair ≤ g} {j : Nat} {flags : ParticipationFlags}
    (found : (t.previousEpochParticipation altair).data[j]? = some flags) (nonzero : flags ≠ 0)
    (active : isActiveAt s (getPreviousEpoch t) j = true) (outside : ¬ PreviousLoss s t j)
    {w : Validator} (present : t.validators.data[j]? = some w) :
    isActiveValidator w (getPreviousEpoch t) = true := by
  have kept : isActiveAt t (getPreviousEpoch t) j = true := by
    cases now : isActiveAt t (getPreviousEpoch t) j
    · exact absurd ⟨altair, flags, nonzero, found, active, now⟩ outside
    · rfl
  simpa [isActiveAt, present] using kept

/-- A flag of the current epoch outside the losses of a step sits at an active validator. -/
private theorem isActiveValidator_of_not_currentLoss {f g : Fork} {s : BeaconState preset f}
    {t : BeaconState preset g} {altair : .altair ≤ g} {j : Nat} {flags : ParticipationFlags}
    (found : (t.currentEpochParticipation altair).data[j]? = some flags) (nonzero : flags ≠ 0)
    (active : isActiveAt s (getCurrentEpoch t) j = true) (outside : ¬ CurrentLoss s t j)
    {w : Validator} (present : t.validators.data[j]? = some w) :
    isActiveValidator w (getCurrentEpoch t) = true := by
  have kept : isActiveAt t (getCurrentEpoch t) j = true := by
    cases now : isActiveAt t (getCurrentEpoch t) j
    · exact absurd ⟨altair, flags, nonzero, found, active, now⟩ outside
    · rfl
  simpa [isActiveAt, present] using kept

/-- A set flag of the previous epoch outside the exceptions marks a position active at it. -/
private theorem FlagsActiveExcept.previous_at {skipPrevious skipCurrent : Nat → Prop}
    (holds : FlagsActiveExcept skipPrevious skipCurrent state) {altair : .altair ≤ fork}
    {j : Nat} {flags : ParticipationFlags} (outside : ¬ skipPrevious j)
    (found : (state.previousEpochParticipation altair).data[j]? = some flags)
    (nonzero : flags ≠ 0) (inside : j < state.validators.data.size) :
    isActiveAt state (getPreviousEpoch state) j = true := by
  have present := Array.getElem?_eq_getElem inside
  simpa [isActiveAt, present] using (holds altair j flags _ present nonzero).1 outside found

/-- A set flag of the current epoch outside the exceptions marks a position active at it. -/
private theorem FlagsActiveExcept.current_at {skipPrevious skipCurrent : Nat → Prop}
    (holds : FlagsActiveExcept skipPrevious skipCurrent state) {altair : .altair ≤ fork}
    {j : Nat} {flags : ParticipationFlags} (outside : ¬ skipCurrent j)
    (found : (state.currentEpochParticipation altair).data[j]? = some flags)
    (nonzero : flags ≠ 0) (inside : j < state.validators.data.size) :
    isActiveAt state (getCurrentEpoch state) j = true := by
  have present := Array.getElem?_eq_getElem inside
  simpa [isActiveAt, present] using (holds altair j flags _ present nonzero).2 outside found

/-- The exceptions after one slot, from those before it.

Inside an epoch they stay.

At the end of an epoch the current exceptions and the slot's losses become the previous ones.

No current flag is then excepted. -/
def slotExceptions (s t : BeaconState preset fork) (skipPrevious skipCurrent : Nat → Prop) :
    (Nat → Prop) × (Nat → Prop) :=
  if getCurrentEpoch t = getCurrentEpoch s then (skipPrevious, skipCurrent)
  else (fun j => skipCurrent j ∨ PreviousLoss s t j, fun _ => False)

/-- Inside an epoch a slot keeps the exceptions. -/
theorem slotExceptions_of_same {s t : BeaconState preset fork}
    {skipPrevious skipCurrent : Nat → Prop}
    (same : getCurrentEpoch t = getCurrentEpoch s) :
    slotExceptions s t skipPrevious skipCurrent = (skipPrevious, skipCurrent) := by
  simp only [slotExceptions, same, ↓reduceIte]

/-- At the end of an epoch a slot drops the previous exceptions and moves the current ones.

So an exception lasts through at most two ends of an epoch, unless a later step makes it again. -/
theorem slotExceptions_of_rotation {s t : BeaconState preset fork}
    {skipPrevious skipCurrent : Nat → Prop} (changed : getCurrentEpoch t ≠ getCurrentEpoch s) :
    slotExceptions s t skipPrevious skipCurrent =
      (fun j => skipCurrent j ∨ PreviousLoss s t j, fun _ => False) := by
  simp only [slotExceptions, changed, ↓reduceIte]

/-- One slot keeps the flags set only at active validators, at every fork, outside the exceptions.

These are the exceptions before it, moved by `slotExceptions`. -/
theorem FlagsActiveExcept.of_advanceSlot {skipPrevious skipCurrent : Nat → Prop}
    (holds : FlagsActiveExcept skipPrevious skipCurrent state)
    (computed : advanceSlot config checks state = .ok after) :
    FlagsActiveExcept (slotExceptions state after skipPrevious skipCurrent).1
      (slotExceptions state after skipPrevious skipCurrent).2 after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochOk := run.epochedOk
  rw [cachedEq] at epochOk
  obtain ⟨boundary, epochOk⟩ | ⟨notBoundary, same⟩ := epochIfLast_cases epochOk
  · -- The new previous epoch is the epoch that ends.
    have previous : getPreviousEpoch run.result = getCurrentEpoch state := by
      apply UInt64.toNat_inj.mp
      rw [getPreviousEpoch_toNat, getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact (congrArg (· - 1) (nextSlot_epoch_of_boundary run.next_toNat boundary)).trans
        (Nat.add_sub_cancel _ _)
    have changed : getCurrentEpoch run.result ≠ getCurrentEpoch state := fun eq => by
      have epochs := congrArg UInt64.toNat eq
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat] at epochs
      exact Nat.succ_ne_self _
        ((nextSlot_epoch_of_boundary run.next_toNat boundary).symm.trans epochs)
    rw [slotExceptions_of_rotation changed]
    intro altair j flags validator present nonzero
    have inside : j < run.epoched.validators.data.size := (Array.getElem?_eq_some_iff.mp present).1
    obtain ⟨moved, unset⟩ := processEpoch_flags altair epochOk nonzero inside
    refine ⟨fun outside found => ?_, fun _ found => absurd found unset⟩
    obtain ⟨old, inside'⟩ := moved found
    have active := holds.current_at (fun excepted => outside (.inl excepted)) old nonzero inside'
    rw [← previous] at active
    exact isActiveValidator_of_not_previousLoss found nonzero active
      (fun lost => outside (.inr lost)) present
  · have epoch : computeEpochAtSlot preset run.next = computeEpochAtSlot preset state.slot := by
      unfold computeEpochAtSlot
      rw [← UInt64.toNat_inj, UInt64.toNat_div, UInt64.toNat_div]
      exact nextSlot_epoch_of_inside run.next_toNat notBoundary
    rw [slotExceptions_of_same (by simpa [getCurrentEpoch, AdvanceSlotRun.result] using epoch)]
    intro altair j flags validator present nonzero
    rw [AdvanceSlotRun.result, same] at present ⊢
    have := holds altair j flags validator present nonzero
    simp only [getPreviousEpoch, getCurrentEpoch] at this ⊢
    rw [epoch]
    exact this

/-- One slot keeps the flags set only at active validators, at every fork.

At the end of an epoch the exceptions are the losses of the slot.

These are the flags it moves to the previous epoch at a validator that it deactivates there.

Before PQ there are none; from PQ a refill may make one. -/
theorem FlagsActive.of_advanceSlot (holds : FlagsActive state)
    (computed : advanceSlot config checks state = .ok after) :
    FlagsActiveExcept (slotExceptions state after (fun _ => False) (fun _ => False)).1
      (slotExceptions state after (fun _ => False) (fun _ => False)).2 after :=
  (holds.except _ _).of_advanceSlot computed

/-- A block keeps the flags set only at active validators, outside the same exceptions.

A block moves no position and ends no activity, so it adds no exception. -/
theorem FlagsActiveExcept.of_processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} {skipPrevious skipCurrent : Nat → Prop}
    (holds : FlagsActiveExcept skipPrevious skipCurrent state)
    (computed : processBlock config checks engine state block = .ok after) :
    FlagsActiveExcept skipPrevious skipCurrent after := by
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
  -- The attestations set flags only at active positions.
  have votes : VoteStep slashingsDone attested :=
    foldlM_ok_rel VoteStep VoteStep.refl VoteStep.trans
      (fun _ _ _ ok => voteStep_processAttestation ok) attestedOk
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
  refine ⟨fun outside found => ?_, fun outside found => ?_⟩
  · rw [previous]
    refine isActiveValidator_of_activeKept kept (getPreviousEpoch_le state) ?_ present
    obtain ⟨found', inside'⟩ := (tailFrame altair j flags nonzero inside).1 found
    rcases (votes.2.2 altair j flags nonzero).1 found' with old | fresh
    · obtain ⟨old', inside''⟩ := (headFrame altair j flags nonzero (sizes ▸ inside')).1 old
      exact holds.previous_at outside old' nonzero inside''
    · rwa [headPrevious, headKept _ (getPreviousEpoch_le state)] at fresh
  · rw [current]
    refine isActiveValidator_of_activeKept kept (UInt64.le_refl _) ?_ present
    obtain ⟨found', inside'⟩ := (tailFrame altair j flags nonzero inside).2 found
    rcases (votes.2.2 altair j flags nonzero).2 found' with old | fresh
    · obtain ⟨old', inside''⟩ := (headFrame altair j flags nonzero (sizes ▸ inside')).2 old
      exact holds.current_at outside old' nonzero inside''
    · rwa [headCurrent, headKept _ (UInt64.le_refl _)] at fresh

/-- The upgrade to PQ keeps the flags active, outside the flags whose activity it ends. -/
private theorem lossExcepted_upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (holds : FlagsActive pre)
    (computed : upgradeToPq config pre = .ok post) (slot : post.slot = pre.slot) :
    FlagsActiveExcept (PreviousLoss pre post) (CurrentLoss pre post) post := by
  have lists := upgradeToPq_participation computed
  obtain ⟨size, -⟩ := computeValidators_spec (upgradeToPq_validators computed)
  have currentEq : getCurrentEpoch post = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, slot]
  have previousEq : getPreviousEpoch post = getPreviousEpoch pre := by
    simp only [getPreviousEpoch, currentEq]
  intro altair j flags w found nonzero
  have inside : j < pre.validators.data.size := by
    rw [← size]
    exact (Array.getElem?_eq_some_iff.mp found).1
  refine ⟨fun outside flagged => ?_, fun outside flagged => ?_⟩
  · have old : (pre.previousEpochParticipation (by decide)).data[j]? = some flags := by
      rw [show (post.previousEpochParticipation altair).data = _ from lists.1] at flagged
      exact flagged
    have active := holds.previous_at old nonzero inside
    rw [← previousEq] at active
    exact isActiveValidator_of_not_previousLoss flagged nonzero active outside found
  · have old : (pre.currentEpochParticipation (by decide)).data[j]? = some flags := by
      rw [show (post.currentEpochParticipation altair).data = _ from lists.2] at flagged
      exact flagged
    have active := holds.current_at old nonzero inside
    rw [← currentEq] at active
    exact isActiveValidator_of_not_currentLoss flagged nonzero active outside found

/-- An upgrade keeps the flags set only at active validators, at every fork.

The exceptions are the flags whose activity the upgrade ends.

From Heze to PQ such a flag sits at a validator that the upgrade deactivates at the flag's epoch.

Before PQ there are none. -/
theorem FlagsActive.of_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : FlagsActive pre.state) (wellFormed : PendingWellFormed pre.state)
    (computed : upgradeNext config checks pre = .ok post) :
    FlagsActiveExcept (PreviousLoss pre.state post.val.state)
      (CurrentLoss pre.state post.val.state) post.val.state := by
  by_cases beforePq : post.val.fork < .pq
  · exact (FlagsActive.of_upgradeNext_of_lt_pq beforePq holds wellFormed computed).except _ _
  have slot := (upgradeFrame_upgradeNext computed).slot
  obtain ⟨fork, pre⟩ := pre
  cases fork
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact lossExcepted_upgradeToPq holds upgraded slot
  -- Every other upgrade ends before PQ.
  case phase0 | dencun | pectra | fusaka | glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    exact absurd beforePq (by dsimp only; decide)
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact absurd beforePq (by dsimp only; decide)
  all_goals cases computed

/-- No fork comes after PQ. -/
private theorem le_pq (f : Fork) : f ≤ .pq := by
  cases f <;> decide

/-- Each set flag of a state marks a position active, at the epoch of the flag, in another state. -/
private def Sourced {f g : Fork} (s : BeaconState preset f) (x : BeaconState preset g) : Prop :=
  ∀ (altair : .altair ≤ g) (j : Nat) (flags : ParticipationFlags), flags ≠ 0 →
    j < x.validators.data.size →
    ((x.previousEpochParticipation altair).data[j]? = some flags →
      isActiveAt s (getPreviousEpoch x) j = true) ∧
    ((x.currentEpochParticipation altair).data[j]? = some flags →
      isActiveAt s (getCurrentEpoch x) j = true)

/-- An upgrade to PQ carries each set flag at its position. -/
private theorem upgradeNext_flags_of_pq {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (beforePq : ¬ post.val.fork < .pq)
    (altair' : .altair ≤ post.val.fork) (j : Nat) (flags : ParticipationFlags)
    (inside : j < post.val.state.validators.data.size) :
    ∃ altair : .altair ≤ pre.fork, j < pre.state.validators.data.size ∧
      ((post.val.state.previousEpochParticipation altair').data[j]? = some flags →
        (pre.state.previousEpochParticipation altair).data[j]? = some flags) ∧
      ((post.val.state.currentEpochParticipation altair').data[j]? = some flags →
        (pre.state.currentEpochParticipation altair).data[j]? = some flags) := by
  obtain ⟨fork, pre⟩ := pre
  cases fork
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    have lists := upgradeToPq_participation upgraded
    obtain ⟨size, -⟩ := computeValidators_spec (upgradeToPq_validators upgraded)
    refine ⟨(by decide : Fork.altair ≤ .hegota), by rw [← size]; exact inside, fun found => ?_,
      fun found => ?_⟩
    · rw [show (_ : BeaconState preset .pq).previousEpochParticipation altair' =
        _ from rfl, lists.1] at found
      exact found
    · rw [show (_ : BeaconState preset .pq).currentEpochParticipation altair' =
        _ from rfl, lists.2] at found
      exact found
  -- Every other upgrade ends before PQ.
  case phase0 | dencun | pectra | fusaka | glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    exact absurd beforePq (by dsimp only; decide)
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact absurd beforePq (by dsimp only; decide)
  all_goals cases computed

/-- The upgrades due at a slot keep the flags set only at active validators, at every fork.

The exceptions are the flags whose activity the upgrades end. Before PQ there are none. -/
theorem FlagsActive.of_processUpgrades {forked after : ForkedBeaconState preset}
    (holds : FlagsActive forked.state) (wellFormed : PendingWellFormed forked.state)
    (computed : processUpgrades config checks forked = .ok after) :
    FlagsActiveExcept (PreviousLoss forked.state after.state)
      (CurrentLoss forked.state after.state) after.state := by
  -- Before PQ the flags stay active and activity stays; from PQ each flag was active before.
  have kept := processUpgrades_induction
    (property := fun x => x.state.slot = forked.state.slot ∧
      (x.fork < .pq → FlagsActive x.state ∧ PendingWellFormed x.state ∧
        ActiveKept (getCurrentEpoch forked.state) forked.state x.state) ∧
      (.pq ≤ x.fork → Sourced forked.state x.state))
    (fun {pre post} held stepOk => by
      have slot := (upgradeFrame_upgradeNext stepOk).slot.trans held.1
      have early : pre.fork < .pq := Nat.lt_of_lt_of_le post.2 (le_pq _)
      obtain ⟨flagged, formed, active⟩ := held.2.1 early
      have currentEq : getCurrentEpoch pre.state = getCurrentEpoch forked.state := by
        simp only [getCurrentEpoch, held.1]
      refine ⟨slot, fun late => ?_, fun late => ?_⟩
      · refine ⟨FlagsActive.of_upgradeNext_of_lt_pq late flagged formed stepOk,
          PendingWellFormed.of_altair (upgradeNext_altair stepOk).1 _, active.trans ?_⟩
        refine (activeKept_upgradeNext stepOk late).mono ?_
        rw [← currentEq]
        exact getCurrentEpoch_le_activityFixedEpoch _
      · have notEarly : ¬ post.val.fork < .pq := Nat.not_lt_of_le late
        have postCurrent : getCurrentEpoch post.val.state = getCurrentEpoch pre.state := by
          simp only [getCurrentEpoch, (upgradeFrame_upgradeNext stepOk).slot]
        have postPrevious : getPreviousEpoch post.val.state = getPreviousEpoch pre.state := by
          simp only [getPreviousEpoch, postCurrent]
        intro altair' j flags nonzero inside
        obtain ⟨altair, insidePre, previous, current⟩ :=
          upgradeNext_flags_of_pq stepOk notEarly altair' j flags inside
        refine ⟨fun found => ?_, fun found => ?_⟩
        · rw [postPrevious, ← active _ (by rw [← currentEq]; exact getPreviousEpoch_le _) j]
          exact flagged.previous_at (previous found) nonzero insidePre
        · rw [postCurrent, ← active _ (by rw [currentEq]; exact UInt64.le_refl _) j]
          exact flagged.current_at (current found) nonzero insidePre)
    ⟨rfl, fun _ => ⟨holds, wellFormed, ActiveKept.refl _ _⟩,
      fun _ _ j flags nonzero inside =>
        ⟨fun found => holds.previous_at found nonzero inside,
          fun found => holds.current_at found nonzero inside⟩⟩ computed
  by_cases early : after.fork < .pq
  · exact (kept.2.1 early).1.except _ _
  have sourced := kept.2.2 (Nat.le_of_not_lt early)
  intro altair j flags w found nonzero
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  refine ⟨fun outside flagged => ?_, fun outside flagged => ?_⟩
  · exact isActiveValidator_of_not_previousLoss flagged nonzero
      ((sourced altair j flags nonzero inside).1 flagged) outside found
  · exact isActiveValidator_of_not_currentLoss flagged nonzero
      ((sourced altair j flags nonzero inside).2 flagged) outside found

/-- The upgrades due at a slot keep the flags active outside the exceptions, at every fork.

The exceptions before them stay, and the upgrades add their losses.

The flags must all be active before PQ; there are no exceptions there. -/
theorem FlagsActiveExcept.of_processUpgrades {forked after : ForkedBeaconState preset}
    {skipPrevious skipCurrent : Nat → Prop}
    (early : forked.fork < .pq → FlagsActive forked.state)
    (holds : FlagsActiveExcept skipPrevious skipCurrent forked.state)
    (wellFormed : PendingWellFormed forked.state)
    (computed : processUpgrades config checks forked = .ok after) :
    FlagsActiveExcept (fun j => skipPrevious j ∨ PreviousLoss forked.state after.state j)
      (fun j => skipCurrent j ∨ CurrentLoss forked.state after.state j) after.state := by
  by_cases before : forked.fork < .pq
  · exact (FlagsActive.of_processUpgrades (early before) wellFormed computed).mono
      (fun _ lost => .inr lost) (fun _ lost => .inr lost)
  · -- From PQ no upgrade follows.
    have same := processUpgrades_eq_of_fork_le computed
      (Nat.le_trans (le_pq _) (Nat.le_of_not_lt before))
    subst same
    exact holds.mono (fun _ excepted => .inl excepted) (fun _ excepted => .inl excepted)

/-- Before PQ the upgrades due at a slot keep the flags all active. -/
theorem FlagsActive.of_processUpgrades_early {forked after : ForkedBeaconState preset}
    (early : forked.fork < .pq → FlagsActive forked.state)
    (wellFormed : PendingWellFormed forked.state)
    (computed : processUpgrades config checks forked = .ok after) :
    after.fork < .pq → FlagsActive after.state := fun before =>
  FlagsActive.of_processUpgrades_of_lt_pq before
    (early (Nat.lt_of_le_of_lt (processUpgrades_fork_le computed) before)) wellFormed computed

/-- A run of steps of a chain, with the exceptions of the flags that it carries.

The exceptions follow the given steps.

- A slot moves them by `slotExceptions` and adds the losses of the upgrades due after it.
- A block keeps them. -/
inductive FlagsRun (config : Config) (checks : SignatureChecks) (first : ForkedBeaconState preset) :
    ForkedBeaconState preset → (Nat → Prop) → (Nat → Prop) → Prop where
  /-- No step: no exception. -/
  | refl : FlagsRun config checks first first (fun _ => False) (fun _ => False)
  /-- A slot, then the upgrades due at the slot it reaches. -/
  | slot {last after : ForkedBeaconState preset} {advanced : BeaconState preset last.fork}
      {skipPrevious skipCurrent : Nat → Prop}
      (run : FlagsRun config checks first last skipPrevious skipCurrent)
      (advancedOk : advanceSlot config checks last.state = .ok advanced)
      (upgraded : processUpgrades config checks ⟨last.fork, advanced⟩ = .ok after) :
      FlagsRun config checks first after
        (fun j => (slotExceptions last.state advanced skipPrevious skipCurrent).1 j ∨
          PreviousLoss advanced after.state j)
        (fun j => (slotExceptions last.state advanced skipPrevious skipCurrent).2 j ∨
          CurrentLoss advanced after.state j)
  /-- A block at the slot of the state. -/
  | block {fork : Fork} {state after : BeaconState preset fork}
      {skipPrevious skipCurrent : Nat → Prop}
      (run : FlagsRun config checks first ⟨fork, state⟩ skipPrevious skipCurrent)
      (engine : ExecutionEngine preset fork) (signed : SignedBeaconBlock preset fork)
      (validateResult : Bool)
      (computed : applySignedBlock config checks engine state signed validateResult = .ok after) :
      FlagsRun config checks first ⟨fork, after⟩ skipPrevious skipCurrent

/-- A run with its exceptions is a run of steps of the chain. -/
theorem FlagsRun.chainSteps {first last : ForkedBeaconState preset}
    {skipPrevious skipCurrent : Nat → Prop}
    (run : FlagsRun config checks first last skipPrevious skipCurrent) :
    Relation.ReflTransGen (ChainStep config checks) first last := by
  induction run with
  | refl => exact .refl
  | slot _ advancedOk upgraded steps =>
    refine steps.tail (.slot ?_)
    simp only [advanceSlotAcross, advancedOk, upgraded, bind, Except.bind]
  | block _ engine signed validateResult computed steps =>
    exact steps.tail (.block engine signed validateResult computed)

/-- Each run of steps of a chain carries exceptions. -/
theorem FlagsRun.of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last) :
    ∃ skipPrevious skipCurrent, FlagsRun config checks first last skipPrevious skipCurrent := by
  induction steps with
  | refl => exact ⟨_, _, .refl⟩
  | tail _ step held =>
    obtain ⟨_, _, run⟩ := held
    cases step with
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      exact ⟨_, _, run.slot advancedOk upgraded⟩
    | block engine signed validateResult computed =>
      exact ⟨_, _, run.block engine signed validateResult computed⟩

/-- A run of steps of a chain keeps the flags set only at active validators, at every fork.

The exceptions are those that the run carries.

Before PQ there are none.

The pending attestations at its start must be well formed.

The least inclusion delay must be positive; it is one slot on mainnet and minimal. -/
theorem flagsActive_of_chainSteps (delay : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    {first last : ForkedBeaconState preset} {skipPrevious skipCurrent : Nat → Prop}
    (run : FlagsRun config checks first last skipPrevious skipCurrent)
    (holds : FlagsActive first.state) (wellFormed : PendingWellFormed first.state) :
    FlagsActiveExcept skipPrevious skipCurrent last.state := by
  induction run with
  | refl => exact holds.except _ _
  | @slot last after advanced _ _ run advancedOk upgraded held =>
    by_cases early : last.fork < .pq
    · -- Before PQ the flags are all active, and only the upgrades may end an activity.
      have flagged := flagsActive_of_chainSteps_of_lt_pq delay run.chainSteps early holds
        wellFormed
      exact (FlagsActive.of_processUpgrades (forked := ⟨_, advanced⟩)
        (FlagsActive.of_advanceSlot_of_lt_pq early flagged advancedOk)
        ((pendingWellFormed_of_chainSteps delay run.chainSteps wellFormed).of_advanceSlot
          advancedOk) upgraded).mono (fun _ lost => .inr lost) (fun _ lost => .inr lost)
    · -- From PQ no upgrade follows, so the slot is the whole step.
      have same : after = ⟨last.fork, advanced⟩ := processUpgrades_eq_of_fork_le upgraded
        (Nat.le_trans (le_pq _) (Nat.le_of_not_lt early))
      subst same
      exact (held.of_advanceSlot advancedOk).mono (fun _ excepted => .inl excepted)
        (fun _ excepted => .inl excepted)
  | block _ _ _ _ computed held =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    exact held.of_processBlock blockRun.processedOk

/-- One step of a chain keeps the flags set only at active validators, at every fork.

The exceptions are those that the step carries as a run of one step.

The pending attestations of the state before must be well formed. -/
theorem ChainStep.flagsActive {forked after : ForkedBeaconState preset}
    (step : ChainStep config checks forked after) (holds : FlagsActive forked.state)
    (wellFormed : PendingWellFormed forked.state) :
    ∃ skipPrevious skipCurrent, FlagsRun config checks forked after skipPrevious skipCurrent ∧
      FlagsActiveExcept skipPrevious skipCurrent after.state := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    refine ⟨_, _, FlagsRun.refl.slot advancedOk upgraded, ?_⟩
    by_cases early : forked.fork < .pq
    · exact (FlagsActive.of_processUpgrades (forked := ⟨_, advanced⟩)
        (FlagsActive.of_advanceSlot_of_lt_pq early holds advancedOk)
        (wellFormed.of_advanceSlot advancedOk) upgraded).mono (fun _ lost => .inr lost)
        (fun _ lost => .inr lost)
    · have same : after = ⟨forked.fork, advanced⟩ := processUpgrades_eq_of_fork_le upgraded
        (Nat.le_trans (le_pq _) (Nat.le_of_not_lt early))
      subst same
      exact ((holds.except _ _).of_advanceSlot advancedOk).mono (fun _ excepted => .inl excepted)
        (fun _ excepted => .inl excepted)
  | block engine signed validateResult computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    exact ⟨_, _, FlagsRun.refl.block engine signed validateResult computed,
      (holds.except _ _).of_processBlock blockRun.processedOk⟩

end EthLib.Consensus
