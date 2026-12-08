module

public import EthLib.Consensus.Proofs.HonestBlockAttestations
public import EthLib.Consensus.Proofs.Transition.AttestationAccepted
public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.ActiveKept

/-!
# Proofs: the attestation step of an emitted PQ group

From PQ the honest collector `computeBlockAttestations` emits one attestation per group of
eligible single attestations, read on the state before the operations of a block.

The attestation step of the block reads that attestation on its own input: the state after the
slashings and the earlier attestations. This file carries the reads of the group to that input,
and proves the step accepted, with the timely target flag for each member.

* `AttesterReadsKept.of_frames`: the reads are kept when the committees of the epoch, the count of
  a slot, the fork versions, the genesis root and the PQ registrations are.
* `attesterReadsKept_operationsPrefix`: the slashings and the earlier attestations of a block
  keep those reads, at each epoch up to the current one.
* `processAttestation_collectedGroup`: the step accepts an emitted group on a state with those
  reads. Each member then holds the timely target flag, when the target root of the data is the
  root that the state holds for the target epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset}

/-- The reads of the collector at an epoch are kept between two states that keep the committees
of its slots, the count of committees of a slot, the fork versions, the genesis root and the PQ
registrations. -/
theorem AttesterReadsKept.of_frames {config : Config} {epoch : Epoch}
    {s t : BeaconState preset .pq} (committees : CommitteesKept epoch s t)
    (count : getCommitteeCountPerSlot t epoch = getCommitteeCountPerSlot s epoch)
    (forkVersions : t.forkVersions = s.forkVersions)
    (genesisValidatorsRoot : t.genesisValidatorsRoot = s.genesisValidatorsRoot)
    (registrations : PqRegistrationsKept s t) : AttesterReadsKept config epoch s t where
  committees := committees
  count := count
  domain _ := by simp only [getDomain, forkVersions, genesisValidatorsRoot, Option.getD_some]
  registrations := registrations

/-- From PQ, the attestation step accepts a group that the collector emitted on the state before
operations, on its own input `t` that keeps the reads of the epoch of the data.

The step premises on `t` are those of `processAttestation_exists_ok`, without its committee and
signature checks, which the group discharges. The preset has a committee position per slot and
a signature cap within the attesters of an attestation, and the data index is below 2.

The attesting indices are the members' attesters, in order of index. Each member then holds the
timely target flag in the epoch of the target, when the root matches. -/
theorem processAttestation_collectedGroup {budget scoreBound : Nat} {config : Config}
    {checks : SignatureChecks} {s t : BeaconState preset .pq}
    {singles : List SingleAttestationPq} {data : AttestationData}
    {members : List SingleAttestationPq} {a : Attestation preset .pq} (parentSlot : Slot)
    (group : CollectedGroup config checks s singles data members a)
    (kept : AttesterReadsKept config (computeEpochAtSlot preset data.slot) s t)
    (positions : 0 < preset.MAX_COMMITTEES_PER_SLOT.toNat)
    (signatureBudget : preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ≤
      preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat)
    (few : members.length ≤ preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat)
    (payload : data.index < 2)
    (roots : preset.RootsReachPreviousEpoch)
    (gloasRoots : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (slotRoom : t.slot.toNat + preset.SLOTS_PER_HISTORICAL_ROOT.toNat < 2 ^ 64)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (scaled : preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat < 2 ^ 64)
    (holds : WithinBudget budget scoreBound t)
    (participation : ParticipationMatches t)
    (room : budget + t.validators.data.size * (64 * preset.baseRewardCeiling) < 2 ^ 64)
    (pqRoom : BaseRewardRoom config t)
    (recent : data.target.epoch = getPreviousEpoch t ∨ data.target.epoch = getCurrentEpoch t)
    (slotEpoch : data.target.epoch = computeEpochAtSlot preset data.slot)
    (past : data.slot.toNat < t.slot.toNat)
    (early : data.slot.toNat + preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat ≤ t.slot.toNat)
    (source : data.source = if data.target.epoch = getCurrentEpoch t then
        t.currentJustifiedCheckpoint
      else t.previousJustifiedCheckpoint)
    (payloadIndex : isAttestationSameSlot t data = .ok true → data.index = 0)
    (paid : PaymentRoom t)
    (proposer : ∃ index, getBeaconProposerIndex t = .ok index ∧
      index.toNat < t.validators.data.size) :
    ∃ after, processAttestation config checks t parentSlot a = .ok after ∧
      getAttestingIndices t a =
        .ok ((members.mergeSort fun a b => a.attesterIndex ≤ b.attesterIndex).map
          (·.attesterIndex)) ∧
      (getBlockRoot t data.target.epoch = .ok data.target.root →
        ∀ m ∈ members, TargetFlagAt (recentParticipation after (by decide)
          (data.target.epoch == getCurrentEpoch t)) m.attesterIndex.toNat) := by
  have sameData := group.1
  obtain ⟨committeesOk, indicesOk, valid⟩ :=
    (group.transport kept).reads holds.within positions signatureBudget few slotEpoch payload
  obtain ⟨after, processed, flags⟩ := processAttestation_exists_ok (by decide) parentSlot roots
    (fun _ => gloasRoots) slotRoom increment scaled holds participation room (fun _ => pqRoom)
    (sameData ▸ recent) (sameData ▸ slotEpoch) (sameData ▸ past) (sameData ▸ early)
    (fun before => absurd before (by decide)) committeesOk (sameData ▸ source)
    (fun _ same => sameData ▸ payloadIndex (sameData ▸ same)) paid valid proposer
  refine ⟨after, processed, indicesOk, fun rooted m mIn => ?_⟩
  have flag := flags _ indicesOk (sameData ▸ rooted) m.attesterIndex
    (List.mem_map.mpr ⟨m, List.mem_mergeSort.mpr mIn, rfl⟩)
  rwa [sameData] at flag

/-! ## The reads kept through the operations before an attestation -/

section Prefix

variable {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- A step that keeps the activation and eligibility epochs of each validator it had: a copy of
the private `MarksKept` of `Transition/ActiveKept.lean`, with its lemmas for the steps before the
attestations of a block.
Validators it adds may have any epochs. -/
private def Marks (state after : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v →
    ∃ w, after.validators.data[i]? = some w ∧ w.activationEpoch = v.activationEpoch ∧
      w.activationEligibilityEpoch = v.activationEligibilityEpoch

private theorem Marks.refl (state : BeaconState preset fork) : Marks state state :=
  fun _ v found => ⟨v, found, rfl, rfl⟩

private theorem Marks.trans {first second third : BeaconState preset fork}
    (one : Marks first second) (two : Marks second third) : Marks first third := by
  intro i v found
  obtain ⟨m, middle, a, e⟩ := one i v found
  obtain ⟨w, last, a', e'⟩ := two i m middle
  exact ⟨w, last, a'.trans a, e'.trans e⟩

private theorem Marks.of_data
    (same : after.validators.data = state.validators.data := by rfl) : Marks state after :=
  fun _ v found => ⟨v, by rw [same]; exact found, rfl, rfl⟩

private theorem Marks.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s x s', step s x = .ok s' → Marks s s') {items : List α}
    (computed : items.foldlM step state = .ok after) : Marks state after :=
  foldlM_ok_invariant (Marks state) (fun _ _ _ before ok => before.trans (keeps _ _ _ ok))
    (Marks.refl state) computed

private theorem Marks.setValidatorAt {index : Nat} {validator old : Validator}
    (found : getValidatorAt state index = .ok old)
    (set : state.setValidatorAt index validator = .ok after)
    (activation : validator.activationEpoch = old.activationEpoch)
    (eligibility : validator.activationEligibilityEpoch = old.activationEligibilityEpoch) :
    Marks state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : state.validators.data[index] = old := by simpa [getValidatorAt, inside] using found
  intro j v read
  by_cases same : j = index
  · subst same
    obtain rfl : v = old := by simpa [Array.getElem?_eq_getElem inside, oldEq] using read.symm
    exact ⟨validator, by
      simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, inside],
      activation, eligibility⟩
  · refine ⟨v, ?_, rfl, rfl⟩
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
      Array.getElem?_set, Ne.symm same, ↓reduceIte]
    exact read

private theorem Marks.setValidator {index : ValidatorIndex} {validator old : Validator}
    (found : getValidator state index = .ok old)
    (set : state.setValidator index validator = .ok after)
    (activation : validator.activationEpoch = old.activationEpoch)
    (eligibility : validator.activationEligibilityEpoch = old.activationEligibilityEpoch) :
    Marks state after :=
  Marks.setValidatorAt (by rwa [← getValidator_eq_getValidatorAt])
    (by rwa [← setValidator_eq_setValidatorAt]) activation eligibility

private theorem Marks.push {validator : Validator}
    (added : after.validators.data = state.validators.data.push validator) :
    Marks state after := by
  intro j v before
  have inside := (Array.getElem?_eq_some_iff.mp before).1
  refine ⟨v, ?_, rfl, rfl⟩
  rw [added, Array.getElem?_push_lt inside, ← Array.getElem?_eq_getElem inside]
  exact before

private theorem marks_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance state index delta = .ok after) : Marks state after :=
  Marks.of_data (congrArg (·.data) (increaseBalance_validators computed))

private theorem marks_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance state index delta = .ok after) : Marks state after :=
  Marks.of_data (congrArg (·.data) (decreaseBalance_validators computed))

private theorem marks_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config state index = .ok after) : Marks state after := by
  obtain ⟨old, read, unchanged | ⟨-, queued, exitEpoch, withdrawable, queue, -, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · rw [unchanged.2]
    exact Marks.refl _
  · have same := (exitQueue_validators_removed queue).1
    have found : getValidator queued index = .ok old :=
      (getValidator_of_validators_eq same index).trans read
    exact (Marks.of_data (congrArg (·.data) same) : Marks state queued).trans
      (Marks.setValidator found set rfl rfl)

private theorem marks_slashValidator {slashedIndex : ValidatorIndex}
    {whistleblowerIndex : Option ValidatorIndex}
    (computed : slashValidator config state slashedIndex whistleblowerIndex = .ok after) :
    Marks state after := by
  obtain ⟨run, done⟩ := slashValidator_ok computed
  refine (marks_initiateValidatorExit run.exitedOk).trans <|
    (Marks.setValidator
      (validator := { run.validator with slashed := true, withdrawableEpoch := _ })
      run.validatorOk run.markedOk rfl rfl).trans <|
    (Marks.of_data :
      Marks run.marked { run.marked with slashings := run.slashings }).trans <|
    (marks_decreaseBalance run.loweredOk).trans <|
    (marks_increaseBalance run.raisedOk).trans <|
    (marks_increaseBalance run.lastOk).trans ?_
  rw [done, run.result_writes]
  exact Marks.refl _

private theorem marks_processProposerSlashing {slashing : ProposerSlashing fork}
    (computed : processProposerSlashing config checks state slashing = .ok after) :
    Marks state after :=
  marks_slashValidator (slashValidator_of_processProposerSlashing computed)

private theorem marks_processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (computed : processAttesterSlashing config checks state slashing = .ok after) :
    Marks state after :=
  foldlM_slashIfSlashable_rel Marks Marks.refl .trans
    (fun _ _ slashed => marks_slashValidator slashed)
    (foldlM_slashIfSlashable_of_processAttesterSlashing computed)

private theorem marks_processAttestation {attestation : Attestation preset fork}
    {parentSlot : Slot}
    (computed : processAttestation config checks state parentSlot attestation = .ok after) :
    Marks state after :=
  Marks.of_data (by rw [(processAttestation_registry computed).1])

/-- Two states of one fork with the same activity up to an epoch, and the same activation and
eligibility epochs at each validator of the first, agree on the active indices up to it. -/
private theorem forkActiveKept_of_marks {bound : Epoch} (active : ActiveKept bound state after)
    (marks : Marks state after) : ForkActiveKept bound state after := by
  intro epoch le position
  have same := active epoch le position
  simp only [isActiveAt] at same
  unfold isActiveAtFork
  cases found : state.validators.data[position]? with
  | none =>
    rw [found] at same
    cases later : after.validators.data[position]? with
    | none => rfl
    | some w =>
      rw [later] at same
      simp only [Option.map_some, Option.getD_some, Option.map_none, Option.getD_none] at same ⊢
      unfold isActiveValidatorAtFork
      split <;> simp [same]
  | some v =>
    obtain ⟨w, later, a, e⟩ := marks position v found
    rw [found, later] at same
    rw [later]
    simp only [Option.map_some, Option.getD_some] at same ⊢
    unfold isActiveValidatorAtFork
    rw [a, e, same]


/-- A fold of steps that each keep a reflexive and transitive relation keeps it. -/
private theorem foldlM_rel {R : BeaconState preset .pq → BeaconState preset .pq → Prop}
    (refl : ∀ s, R s s) (trans : ∀ {a b c}, R a b → R b c → R a c) {α ε : Type}
    {step : BeaconState preset .pq → α → Except ε (BeaconState preset .pq)}
    (kept : ∀ s x s', step s x = .ok s' → R s s') {items : List α}
    {s t : BeaconState preset .pq} (computed : items.foldlM step s = .ok t) : R s t :=
  foldlM_ok_invariant (R s) (fun _ _ _ before ok => trans before (kept _ _ _ ok)) (refl s)
    computed

/-- The proposer slashings, the attester slashings and the earlier attestations of a block keep
the reads of the collector at each epoch up to the current one.

The state `s` is the state before the operations, and `t` the input of the next attestation.
Only these folds succeed; the rest of the block need not. -/
theorem attesterReadsKept_operationsPrefix {parentSlot : Slot}
    {proposerSlashings : List (ProposerSlashing .pq)}
    {attesterSlashings : List (AttesterSlashing preset .pq)}
    {attestations : List (Attestation preset .pq)} {s u v t : BeaconState preset .pq}
    (proposers : proposerSlashings.foldlM (processProposerSlashing config checks) s = .ok u)
    (attesters : attesterSlashings.foldlM (processAttesterSlashing config checks) u = .ok v)
    (earlier : attestations.foldlM (processAttestation config checks · parentSlot ·) v = .ok t)
    {epoch : Epoch} (atMost : epoch ≤ getCurrentEpoch s) :
    AttesterReadsKept config epoch s t := by
  have keeps : StepKeeps s t :=
    (foldlM_rel StepKeeps.refl StepKeeps.trans
      (fun _ _ _ ok => stepKeeps_processProposerSlashing ok) proposers).trans <|
    (foldlM_rel StepKeeps.refl StepKeeps.trans
      (fun _ _ _ ok => stepKeeps_processAttesterSlashing ok) attesters).trans <|
    foldlM_rel StepKeeps.refl StepKeeps.trans
      (fun _ _ _ ok => stepKeeps_processAttestation ok) earlier
  have marks : Marks s t :=
    (foldlM_rel Marks.refl Marks.trans
      (fun _ _ _ ok => marks_processProposerSlashing ok) proposers).trans <|
    (foldlM_rel Marks.refl Marks.trans
      (fun _ _ _ ok => marks_processAttesterSlashing ok) attesters).trans <|
    foldlM_rel Marks.refl Marks.trans (fun _ _ _ ok => marks_processAttestation ok) earlier
  have inputs : PayloadInputs s t :=
    (PayloadInputs.foldlM (fun _ _ _ ok => payloadInputs_processProposerSlashing ok)
      proposers).trans <|
    (PayloadInputs.foldlM (fun _ _ _ ok => payloadInputs_processAttesterSlashing ok)
      attesters).trans <|
    PayloadInputs.foldlM (fun _ _ _ ok => payloadInputs_processAttestation ok) earlier
  have frame : Frame s t :=
    (foldlM_rel Frame.refl Frame.trans
      (fun _ _ _ ok => (frame_processProposerSlashing ok).toFrame) proposers).trans <|
    (foldlM_rel Frame.refl Frame.trans
      (fun _ _ _ ok => (frame_processAttesterSlashing ok).toFrame) attesters).trans <|
    foldlM_rel Frame.refl Frame.trans (fun _ _ _ ok => frame_processAttestation ok) earlier
  have active := forkActiveKept_of_marks keeps.2.2 marks
  have le : epoch ≤ activityFixedEpoch s :=
    UInt64.le_trans atMost (getCurrentEpoch_le_activityFixedEpoch s)
  have indices := active.getActiveValidatorIndices_eq le
  have seed : getSeed t epoch DOMAIN_BEACON_ATTESTER = getSeed s epoch DOMAIN_BEACON_ATTESTER :=
    getSeed_eq_of_mix _ fun _ _ => by rw [inputs.randaoMixes]
  refine AttesterReadsKept.of_frames
    (CommitteesKept.of_seed indices (active.getActiveValidatorIndicesChecked_eq le) seed)
    (by simp only [getCommitteeCountPerSlot, indices]) frame.forkVersions
    frame.genesisValidatorsRoot (pqRegistrationsKept_operationsPrefix proposers attesters earlier)

end Prefix

end EthLib.Consensus
