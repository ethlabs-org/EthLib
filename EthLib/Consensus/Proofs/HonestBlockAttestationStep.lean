module

public import EthLib.Consensus.Proofs.HonestBlockAttestations
public import EthLib.Consensus.Proofs.Transition.AttestationAccepted
public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.SetsKeptBlock

/-!
# Proofs: the attestation step of an emitted PQ group

From PQ the honest collector `computeBlockAttestations` emits one attestation per group.

A group holds eligible single attestations, read on the state before the operations of a block.

The attestation step of the block reads that attestation on its own input.

That input is the state after the slashings and the earlier attestations.

This file carries the reads of the group to that input, and proves that the step accepts it.

Each member then holds the timely target flag, when the target root matches.

* `AttesterReadsKept.of_frames`: the reads are kept when their inputs are.
  They are the committees of the epoch, the count of a slot and the fork versions.
  They are also the genesis root and the PQ registrations.
* `attesterReadsKept_operationsPrefix`: the slashings and earlier attestations keep those reads.
  They keep them at each epoch up to the current one.
* `processAttestation_collectedGroup`: the step accepts an emitted group on a state with the reads.
  Each member then holds the timely target flag.
  That needs the target root of the data to be the root the state holds for the target epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset}

/-- The reads of the collector at an epoch are kept between two states that keep their inputs.

The inputs are the committees of the slots of the epoch and the count of committees of a slot.

They are also the fork versions, the genesis root and the key fields of the validators.

The slot, the block roots and the two justified checkpoints give the data checks of each single. -/
theorem AttesterReadsKept.of_frames {config : Config} {epoch : Epoch}
    {s t : BeaconState preset .pq} (committees : CommitteesKept epoch s t)
    (count : getCommitteeCountPerSlotChecked t epoch = getCommitteeCountPerSlotChecked s epoch)
    (forkVersions : t.forkVersions = s.forkVersions)
    (genesisValidatorsRoot : t.genesisValidatorsRoot = s.genesisValidatorsRoot)
    (slot : t.slot = s.slot) (blockRoots : t.blockRoots = s.blockRoots)
    (currentJustified : t.currentJustifiedCheckpoint = s.currentJustifiedCheckpoint)
    (previousJustified : t.previousJustifiedCheckpoint = s.previousJustifiedCheckpoint)
    (keys : XmssKeysKept s t) : AttesterReadsKept config epoch s t where
  committees := committees
  count := count
  domain _ := by simp only [getDomain, forkVersions, genesisValidatorsRoot, Option.getD_some]
  keys := keys
  includable := singleDataIncludable_congr slot blockRoots currentJustified previousJustified

/-- From PQ, the attestation step accepts a group that the collector emitted before operations.

It runs on its own input `t`, which keeps the reads of the epoch of the data.

The step premises on `t` are those of `processAttestation_exists_ok`.

The group discharges its committee and signature checks.

The preset has a committee position per slot, and a signature cap within the attesters of one.

The data index is below 2.

The attesting indices are the members' attesters, in order of index.

Each member then holds the timely target flag in the epoch of the target, when the root matches. -/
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
    -- Each stored maximum is at most the largest one that a request can set.
    (storedBound : ∀ v ∈ t.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The attesting sets name registry positions, so the attesters do.
    --
    -- PQ validation reads each attester's record from the registry (`getValidator`).
    (inRange : AttestingSetsInRange t)
    (participation : ParticipationMatches t)
    (pqRoom : BaseRewardRoom t)
    -- Write `(C, K)` for the target's set and `B` for `baseRewardCeilingAt .pq`.
    --
    -- `B * C` fits when an attester is in the orbit.
    --
    -- The budget plus `64 * max B (B * C / K)` per member also fits.
    (fits : ∀ attestingSet attesters,
      getAttestingSet t (by decide) data.target.epoch = .ok attestingSet →
      getAttestingIndices t a = .ok attesters →
      (∃ attester ∈ attesters, attestingSet.orbit.data.contains attester = true) →
      preset.baseRewardCeilingAt .pq * attestingSet.orbitCandidateCount.toNat < 2 ^ 64)
    (room : ∀ attestingSet,
      getAttestingSet t (by decide) data.target.epoch = .ok attestingSet →
      budget + members.length * (64 * max (preset.baseRewardCeilingAt .pq)
        (preset.baseRewardCeilingAt .pq * attestingSet.orbitCandidateCount.toNat /
          attestingSet.orbit.data.size)) < 2 ^ 64)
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
    (group.transport kept).reads holds.within positions signatureBudget few slotEpoch
      payload
  subst sameData
  -- The attesters are members of the attesting set, so validators of the registry.
  have attestersInside : ∀ attesters, getAttestingIndices t a = .ok attesters →
      ∀ attester ∈ attesters, attester.toNat < t.validators.data.size :=
    fun _ attestersOk _ member => lt_size_of_mem_getActiveValidatorIndices inRange
      (mem_getActiveValidatorIndices_of_getAttestingIndices attestersOk member)
  -- The attesters are the members, in order of index, so there are as many.
  have counted : ∀ attesters, getAttestingIndices t a = .ok attesters →
      attesters.length = members.length := by
    intro attesters attestersOk
    rw [indicesOk, Except.ok.injEq] at attestersOk
    subst attestersOk
    simp only [List.length_map, List.length_mergeSort]
  obtain ⟨after, processed, flags⟩ := processAttestation_exists_ok_of_pq_inside (by decide)
    parentSlot roots (fun _ => gloasRoots) slotRoom increment scaled holds storedBound participation
    attestersInside pqRoom fits
    (fun attestingSet attesters read attestersOk => by
      rw [counted attesters attestersOk]
      exact room attestingSet read) recent slotEpoch past early (fun before => absurd before (by decide)) committeesOk source
    (fun _ same => payloadIndex same) paid valid proposer
  refine ⟨after, processed, indicesOk, fun rooted m mIn => ?_⟩
  exact flags _ indicesOk rooted m.attesterIndex
    (List.mem_map.mpr ⟨m, List.mem_mergeSort.mpr mIn, rfl⟩)

/-! ## The reads kept through the operations before an attestation -/

section Prefix

variable {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- A fold of steps that each keep a reflexive and transitive relation keeps it. -/
private theorem foldlM_rel {R : BeaconState preset .pq → BeaconState preset .pq → Prop}
    (refl : ∀ s, R s s) (trans : ∀ {a b c}, R a b → R b c → R a c) {α ε : Type}
    {step : BeaconState preset .pq → α → Except ε (BeaconState preset .pq)}
    (kept : ∀ s x s', step s x = .ok s' → R s s') {items : List α}
    {s t : BeaconState preset .pq} (computed : items.foldlM step s = .ok t) : R s t :=
  foldlM_ok_invariant (R s) (fun _ _ _ before ok => trans before (kept _ _ _ ok)) (refl s)
    computed

/-- The slashings and the earlier attestations of a block keep the reads of the collector.

They keep them at each epoch up to the current one.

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
  have marks : MarksKept s t :=
    (foldlM_rel MarksKept.refl MarksKept.trans
      (fun _ _ _ ok => marksKept_processProposerSlashing ok) proposers).trans <|
    (foldlM_rel MarksKept.refl MarksKept.trans
      (fun _ _ _ ok => marksKept_processAttesterSlashing ok) attesters).trans <|
    foldlM_rel MarksKept.refl MarksKept.trans (fun _ _ _ ok => marksKept_processAttestation ok)
      earlier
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
  -- The slashings and the attestations keep the attesting sets and the fork epoch.
  have sets : SetsKept s t :=
    (foldlM_rel SetsKept.refl (fun one two => one.trans two)
      (fun _ _ _ ok => setsKept_processProposerSlashing ok) proposers).trans <|
    (foldlM_rel SetsKept.refl (fun one two => one.trans two)
      (fun _ _ _ ok => setsKept_processAttesterSlashing ok) attesters).trans <|
    foldlM_rel SetsKept.refl (fun one two => one.trans two)
      (fun _ _ _ ok => setsKept_processAttestation ok) earlier
  have checked := active.getActiveValidatorIndicesChecked_eq le
    (sets := fun pq _ => sets.getAttestingSet_eq pq epoch)
  have seed : getSeed t epoch DOMAIN_BEACON_ATTESTER = getSeed s epoch DOMAIN_BEACON_ATTESTER :=
    getSeed_eq_of_mix _ fun _ _ => by rw [inputs.randaoMixes]
  refine AttesterReadsKept.of_frames
    (CommitteesKept.of_seed checked seed)
    (by simp only [getCommitteeCountPerSlotChecked, checked])
    frame.forkVersions frame.genesisValidatorsRoot frame.slot inputs.blockRoots
    frame.currentJustified frame.previousJustified
    (xmssKeysKept_operationsPrefix proposers attesters earlier)

end Prefix

end EthLib.Consensus
