module

public import EthLib.Consensus.Proofs.HonestBlockAttestations
public import EthLib.Consensus.Proofs.Transition.AttestationAccepted
public import EthLib.Consensus.Proofs.Transition.Committees

/-!
# Proofs: the attestation step of an emitted PQ group

From PQ the honest collector `computeBlockAttestations` emits one attestation per group of
eligible single attestations, read on the state before the operations of a block.

The attestation step of the block reads that attestation on its own input: the state after the
slashings and the earlier attestations. This file carries the reads of the group to that input,
and proves the step accepted, with the timely target flag for each member.

* `AttesterReadsKept.of_frames`: the reads are kept when the committees of the epoch, the count of
  a slot, the fork versions, the genesis root and the PQ registrations are.
* `processAttestation_collectedGroup`: the step accepts an emitted group on a state with those
  reads, and each member then holds the timely target flag.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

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

end EthLib.Consensus
