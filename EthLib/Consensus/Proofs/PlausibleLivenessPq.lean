module

public import EthLib.Consensus.Proofs.PlausibleLiveness
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.PlausibleLivenessSteps
import EthLib.Consensus.Proofs.Transition.RunKept

/-!
# Proofs: plausible liveness of the beacon chain from PQ

From PQ only the core of the current epoch counts toward justification.

Honest validators with two thirds of the core's stake, and honest proposers that carry their votes,
justify two epochs and finalize the first (pq-orbit-swarm task 414).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Models Serialization.Ssz DirectSafety DirectSafety.Apriori

variable {preset : Preset} {config : Config}

/-! ## The voters that count -/

open Classical in
/-- The honest validators outside the orbit of the current epoch of a state. -/
noncomputable def coreVoters (honest : Finset ValidatorIndex) {fork : Fork}
    (state : BeaconState preset fork) : Finset ValidatorIndex :=
  honest.filter fun index => ¬InCurrentOrbit state index

/-- Within one epoch, steps that keep `RunKept` keep the orbit of the epoch. -/
theorem inCurrentOrbit_of_runKept {fork : Fork} {s w : BeaconState preset fork}
    (kept : RunKept s w) (same : getCurrentEpoch w = getCurrentEpoch s) (index : ValidatorIndex) :
    InCurrentOrbit w index ↔ InCurrentOrbit s index := by
  -- The run stays in the epoch, so it writes no slot of the ring.
  have apart : RingApart s w (getCurrentEpoch s) := by
    intro c low high
    rw [same] at high
    exact absurd (UInt64.lt_of_le_of_lt low high) (UInt64.lt_irrefl _)
  unfold InCurrentOrbit
  rw [same]
  constructor
  · rintro ⟨pq, attestingSet, read, member⟩
    exact ⟨pq, attestingSet, (kept.attesting pq _ apart).symm.trans read, member⟩
  · rintro ⟨pq, attestingSet, read, member⟩
    exact ⟨pq, attestingSet, (kept.attesting pq _ apart).trans read, member⟩

open Classical in
/-- Within one epoch, the honest voters outside the orbit stay the same. -/
theorem coreVoters_of_runKept {fork : Fork} {s w : BeaconState preset fork}
    (kept : RunKept s w) (same : getCurrentEpoch w = getCurrentEpoch s)
    (honest : Finset ValidatorIndex) : coreVoters honest w = coreVoters honest s := by
  unfold coreVoters
  ext index
  simp only [Finset.mem_filter, inCurrentOrbit_of_runKept kept same index]

open Classical in
/-- An honest block of PQ gathers the votes of each honest voter outside the orbit.

Those voters of the gap must fit the signature cap. -/
theorem gathersVotes_of_gathersVotesPq {fork : Fork} {state after : BeaconState preset fork}
    {honest : Finset ValidatorIndex} {gap : Nat}
    (gathers : GathersVotesPq honest gap state after)
    (fits : ((gapVoters honest gap state).filter fun member =>
        ¬InCurrentOrbit state member).card ≤ preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat) :
    GathersVotes (coreVoters honest state) gap state after := by
  intro altair slot epoch before within index members inside committee member seat counted
  obtain ⟨isHonest, outside⟩ := Finset.mem_filter.mp counted
  exact (gathers altair).2 fits member (Finset.mem_filter.mpr
    ⟨isHonest, slot, index, members, epoch, before, within, inside, committee, seat⟩) outside

/-- The core and the orbit of a set with no repeated member share none. -/
theorem not_mem_orbit_of_mem_core {attestingSet : AttestingSet preset}
    (nodup : attestingSet.members.Nodup) {index : ValidatorIndex}
    (core : index ∈ attestingSet.core.data) : index ∉ attestingSet.orbit.data := by
  intro orbit
  have whole := (List.mergeSort_perm _ _).nodup_iff.mp nodup
  exact List.disjoint_of_nodup_append whole (Array.mem_toList_iff.mpr core)
    (Array.mem_toList_iff.mpr orbit)

end EthLib.Consensus
