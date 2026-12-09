module

public import EthLib.Consensus.Proofs.HonestBlockAttestations

/-!
# Proofs: the caps of a PQ block's attestations

From PQ an honest block carries at most `MAX_ATTESTATIONS_ELECTRA` attestations.

Across them it carries at most `MAX_ATTESTATION_SIGNATURES_PER_BLOCK` signers.

The PQ validator guide states both caps (validator.md:345–347).

After missed slots the honest votes of a gap can exceed those caps.

One block then cannot carry them all.
-/

@[expose] public section

namespace EthLib.Consensus

variable {preset : Preset}

/-- The set bits of emitted groups sum to at most the lengths of their members. -/
private theorem sum_count_le_of_forall₂ {out : List (Attestation preset .pq)}
    {members : List (List SingleAttestationPq)}
    (counted : List.Forall₂ (fun a m => a.aggregationBits.bits.count true =
      (m.map SingleAttestationPq.attesterIndex).toFinset.card) out members) :
    (out.map (·.aggregationBits.bits.count true)).sum ≤ (members.map (·.length)).sum := by
  induction counted with
  | nil => simp
  | @cons a m _ _ head _ ih =>
    simp only [List.map_cons, List.sum_cons]
    have one : (m.map SingleAttestationPq.attesterIndex).toFinset.card ≤ m.length :=
      (List.toFinset_card_le _).trans (by simp)
    omega

/-- The emitted groups set at most `MAX_ATTESTATION_SIGNATURES_PER_BLOCK` bits in total. -/
theorem CollectedGroups.signers_le {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    {groups : List (AttestationData × List SingleAttestationPq)}
    {out : Array (Attestation preset .pq)}
    (collected : CollectedGroups config checks state singles groups out) :
    (out.toList.map (·.aggregationBits.bits.count true)).sum ≤
      preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat := by
  refine (sum_count_le_of_forall₂ (CollectedGroups.counts collected)).trans ?_
  simpa [List.map_map, Function.comp_def] using collected.2.1

/-- From PQ, `computeBlockAttestations` builds at most `MAX_ATTESTATIONS_ELECTRA` attestations.

Their signers number at most `MAX_ATTESTATION_SIGNATURES_PER_BLOCK`.

The premises are those of `computeBlockAttestations_groups`. -/
theorem computeBlockAttestations_caps {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    {out : Array (Attestation preset .pq)}
    (computed : computeBlockAttestations config checks state singles = .ok out)
    (within : state.RegistryWithinLimit)
    (nodup : AttestingSetsNodup state) (inRange : AttestingSetsInRange state)
    (room : state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (sameData : SameDataAtRoot config checks state singles) :
    out.size ≤ preset.MAX_ATTESTATIONS_ELECTRA.toNat ∧
      (out.toList.map (·.aggregationBits.bits.count true)).sum ≤
        preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat := by
  obtain ⟨groups, collected⟩ :=
    computeBlockAttestations_groups computed within nodup inRange room sameData
  have lengths := collected.2.2.length_eq
  exact ⟨by rw [← Array.length_toList, ← lengths]; exact collected.1, collected.signers_le⟩

end EthLib.Consensus
