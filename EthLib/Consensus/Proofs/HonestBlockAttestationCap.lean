module

public import EthLib.Consensus.Proofs.HonestBlockAttestations

/-!
# Proofs: the caps of a PQ block's attestations

From PQ an honest block carries at most `MAX_ATTESTATIONS_PQ` attestations.

Its attestations and attester slashings carry at most `MAX_ATTESTATION_SIGNATURES_PER_BLOCK`.

That cap counts signatures.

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

/-- The bits of the emitted groups and the signatures of the slashings fit the signature cap.

Together they number at most `MAX_ATTESTATION_SIGNATURES_PER_BLOCK`. -/
theorem CollectedGroups.signers_le {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    {attesterSlashings : List (AttesterSlashing preset .pq)}
    {groups : List (AttestationData × List SingleAttestationPq)}
    {out : Array (Attestation preset .pq)}
    (collected : CollectedGroups config checks state singles attesterSlashings groups out) :
    (out.toList.map (·.aggregationBits.bits.count true)).sum +
        slashingSignatureCount attesterSlashings ≤
      preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat := by
  refine (Nat.add_le_add_right (sum_count_le_of_forall₂ (CollectedGroups.counts collected))
    _).trans ?_
  simpa [List.map_map, Function.comp_def] using collected.2.1

/-- The fold of a block's signature count over attester slashings adds their signatures. -/
private theorem foldl_slashingSignatures {fork : Base.Fork}
    (slashings : List (AttesterSlashing preset fork)) (start : Nat) :
    slashings.foldl (fun n s => n + s.attestation1.attestingIndices.data.size +
      s.attestation2.attestingIndices.data.size) start =
        start + slashingSignatureCount slashings := by
  induction slashings generalizing start with
  | nil => simp
  | cons s rest ih =>
    rw [List.foldl_cons, ih]
    simp only [slashingSignatureCount, List.map_cons, List.sum_cons]
    omega

/-- A body with the emitted groups and the slashings they were collected for is within the cap.

The operations of a block check that count of signatures. -/
theorem CollectedGroups.signatureCount_le {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    {groups : List (AttestationData × List SingleAttestationPq)}
    {body : BeaconBlockBody preset .pq}
    (collected : CollectedGroups config checks state singles body.attesterSlashings.data.toList
      groups body.attestations.data) :
    getAttestationSignatureCount body ≤ preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat := by
  have folded : ∀ (l : List (Attestation preset .pq)) n,
      l.foldl (fun n a => n + a.aggregationBits.bits.count true) n =
        n + (l.map (·.aggregationBits.bits.count true)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => intro n; simp [ih, Nat.add_assoc]
  unfold getAttestationSignatureCount
  rw [← Array.foldl_toList, ← Array.foldl_toList, folded, foldl_slashingSignatures]
  simpa using collected.signers_le

/-- From PQ, `computeBlockAttestations` builds at most `MAX_ATTESTATIONS_PQ` attestations.

With the signatures of the slashings, their signers fit `MAX_ATTESTATION_SIGNATURES_PER_BLOCK`.

The premises are those of `computeBlockAttestations_groups`. -/
theorem computeBlockAttestations_caps {config : Config} {checks : SignatureChecks}
    {state : BeaconState preset .pq} {singles : List SingleAttestationPq}
    {attesterSlashings : List (AttesterSlashing preset .pq)}
    {out : Array (Attestation preset .pq)}
    (computed : computeBlockAttestations config checks state singles attesterSlashings = .ok out)
    (within : state.RegistryWithinLimit)
    (nodup : AttestingSetsNodup state) (inRange : AttestingSetsInRange state)
    (room : state.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (sameData : SameDataAtRoot config checks state singles) :
    out.size ≤ preset.MAX_ATTESTATIONS_PQ.toNat ∧
      (out.toList.map (·.aggregationBits.bits.count true)).sum +
          slashingSignatureCount attesterSlashings ≤
        preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat := by
  obtain ⟨groups, collected⟩ :=
    computeBlockAttestations_groups computed within nodup inRange room sameData
  have lengths := collected.2.2.length_eq
  exact ⟨by rw [← Array.length_toList, ← lengths]; exact collected.1, collected.signers_le⟩

end EthLib.Consensus
