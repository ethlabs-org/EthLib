module

public import EthLib.Consensus.Proofs.HonestBlockAttestations
import EthLib.Consensus.Proofs.Transition.PayloadInputs

/-!
# Proofs: the caps of a PQ block's attestations

From PQ an honest block carries at most `MAX_ATTESTATIONS_PQ` attestations.

Its attestations and attester slashings carry at most `MAX_ATTESTATION_SIGNATURES_PER_BLOCK`.

That cap counts signatures.

The PQ validator guide states both caps (validator.md:345–347).

After missed slots the honest votes of a gap can exceed those caps.

One block then cannot carry them all.

From PQ a block that a state accepts passes `has_valid_signature_counts`.

So its attester slashings carry at most `MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK` signatures.

The collector's budget beside them is then at least the cap less that limit: 896 on mainnet.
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

/-- The attester-slashing count of a body is `slashingSignatureCount` of its slashings. -/
theorem getAttesterSlashingSignatureCount_eq {fork : Base.Fork}
    (body : BeaconBlockBody preset fork) :
    getAttesterSlashingSignatureCount body =
      slashingSignatureCount body.attesterSlashings.data.toList := by
  unfold getAttesterSlashingSignatureCount
  rw [← Array.foldl_toList, foldl_slashingSignatures, Nat.zero_add]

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
  rw [← Array.foldl_toList, folded, getAttesterSlashingSignatureCount_eq]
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

/-! ## The slashings of a block that a state accepts -/

/-- From PQ, a block that a state accepts passes the signature check of its operations.

The signatures of its attester slashings are within `MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK`.

With those of its attestations they are within `MAX_ATTESTATION_SIGNATURES_PER_BLOCK`.

Its attester slashings number at most `MAX_ATTESTER_SLASHINGS_PQ`, the limit of their list. -/
theorem slashingSignatureCount_le_of_processBlock {fork : Base.Fork} {config : Config}
    {checks : SignatureChecks} {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (pq : .pq ≤ fork) (accepted : processBlock config checks engine state block = .ok after) :
    slashingSignatureCount block.body.attesterSlashings.data.toList ≤
        preset.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK.toNat ∧
      getAttestationSignatureCount block.body ≤
        preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ∧
      block.body.attesterSlashings.data.size ≤ preset.MAX_ATTESTER_SLASHINGS_PQ.toNat := by
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨_, _, operated⟩ := processBlock_operations gloas accepted
  obtain ⟨run, -⟩ := processOperations_steps_of_gloas gloas operated
  -- The operations assert `has_valid_signature_counts` from PQ.
  have counts := run.signaturesBounded pq
  simp only [hasValidSignatureCounts, Bool.and_eq_true, decide_eq_true_eq] at counts
  refine ⟨getAttesterSlashingSignatureCount_eq block.body ▸ counts.2, counts.1, ?_⟩
  -- From PQ the list of attester slashings has the limit `MAX_ATTESTER_SLASHINGS_PQ`.
  have bound := block.body.attesterSlashings.bound
  simpa [parameters, show fork ≥ .pq from pq] using bound

/-- From PQ, the slashings of a block that a state accepts are within both signature caps. -/
theorem slashingSignatureCount_le_min_of_processBlock {fork : Base.Fork} {config : Config}
    {checks : SignatureChecks} {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (pq : .pq ≤ fork) (accepted : processBlock config checks engine state block = .ok after) :
    slashingSignatureCount block.body.attesterSlashings.data.toList ≤
      min preset.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK.toNat
        preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat := by
  obtain ⟨slashed, total, -⟩ := slashingSignatureCount_le_of_processBlock pq accepted
  -- The total count adds the attestations' set bits to the slashings' signatures.
  have part : slashingSignatureCount block.body.attesterSlashings.data.toList ≤
      getAttestationSignatureCount block.body := by
    rw [← getAttesterSlashingSignatureCount_eq]
    unfold getAttestationSignatureCount
    exact Nat.le_add_left _ _
  exact Nat.le_min.mpr ⟨slashed, part.trans total⟩

/-- The collector succeeds on the slashings of a PQ block that a state accepts.

Processing gives their signatures within the cap, so it takes no premise on the slashings.

Its other premises are those of `computeBlockAttestations_ok`. -/
theorem computeBlockAttestations_ok_of_processBlock {config config' : Config}
    {checks checks' : SignatureChecks} {engine : ExecutionEngine preset .pq}
    {state accepting after : BeaconState preset .pq} {block : BeaconBlock preset .pq}
    {singles : List SingleAttestationPq}
    (accepted : processBlock config' checks' engine accepting block = .ok after)
    (reads : ∀ s ∈ singles, ∃ result, collectCheck config checks state s = .ok result)
    (sameData : SameDataAtRoot config checks state singles)
    (budget : preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat ≤
      preset.MAX_VALIDATORS_PER_COMMITTEE.toNat * preset.MAX_COMMITTEES_PER_SLOT.toNat)
    (committeesFit : ∀ st, forIn singles ((#[] : Array CollectorGroup), 0)
        (collectBody config checks state (preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat -
          slashingSignatureCount block.body.attesterSlashings.data.toList)) = .ok st →
      ∀ key data members, (key, data, members) ∈ st.1.toList →
      ∀ committees, List.Forall₂ (fun i c => getBeaconCommittee state data.slot i = .ok c)
        (sortedSet (members.map (·.committeeIndex))) committees →
      (committees.map Array.size).sum ≤ maxAttesters preset .pq) :
    ∃ out, computeBlockAttestations config checks state singles
      block.body.attesterSlashings.data.toList = .ok out :=
  computeBlockAttestations_ok reads sameData budget
    ((slashingSignatureCount_le_min_of_processBlock (Nat.le_refl _) accepted).trans
      (Nat.min_le_right _ _)) committeesFit

/-- From PQ, the attestations of a block that a state accepts have a signature budget.

It is `MAX_ATTESTATION_SIGNATURES_PER_BLOCK` less the signatures of the block's attester slashings.

It is at least `MAX_ATTESTATION_SIGNATURES_PER_BLOCK - MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK`.

`computeBlockAttestations` gives its loop that budget. -/
theorem attestationBudget_floor_of_processBlock {fork : Base.Fork} {config : Config}
    {checks : SignatureChecks} {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (pq : .pq ≤ fork) (accepted : processBlock config checks engine state block = .ok after) :
    preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat -
        preset.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK.toNat ≤
      preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat -
        slashingSignatureCount block.body.attesterSlashings.data.toList :=
  Nat.sub_le_sub_left (slashingSignatureCount_le_of_processBlock pq accepted).1 _

/-- On mainnet, the attestations of a PQ block that a state accepts keep at least 896 signatures.

That is `1024 - 128`, whatever attester slashings the block carries.

Two slots of the attesting set need `2 × (CORE_SIZE + ORBIT_SIZE) / SLOTS_PER_EPOCH`.

That is `2 × 8192 / 32 = 512`, so they fit beside the slashings. -/
theorem attestationBudget_floor_mainnet {fork : Base.Fork} {config : Config}
    {checks : SignatureChecks} {engine : ExecutionEngine Preset.mainnet fork}
    {state after : BeaconState Preset.mainnet fork} {block : BeaconBlock Preset.mainnet fork}
    (pq : .pq ≤ fork) (accepted : processBlock config checks engine state block = .ok after) :
    2 * (Config.mainnet.CORE_SIZE.toNat + Config.mainnet.ORBIT_SIZE.toNat) /
          Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ 896 ∧
      896 ≤ Preset.mainnet.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat -
        slashingSignatureCount block.body.attesterSlashings.data.toList := by
  have floor := attestationBudget_floor_of_processBlock pq accepted
  have numbers : Preset.mainnet.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat -
      Preset.mainnet.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK.toNat = 896 := by
    decide
  exact ⟨by decide, numbers ▸ floor⟩

/-- On minimal, the attestations of a PQ block that a state accepts keep at least 64 signatures.

That is `128 - 64`, whatever attester slashings the block carries. -/
theorem attestationBudget_floor_minimal {fork : Base.Fork} {config : Config}
    {checks : SignatureChecks} {engine : ExecutionEngine Preset.minimal fork}
    {state after : BeaconState Preset.minimal fork} {block : BeaconBlock Preset.minimal fork}
    (pq : .pq ≤ fork) (accepted : processBlock config checks engine state block = .ok after) :
    64 ≤ Preset.minimal.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat -
      slashingSignatureCount block.body.attesterSlashings.data.toList := by
  have floor := attestationBudget_floor_of_processBlock pq accepted
  have numbers : Preset.minimal.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat -
      Preset.minimal.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK.toNat = 64 := by
    decide
  exact numbers ▸ floor

/-- On minimal, two slots of the attesting set do not fit that floor.

They need `2 × (CORE_SIZE + ORBIT_SIZE) / SLOTS_PER_EPOCH = 2 × 8192 / 8 = 2048`.

The floor is `128 - 64 = 64`.

Even the whole cap of 128 holds less than one such slot, 1024. -/
theorem minimal_attestationFloor_lt_twoSlots :
    Preset.minimal.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat -
        Preset.minimal.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK.toNat <
      2 * (Config.minimal.CORE_SIZE.toNat + Config.minimal.ORBIT_SIZE.toNat) /
        Preset.minimal.SLOTS_PER_EPOCH.toNat ∧
    Preset.minimal.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat <
      (Config.minimal.CORE_SIZE.toNat + Config.minimal.ORBIT_SIZE.toNat) /
        Preset.minimal.SLOTS_PER_EPOCH.toNat := by
  decide

end EthLib.Consensus
