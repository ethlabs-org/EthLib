module

public import EthLib.Consensus.Proofs.BlockAccepted.Attestations
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.Requests
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.Start
import EthLib.Consensus.Proofs.Gossip.BlockAttestationCount
import EthLib.Consensus.Proofs.Transition.SetsKeptBlock
-- The proofs use the private frame of the steps before the attestations.
import all EthLib.Consensus.Proofs.Transition.ActiveKept
-- The proofs use the private seed of an epoch across a write of a RANDAO mix.
import all EthLib.Consensus.Proofs.Transition.Committees
-- The proofs use the private shape of a state after attestations.
import all EthLib.Consensus.Proofs.HonestBlock

/-!
# Proofs: a valid Izar block passes all its steps

The conditions on the operations read the state at the slot of the block, before the block.

The steps before each operation keep what its conditions read.

So the slashings and the attestations of a valid block succeed in order, and so does the block.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Serialization.Ssz.SszType

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The conditions on the operations -/

/-- The conditions on the operations of an Izar block, on the state at its slot before the block. -/
structure ValidOperations (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset .pq) (body : BeaconBlockBody preset .pq) : Prop where
  /-- The signatures of the attestations and of the attester slashings are within their caps. -/
  signatureCounts : hasValidSignatureCounts body = true
  /-- Each proposer slashing is valid. -/
  proposerSlashings : ∀ slashing ∈ body.proposerSlashings.data,
    ValidProposerSlashing config checks state slashing
  /-- No two of them slash one proposer. -/
  proposersApart : (body.proposerSlashings.data.toList.map
    (·.signedHeader1.message.proposerIndex)).Nodup
  /-- Each attester slashing is valid, after the slashings before it in the block. -/
  attesterSlashings : ∀ (position : Nat) (slashing : AttesterSlashing preset .pq),
    body.attesterSlashings.data[position]? = some slashing →
    ValidAttesterSlashing config checks state
      (body.proposerSlashings.data.toList.map (·.signedHeader1.message.proposerIndex) ++
        (body.attesterSlashings.data.toList.take position).flatMap slashingIndices) slashing
  /-- Each attestation is valid. -/
  attestations : ∀ attestation ∈ body.attestations.data,
    ValidAttestation config checks state attestation
  /-- The attestations carry at most the cap of signatures of the orbit. -/
  orbitCount : ∃ count, getOrbitAttestationSignatureCount state (by decide) body = .ok count ∧
    count ≤ preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat

section Steps

variable {engine : ExecutionEngine preset .pq}
  {state input proposed first : BeaconState preset .pq} {block : BeaconBlock preset .pq}

/-! ## The slashings -/

/-- **The slashings of a valid block succeed** where its operations start. -/
theorem slashings_exists_ok_of_operationsInput (ordered : ExitsOrdered state)
    (room : SlashingRoom config input)
    (valid : ValidOperations config checks state block.body)
    (started : OperationsInput config checks engine state block input) :
    ∃ proposed first,
      block.body.proposerSlashings.data.toList.foldlM (processProposerSlashing config checks)
        input = .ok proposed ∧
      block.body.attesterSlashings.data.toList.foldlM (processAttesterSlashing config checks)
        proposed = .ok first := by
  have frame := (frame_operationsInput started).toFrame
  obtain ⟨proposed, first, proposedOk, slashedOk, -⟩ := slashings_exists_ok_of_valid
    (by decide) room
    (fun slashing member => by
      have before := valid.proposerSlashings slashing (Array.mem_toList_iff.mp member)
      refine before.of_frame frame fun validator read => ?_
      obtain ⟨old, found, slashable, -⟩ := before.slashable
      obtain ⟨current, readAgain, still⟩ :=
        isSlashableValidator_operationsInput (by decide) ordered started found slashable
      cases read.symm.trans readAgain
      exact still)
    valid.proposersApart
    (fun position slashing found => (valid.attesterSlashings position slashing
      (by simpa using found)).of_frame frame fun index _ outside _ read slashable =>
        ⟨outside, isSlashableValidator_operationsInput (by decide) ordered started read slashable⟩)
  exact ⟨proposed, first, proposedOk, slashedOk⟩

/-! ## The attestations -/

/-- The steps before the attestations keep the active indices and the seed of a recent epoch. -/
private theorem committeeReads_slashed
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (started : OperationsInput config checks engine state block input)
    (proposedOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposed)
    (slashedOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposed = .ok first)
    {epoch : Epoch} (recent : epoch = getPreviousEpoch state ∨ epoch = getCurrentEpoch state) :
    BlockFrame state first ∧ SetsKept state first ∧
      getActiveValidatorIndicesChecked first epoch =
        getActiveValidatorIndicesChecked state epoch ∧
      getSeed first epoch DOMAIN_BEACON_ATTESTER =
        getSeed state epoch DOMAIN_BEACON_ATTESTER := by
  have votes := beforeVotes_attestationsStart started proposedOk slashedOk
  have sets : SetsKept state first := (setsKept_operationsInput started).trans <|
    (foldlM_ok_invariant (SetsKept input)
      (fun _ _ _ before ok => before.trans (setsKept_processProposerSlashing ok))
      (SetsKept.refl _) proposedOk).trans <|
    foldlM_ok_invariant (SetsKept proposed)
      (fun _ _ _ before ok => before.trans (setsKept_processAttesterSlashing ok))
      (SetsKept.refl _) slashedOk
  have previousNat := getPreviousEpoch_toNat state
  have low : epoch ≤ getCurrentEpoch state := by
    rcases recent with rfl | rfl
    · exact getPreviousEpoch_le state
    · exact UInt64.le_refl _
  have high : (getCurrentEpoch state).toNat ≤ epoch.toNat + 1 := by
    rcases recent with rfl | rfl <;> omega
  exact ⟨votes.frame, sets,
    (forkActiveKept_of_marks votes.step.2.2 votes.marks).getActiveValidatorIndicesChecked_eq
      (UInt64.le_trans low (getCurrentEpoch_le_activityFixedEpoch state)) Iff.rfl
      fun _ pq => sets.getAttestingSet_eq pq _,
    getSeed_eq_of_mixesKeptBut apart votes.mixes low high _⟩

/-- A valid attestation is valid where the attestations of the block start. -/
theorem ValidAttestation.slashed
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (inRange : AttestingSetsInRange state)
    (started : OperationsInput config checks engine state block input)
    (proposedOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposed)
    (slashedOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposed = .ok first)
    {attestation : Attestation preset .pq}
    (valid : ValidAttestation config checks state attestation) :
    ValidAttestation config checks first attestation := by
  obtain ⟨frame, -, active, seed⟩ := committeeReads_slashed apart started proposedOk slashedOk
    valid.data.recent
  exact valid.of_kept frame.toFrame inRange frame.blockRoots active seed

/-- The count of orbit signatures after the attestations is that before the block. -/
private theorem orbitCount_attested
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (started : OperationsInput config checks engine state block input)
    (proposedOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposed)
    (slashedOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposed = .ok first)
    (valid : ∀ attestation ∈ block.body.attestations.data,
      ValidAttestation config checks state attestation)
    {attested : BeaconState preset .pq} {parentSlot : Slot}
    (attestedOk : block.body.attestations.data.toList.foldlM
      (processAttestation config checks · parentSlot ·) first = .ok attested) :
    getOrbitAttestationSignatureCount attested (by decide) block.body =
      getOrbitAttestationSignatureCount state (by decide) block.body := by
  have reads : ∀ attestation ∈ block.body.attestations.data.toList,
      getAttestingSet attested (by decide) attestation.data.target.epoch =
        getAttestingSet state (by decide) attestation.data.target.epoch ∧
      getAttestingIndices attested attestation = getAttestingIndices state attestation := by
    intro attestation member
    have data := (valid attestation (Array.mem_toList_iff.mp member)).data
    obtain ⟨-, sets, active, seed⟩ := committeeReads_slashed apart started proposedOk slashedOk
      data.recent
    -- The attestations change only balances, flags and pending payments.
    obtain ⟨_, _, _, _, rfl⟩ := foldlM_processAttestation_shape (by decide) attestedOk
    refine ⟨sets.getAttestingSet_eq (by decide) _, ?_⟩
    rw [data.slotEpoch] at active seed
    exact getAttestingIndices_eq_of_seed active seed
  unfold getOrbitAttestationSignatureCount
  simp only [← Array.foldlM_toList]
  generalize block.body.attestations.data.toList = attestations at reads
  generalize 0 = count
  induction attestations generalizing count with
  | nil => rfl
  | cons one rest ih =>
    obtain ⟨set, attesters⟩ := reads one List.mem_cons_self
    simp only [List.foldlM_cons, set, attesters]
    exact bind_congr fun _ =>
      ih (fun other member => reads other (List.mem_cons_of_mem _ member)) _

/-! ## The operations -/

/-- Valid attestations of a block within its signature caps carry at most the cap of signatures. -/
private theorem signers_le {state : BeaconState preset .pq} {body : BeaconBlockBody preset .pq}
    (nodup : AttestingSetsNodup state) (counted : hasValidSignatureCounts body = true)
    (valid : ∀ attestation ∈ body.attestations.data,
      ValidAttestation config checks state attestation) :
    (body.attestations.data.toList.map fun attestation =>
      (attestation.signature.xmss (by decide)).data.size).sum ≤
        preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat := by
  -- Each attester sets one bit, and signs once.
  have same : (body.attestations.data.toList.map fun attestation =>
      (attestation.signature.xmss (by decide)).data.size) =
        body.attestations.data.toList.map (·.aggregationBits.bits.count true) :=
    List.map_congr_left fun attestation member => by
      have fits := valid attestation (Array.mem_toList_iff.mp member)
      obtain ⟨attesters, attestersOk, -, count, -⟩ := fits.signed
      rw [count]
      exact length_getAttestingIndices_of_nodup (by decide) nodup fits.checkAttestationCommittees
        attestersOk
  rw [same]
  simp only [hasValidSignatureCounts, getAttestationSignatureCount, Bool.and_eq_true,
    decide_eq_true_eq, ← Array.foldl_toList] at counted
  have sum : ∀ (items : List (Attestation preset .pq)) (start : Nat),
      items.foldl (fun n a => n + a.aggregationBits.bits.count true) start =
        start + (items.map (·.aggregationBits.bits.count true)).sum := by
    intro items
    induction items with
    | nil => simp
    | cons one rest ih => intro start; simp [ih, Nat.add_assoc]
  rw [sum] at counted
  omega

/-- **The operations of a valid block succeed** where they start. -/
theorem processOperations_exists_ok_of_valid
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (ordered : ExitsOrdered state) (inRange : AttestingSetsInRange state)
    (nodup : AttestingSetsNodup state)
    (valid : ValidOperations config checks state block.body)
    (started : OperationsInput config checks engine state block input)
    (room : SlashingRoom config input)
    -- The state after the slashings has room for the attestations.
    {budget scoreBound scale : Nat}
    (attesting : ∀ proposed first,
      block.body.proposerSlashings.data.toList.foldlM (processProposerSlashing config checks)
        input = .ok proposed →
      block.body.attesterSlashings.data.toList.foldlM (processAttesterSlashing config checks)
        proposed = .ok first →
      AttestationRoom budget scoreBound scale preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat
        first)
    (parentSlot : Slot) :
    ∃ after, processOperations config checks input block.body parentSlot = .ok after := by
  obtain ⟨proposed, first, proposedOk, slashedOk⟩ :=
    slashings_exists_ok_of_operationsInput ordered room valid started
  obtain ⟨attested, attestedOk, -⟩ := foldlM_processAttestation_exists_ok_of_valid parentSlot
    (attesting proposed first proposedOk slashedOk) (signers_le nodup valid.signatureCounts
      valid.attestations)
    fun attestation member => (valid.attestations attestation
      (Array.mem_toList_iff.mp member)).slashed apart inRange started proposedOk slashedOk
  obtain ⟨count, countOk, capped⟩ := valid.orbitCount
  rw [← orbitCount_attested apart started proposedOk slashedOk valid.attestations attestedOk]
    at countOk
  have pq : Fork.pq ≤ Fork.pq := by decide
  have gloas : Fork.glamsterdam ≤ Fork.pq := by decide
  have izar : ¬Fork.pq < Fork.izar := by decide
  refine ⟨attested, ?_⟩
  simp only [processOperations, processOperationsGloas, gloas, izar, pq, ↓reduceDIte, ↓reduceIte,
    valid.signatureCounts, ← Array.foldlM_toList, proposedOk, slashedOk, attestedOk, countOk,
    capped, ensure, liftAccessor, Except.mapError, bind, Except.bind, pure, Except.pure]

end Steps

/-! ## The whole block -/

/-- The conditions on the contents of an Izar block, on the state at its slot before the block. -/
structure ValidIzarBlock (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset .pq) (block : BeaconBlock preset .pq) : Prop where
  /-- The header is that of the proposer of the slot, on the latest block. -/
  header : ValidHeader config checks state block
  /-- The requests of the parent payload are those that its bid commits to. -/
  parent : ValidParent config state (by decide) block.body
  /-- The bid is a self-build of no value, or one that an active builder signed and can pay. -/
  bid : ValidBid config checks state (by decide) block.body
  /-- The slashings and the attestations are valid. -/
  operations : ValidOperations config checks state block.body

/-- What the checked arithmetic of a block needs of the state, beyond the block. -/
structure IzarBlockRoom (config : Config) (checks : SignatureChecks)
    (engine : ExecutionEngine preset .pq) (state : BeaconState preset .pq)
    (block : BeaconBlock preset .pq) (budget scoreBound scale : Nat) : Prop where
  /-- The steps before the operations have room. -/
  start : StartRoom config state (by decide) block.body
  /-- So do the withdrawal and consolidation requests of the parent payload. -/
  requests : ParentRequestsRoom config state
    (partialExitCost preset (balanceSum state) block.body)
  /-- No attesting set repeats a member. -/
  nodup : AttestingSetsNodup state
  /-- The slashings have room. -/
  slashings : SlashingRoom config state
  /-- The state after the slashings has room for the attestations. -/
  attesting : ∀ first, SlashingTurn config checks engine state block
      block.body.attesterSlashings.data.size first →
    AttestationRoom budget scoreBound scale preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat first

/-- **A valid Izar block passes all its steps**, on a state at its slot with room for it. -/
theorem processBlock_exists_ok_of_valid [LawfulSszType (BeaconBlockBody preset .pq)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {engine : ExecutionEngine preset .pq} {state : BeaconState preset .pq}
    {block : BeaconBlock preset .pq} {budget scoreBound scale : Nat}
    (slots : preset.SLOTS_PER_EPOCH ≠ 0) (fits : preset.WithdrawalsFit)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (valid : ValidIzarBlock config checks state block)
    (room : IzarBlockRoom config checks engine state block budget scoreBound scale) :
    ∃ after, processBlock config checks engine state block = .ok after := by
  obtain ⟨input, started⟩ := operationsInput_exists_of_valid (engine := engine) slots fits
    valid.header valid.parent valid.bid room.start
    (parentRequestsPass_of_room (by decide) (owed := 0) (Nat.le_refl _) room.requests)
  obtain ⟨after, operated⟩ := processOperations_exists_ok_of_valid apart
    room.start.invariant.exitsOrdered room.slashings.exits.inRange room.nodup valid.operations
    started
    (room.slashings.operationsInput (by decide) apart room.requests.exits started)
    (fun proposed first proposedOk slashedOk => room.attesting first ⟨input, proposed, started,
      by rw [← Array.foldlM_toList]; exact proposedOk,
      by rw [List.take_of_length_le (by simp)]; exact slashedOk⟩)
    state.latestBlockHeader.slot
  obtain ⟨run, rfl⟩ := started.exists_run
  have altair : Fork.altair ≤ Fork.pq := by decide
  have izar : ¬Fork.pq < Fork.izar := by decide
  refine ⟨after, ?_⟩
  simp only [processBlock, processBlockAltair, altair, izar, ↓reduceDIte,
    stateBeforeOperations_eq_result run, operated, bind, Except.bind, pure, Except.pure]

/-- **A valid signed Izar block applies** to a state at its slot with room for it.

The proposer signed the block, and the block names the root of the state after it. -/
theorem applySignedBlock_exists_ok_of_valid [LawfulSszType (BeaconBlockBody preset .pq)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {engine : ExecutionEngine preset .pq} {state : BeaconState preset .pq}
    {signed : SignedBeaconBlock preset .pq} {validateResult : Bool}
    {budget scoreBound scale : Nat}
    (slots : preset.SLOTS_PER_EPOCH ≠ 0) (fits : preset.WithdrawalsFit)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (valid : ValidIzarBlock config checks state signed.message)
    (room : IzarBlockRoom config checks engine state signed.message budget scoreBound scale)
    -- When the result is validated, the proposer signed the block.
    (signature : validateResult = true → XmssSigned config checks state
      (getValidatorXmssPubkey state (by decide) signed.message.proposerIndex)
      DOMAIN_BEACON_PROPOSER none signed.message (signed.xmssSignature (by decide)))
    -- Then the state root of the block is also the root of the state that its steps give.
    (rooted : validateResult = true → ∀ after,
      processBlock config checks engine state signed.message = .ok after →
        hashTreeRoot after = .ok signed.message.stateRoot) :
    ∃ after, applySignedBlock config checks engine state signed validateResult = .ok after := by
  obtain ⟨after, processed⟩ :=
    processBlock_exists_ok_of_valid (engine := engine) slots fits apart valid room
  have verified : validateResult = true →
      verifyBlockSignature config checks state signed = .ok true := fun validate => by
    obtain ⟨domain, root, domainOk, rootOk, verifies⟩ := signature validate
    obtain ⟨proposer, found, -⟩ := valid.header.unslashed
    simp only [getValidatorXmssPubkey, getValidator_eq_ok_iff.mp found] at verifies
    have izar : Fork.izar ≤ Fork.pq := by decide
    simp only [verifyBlockSignature, izar, ↓reduceDIte, found, domainOk, rootOk, verifies,
      liftAccessor, liftSsz, Except.mapError, bind, Except.bind, pure, Except.pure]
  exact ⟨after, applySignedBlock_eq_result
    { signatureOk := verified, processed := after, processedOk := processed,
      rootOk := fun validate => rooted validate after processed }⟩

end EthLib.Consensus
