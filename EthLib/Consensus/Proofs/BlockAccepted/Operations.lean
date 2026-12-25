module

public import EthLib.Consensus.Proofs.BlockAccepted.Attestations
public import EthLib.Consensus.Proofs.BlockAccepted.SyncAggregate
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.CredentialChanges
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.PayloadAttestations
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.Requests
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.Start
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.VoluntaryExits
import EthLib.Consensus.Proofs.Gossip.BlockAttestationCount
import EthLib.Consensus.Proofs.Transition.SetsKeptBlock
-- The proofs use the private frame of the steps before the attestations.
import all EthLib.Consensus.Proofs.Transition.ActiveKept
-- The proofs use the private seed of an epoch across a write of a RANDAO mix.
import all EthLib.Consensus.Proofs.Transition.Committees
-- The proofs use the private shape of a state after attestations.
import all EthLib.Consensus.Proofs.HonestBlock

/-!
# Proofs: a valid block from Gloas passes all its steps

The conditions on the operations read the state at the slot of the block, before the block.

The one on a voluntary exit also reads the state after the withdrawals of the block.

The steps before each operation keep what its conditions read.

So the slashings and the attestations of a valid block succeed in order, and so does the block.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz Serialization.Ssz.SszType

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-! ## The conditions on the operations -/

/-- The conditions on the slashings and the attestations of a block, on the state before it. -/
structure ValidVotes (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (body : BeaconBlockBody preset fork) : Prop where
  /-- From PQ the signatures of the attestations and the slashings are within their caps. -/
  signatureCounts : .pq ≤ fork → hasValidSignatureCounts body = true
  /-- Each proposer slashing is valid. -/
  proposerSlashings : ∀ slashing ∈ body.proposerSlashings.data,
    ValidProposerSlashing config checks state slashing
  /-- No two of them slash one proposer. -/
  proposersApart : (body.proposerSlashings.data.toList.map
    (·.signedHeader1.message.proposerIndex)).Nodup
  /-- Each attester slashing is valid, after the slashings before it in the block. -/
  attesterSlashings : ∀ (position : Nat) (slashing : AttesterSlashing preset fork),
    body.attesterSlashings.data[position]? = some slashing →
    ValidAttesterSlashing config checks state
      (body.proposerSlashings.data.toList.map (·.signedHeader1.message.proposerIndex) ++
        (body.attesterSlashings.data.toList.take position).flatMap slashingIndices) slashing
  /-- Each attestation is valid. -/
  attestations : ∀ attestation ∈ body.attestations.data,
    ValidAttestation config checks state (Nat.le_trans (by decide) gloas) attestation
  /-- From PQ the attestations carry at most the cap of signatures of the orbit. -/
  orbitCount : ∀ pq : .pq ≤ fork, ∃ count,
    getOrbitAttestationSignatureCount state pq body = .ok count ∧
      count ≤ preset.MAX_ORBIT_ATTESTATION_SIGNATURES_PER_BLOCK.toNat

section Steps

variable {engine : ExecutionEngine preset fork}
  {state input proposed first : BeaconState preset fork} {block : BeaconBlock preset fork}

/-! ## The slashings -/

/-- **The slashings of a valid block succeed** where its operations start. -/
theorem slashings_exists_ok_of_operationsInput {gloas : .glamsterdam ≤ fork}
    -- Each validator of the state before the block may withdraw no earlier than it exits.
    (ordered : ExitsOrdered state)
    -- The state where the operations start has room for slashings.
    (room : SlashingRoom config input)
    -- The slashings and the attestations of the block are valid on the state before it.
    (valid : ValidVotes config checks state gloas block.body)
    -- The operations of the block start at `input`.
    (started : OperationsInput config checks engine state block input) :
    -- The proposer slashings succeed.
    ∃ proposed first,
      block.body.proposerSlashings.data.toList.foldlM (processProposerSlashing config checks)
        input = .ok proposed ∧
      -- The attester slashings then succeed, and the state after them has room for slashings.
      block.body.attesterSlashings.data.toList.foldlM (processAttesterSlashing config checks)
        proposed = .ok first ∧ SlashingRoom config first := by
  have frame := (frame_operationsInput started).toFrame
  obtain ⟨proposed, first, proposedOk, slashedOk, roomed, -⟩ := slashings_exists_ok_of_valid
    gloas room
    (fun slashing member => by
      have before := valid.proposerSlashings slashing (Array.mem_toList_iff.mp member)
      refine before.of_frame frame fun validator read => ?_
      obtain ⟨old, found, slashable, -⟩ := before.slashable
      obtain ⟨current, readAgain, still⟩ :=
        isSlashableValidator_operationsInput gloas ordered started found slashable
      cases read.symm.trans readAgain
      exact still)
    valid.proposersApart
    (fun position slashing found => (valid.attesterSlashings position slashing
      (by simpa using found)).of_frame frame fun index _ outside _ read slashable =>
        ⟨outside, isSlashableValidator_operationsInput gloas ordered started read slashable⟩)
  exact ⟨proposed, first, proposedOk, slashedOk, roomed⟩

/-! ## The attestations -/

/-- The steps before the attestations keep the active indices and the seed of a recent epoch. -/
private theorem committeeReads_slashed
    -- The seed lookahead plus two is below the number of RANDAO mixes kept.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The operations of the block start at `input`.
    (started : OperationsInput config checks engine state block input)
    -- The proposer slashings take `input` to `proposed`.
    (proposedOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposed)
    -- The attester slashings take `proposed` to `first`.
    (slashedOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposed = .ok first)
    -- The epoch is the previous or the current epoch of the state before the block.
    {epoch : Epoch} (recent : epoch = getPreviousEpoch state ∨ epoch = getCurrentEpoch state) :
    -- The steps form a block frame and keep every read of an attesting set.
    BlockFrame state first ∧ SetsKept state first ∧
      -- They keep the active indices of the epoch.
      getActiveValidatorIndicesChecked first epoch =
        getActiveValidatorIndicesChecked state epoch ∧
      -- They keep the attester seed of the epoch.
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
theorem ValidAttestation.slashed {electra : .pectra ≤ fork}
    -- The seed lookahead plus two is below the number of RANDAO mixes kept.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- From PQ every member of an attesting set of the state is a registry position.
    (inRange : AttestingSetsInRange state)
    -- The operations of the block start at `input`.
    (started : OperationsInput config checks engine state block input)
    -- The proposer slashings take `input` to `proposed`.
    (proposedOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposed)
    -- The attester slashings take `proposed` to `first`.
    (slashedOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposed = .ok first)
    -- The attestation is valid on the state before the block.
    {attestation : Attestation preset fork}
    (valid : ValidAttestation config checks state electra attestation) :
    -- It is also valid on the state after the slashings.
    ValidAttestation config checks first electra attestation := by
  obtain ⟨frame, -, active, seed⟩ := committeeReads_slashed apart started proposedOk slashedOk
    valid.data.recent
  exact valid.of_kept frame.toFrame inRange frame.blockRoots active seed

/-- The count of orbit signatures after the attestations is that before the block. -/
private theorem orbitCount_attested (gloas : .glamsterdam ≤ fork) (pq : .pq ≤ fork)
    -- The fork is Electra or later.
    {electra : .pectra ≤ fork}
    -- The seed lookahead plus two is below the number of RANDAO mixes kept.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The operations of the block start at `input`.
    (started : OperationsInput config checks engine state block input)
    -- The proposer slashings take `input` to `proposed`.
    (proposedOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposed)
    -- The attester slashings take `proposed` to `first`.
    (slashedOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposed = .ok first)
    -- Each attestation of the block is valid on the state before it.
    (valid : ∀ attestation ∈ block.body.attestations.data,
      ValidAttestation config checks state electra attestation)
    {attested : BeaconState preset fork} {parentSlot : Slot}
    -- The attestations take `first` to `attested`.
    (attestedOk : block.body.attestations.data.toList.foldlM
      (processAttestation config checks · parentSlot ·) first = .ok attested) :
    -- The count of orbit signatures on `attested` is that on the state before the block.
    getOrbitAttestationSignatureCount attested pq block.body =
      getOrbitAttestationSignatureCount state pq block.body := by
  have reads : ∀ attestation ∈ block.body.attestations.data.toList,
      getAttestingSet attested pq attestation.data.target.epoch =
        getAttestingSet state pq attestation.data.target.epoch ∧
      getAttestingIndices attested attestation = getAttestingIndices state attestation := by
    intro attestation member
    have data := (valid attestation (Array.mem_toList_iff.mp member)).data
    obtain ⟨-, sets, active, seed⟩ := committeeReads_slashed apart started proposedOk slashedOk
      data.recent
    -- The attestations change only balances, flags and pending payments.
    obtain ⟨_, _, _, _, rfl⟩ := foldlM_processAttestation_shape
      (Nat.le_trans (by decide) gloas) attestedOk
    refine ⟨sets.getAttestingSet_eq pq _, ?_⟩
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

/-- The most attesters that the attestations of a block can have.

From PQ the block caps their signatures, and before it their number and the size of each. -/
def attesterCap (preset : Preset) (fork : Base.Fork) : Nat :=
  if .pq ≤ fork then preset.MAX_ATTESTATION_SIGNATURES_PER_BLOCK.toNat
  else (parameters preset fork).MAX_ATTESTATIONS.toNat * maxAttesters preset fork

/-- A bound on the attesters of one attestation, whose sum over a block is within the cap. -/
private def attesterBound (attestation : Attestation preset fork) : Nat :=
  if .pq ≤ fork then attestation.aggregationBits.bits.count true else maxAttesters preset fork

/-- The bounds on the attesters of the attestations of a block sum to at most the cap. -/
private theorem attesterBound_sum_le {body : BeaconBlockBody preset fork}
    (counted : .pq ≤ fork → hasValidSignatureCounts body = true) :
    (body.attestations.data.toList.map attesterBound).sum ≤ attesterCap preset fork := by
  by_cases pq : .pq ≤ fork
  rotate_left
  · have few := body.attestations.size_le_limit
    have same : attesterBound = fun _ : Attestation preset fork => maxAttesters preset fork :=
      funext fun _ => ite_eq_right pq
    rw [same, attesterCap, ite_eq_right pq, List.map_const', List.sum_replicate, smul_eq_mul,
      Array.length_toList]
    exact Nat.mul_le_mul_right _ few
  have counted := counted pq
  have same : attesterBound = fun attestation : Attestation preset fork =>
      attestation.aggregationBits.bits.count true := funext fun _ => ite_eq_left pq
  rw [same, attesterCap, ite_eq_left pq]
  simp only [hasValidSignatureCounts, getAttestationSignatureCount, Bool.and_eq_true,
    decide_eq_true_eq, ← Array.foldl_toList] at counted
  have sum : ∀ (items : List (Attestation preset fork)) (start : Nat),
      items.foldl (fun n a => n + a.aggregationBits.bits.count true) start =
        start + (items.map (·.aggregationBits.bits.count true)).sum := by
    intro items
    induction items with
    | nil => simp
    | cons one rest ih => intro start; simp [ih, Nat.add_assoc]
  rw [sum] at counted
  omega

/-- **The slashings and the attestations of a valid block succeed** where they start.

The attestations keep the count of orbit signatures, which PQ caps after them.

They also keep the room for the voluntary exits after them. -/
theorem votes_exists_ok_of_valid {gloas : .glamsterdam ≤ fork}
    -- The seed lookahead plus two is below the number of RANDAO mixes kept.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (ordered : ExitsOrdered state) (inRange : AttestingSetsInRange state)
    (nodup : AttestingSetsNodup state)
    (valid : ValidVotes config checks state gloas block.body)
    (started : OperationsInput config checks engine state block input)
    (room : SlashingRoom config input)
    {budget scoreBound scale : Nat}
    -- The state after the slashings has room for the attestations.
    (attesting : ∀ proposed first,
      block.body.proposerSlashings.data.toList.foldlM (processProposerSlashing config checks)
        input = .ok proposed →
      block.body.attesterSlashings.data.toList.foldlM (processAttesterSlashing config checks)
        proposed = .ok first →
      AttestationRoom budget scoreBound scale (attesterCap preset fork) first)
    (parentSlot : Slot) :
    -- The proposer slashings succeed.
    ∃ proposed first attested,
      block.body.proposerSlashings.data.toList.foldlM (processProposerSlashing config checks)
        input = .ok proposed ∧
      -- The attester slashings succeed after them.
      block.body.attesterSlashings.data.toList.foldlM (processAttesterSlashing config checks)
        proposed = .ok first ∧
      -- The attestations succeed after them.
      block.body.attestations.data.toList.foldlM
        (processAttestation config checks · parentSlot ·) first = .ok attested ∧
      -- From PQ the count of orbit signatures after them is that before the block.
      (∀ pq : .pq ≤ fork, getOrbitAttestationSignatureCount attested pq block.body =
        getOrbitAttestationSignatureCount state pq block.body) ∧
      -- The room for exits stays, and the budget rises by the rewards of the proposer at most.
      ExitRoom config attested 0 ∧ WithinBudget (budget + attesterCap preset fork *
        (64 * (preset.baseRewardCeilingAt fork * max 1 scale)) / 448) scoreBound attested := by
  obtain ⟨proposed, first, proposedOk, slashedOk, roomed⟩ :=
    slashings_exists_ok_of_operationsInput ordered room valid started
  obtain ⟨attested, attestedOk, spent, spentLe, holds, -⟩ :=
    foldlM_processAttestation_exists_ok_of_valid gloas parentSlot
      (attesting proposed first proposedOk slashedOk) attesterBound
      (attesterBound_sum_le valid.signatureCounts)
      (fun attestation member attesters attestersOk => by
        have fits := valid.attestations attestation (Array.mem_toList_iff.mp member)
        unfold attesterBound
        split
        · -- Each attester sets one bit.
          rename_i pq
          obtain ⟨-, -, active, seed⟩ := committeeReads_slashed apart started proposedOk slashedOk
            fits.data.recent
          rw [fits.data.slotEpoch] at active seed
          rw [getAttestingIndices_eq_of_seed active seed] at attestersOk
          exact Nat.le_of_eq (length_getAttestingIndices_of_nodup pq nodup
            (fits.checkAttestationCommittees gloas) attestersOk)
        · exact (length_getAttestingIndices_le attestersOk).trans
            attestation.aggregationBits.size_le_limit)
      fun attestation member => (valid.attestations attestation
        (Array.mem_toList_iff.mp member)).slashed apart inRange started proposedOk slashedOk
  have raised := Nat.add_le_add_left spentLe budget
  refine ⟨proposed, first, attested, proposedOk, slashedOk, attestedOk, fun pq =>
    orbitCount_attested gloas pq apart started proposedOk slashedOk valid.attestations attestedOk,
    ?_, holds.within, holds.matched, holds.capped, holds.funded.trans raised,
    holds.slashed.trans raised, holds.scored, fun electra =>
      ⟨(holds.carried electra).1.trans raised, (holds.carried electra).2.trans raised⟩⟩
  -- The attestations change only balances, flags and pending payments.
  obtain ⟨_, _, _, _, rfl⟩ := foldlM_processAttestation_shape
    (Nat.le_trans (by decide) gloas) attestedOk
  have exits := roomed.exits
  exact ⟨exits.exitQuotient, exits.consolidationQuotient, exits.increment, exits.minimum,
    exits.maximum, exits.activation, exits.delay, exits.within, exits.inRange, exits.held,
    exits.carried, exits.queue⟩

end Steps

/-! ## The whole block -/

/-- The conditions on the contents of a block from Gloas, on the state at its slot before it.

Only `exitsOpen` reads later states: those after the parent payload, the header and the withdrawals.

From Izar a block holds no voluntary exit, no change of credentials and no payload attestation. -/
structure ValidBlock (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (block : BeaconBlock preset fork) : Prop where
  /-- The header is that of the proposer of the slot, on the latest block. -/
  header : ValidHeader config checks state block
  /-- The requests of the parent payload are those that its bid commits to. -/
  parent : ValidParent config state gloas block.body
  /-- The bid is a self-build of no value, or one that an active builder signed and can pay. -/
  bid : ValidBid config checks state gloas block.body
  /-- The slashings and the attestations are valid. -/
  votes : ValidVotes config checks state gloas block.body
  /-- Each voluntary exit is valid. -/
  exits : ∀ signed ∈ block.body.exits, ValidVoluntaryExit config checks state signed
  /-- No two of them name one validator. -/
  exitsApart : (block.body.exits.toList.map (·.message.validatorIndex)).Nodup
  /-- No slashing of the block names the validator of an exit. -/
  exitsUnslashed : ∀ signed ∈ block.body.exits, signed.message.validatorIndex ∉
    block.body.proposerSlashings.data.toList.map (·.signedHeader1.message.proposerIndex) ++
      block.body.attesterSlashings.data.toList.flatMap slashingIndices
  /-- After the withdrawals of the block, such a validator stays, and no withdrawal waits for it. -/
  exitsOpen : ∀ signed ∈ block.body.exits, ExitOpenAfterWithdrawals config checks state gloas
    block signed.message.validatorIndex
  /-- Each change of credentials is valid. -/
  changes : ∀ signed ∈ block.body.credentialChanges,
    ValidCredentialChange config checks state signed
  /-- No two of them name one validator. -/
  changesApart : (block.body.credentialChanges.toList.map (·.message.validatorIndex)).Nodup
  /-- Each payload attestation is valid. -/
  payloadVotes : ∀ attestation ∈ block.body.payloadVotes,
    ValidPayloadAttestation config checks state gloas block.parentRoot attestation
  /-- Before Izar the sync aggregate is valid. -/
  sync : ∀ during : .altair ≤ fork ∧ fork < .izar,
    ValidSyncAggregate config checks state during (block.body.syncAggregate during)

/-- What the checked arithmetic of a block needs of the state, beyond the block. -/
structure BlockRoom (config : Config) (checks : SignatureChecks)
    (engine : ExecutionEngine preset fork) (state : BeaconState preset fork)
    (gloas : .glamsterdam ≤ fork) (block : BeaconBlock preset fork)
    (budget scoreBound scale : Nat) : Prop where
  /-- The steps before the operations have room. -/
  start : StartRoom config state gloas block.body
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
    AttestationRoom budget scoreBound scale (attesterCap preset fork) first
  /-- Before Izar the members of the payload timeliness committees are in the registry. -/
  committees : fork < .izar → PtcMembersInside state
  /-- Before Izar the rewards of the sync aggregate have room. -/
  sync : ∀ during : .altair ≤ fork ∧ fork < .izar,
    SyncAggregateRoom budget scoreBound state during
  /-- Before Izar they fit above the rewards of the attestations. -/
  rewards : fork < .izar → budget + attesterCap preset fork *
    (64 * (preset.baseRewardCeilingAt fork * max 1 scale)) / 448 + 2 ^ 59 ≤ 2 ^ 64

/-- **The operations of a valid block succeed** where they start.

The state after its attestations keeps the budget, raised by the rewards of the proposer. -/
theorem operationsGloasRun_exists_of_valid {engine : ExecutionEngine preset fork}
    -- The state before the block and the state where its operations start, from Gloas.
    {state input : BeaconState preset fork} {gloas : .glamsterdam ≤ fork}
    {block : BeaconBlock preset fork} {budget scoreBound scale : Nat}
    -- The seed lookahead plus two is below the number of RANDAO mixes kept.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The contents of the block are valid on the state before it.
    (valid : ValidBlock config checks state gloas block)
    -- The checked arithmetic of the block has room in that state.
    (room : BlockRoom config checks engine state gloas block budget scoreBound scale)
    -- The operations of the block start at `input`.
    (started : OperationsInput config checks engine state block input) (parentSlot : Slot) :
    -- The operations succeed, and after the attestations the budget rises by the proposer rewards.
    ∃ run : OperationsGloasRun config checks input block.body gloas parentSlot,
      WithinBudget (budget + attesterCap preset fork *
        (64 * (preset.baseRewardCeilingAt fork * max 1 scale)) / 448) scoreBound
          run.attested := by
  obtain ⟨proposed, first, attested, proposedOk, slashedOk, attestedOk, kept, exits, holds⟩ :=
    votes_exists_ok_of_valid apart room.start.invariant.exitsOrdered
      room.slashings.exits.inRange room.nodup valid.votes started
      (room.slashings.operationsInput gloas apart room.requests.exits started)
      (fun proposed first proposedOk slashedOk => room.attesting first ⟨input, proposed, started,
        by rw [← Array.foldlM_toList]; exact proposedOk,
        by rw [List.take_of_length_le (by simp)]; exact slashedOk⟩) parentSlot
  obtain ⟨bound, opens, queues, below, fits⟩ := exits.queue
  obtain ⟨exited, exitedOk⟩ := foldlM_processVoluntaryExit_exists_ok_of_valid
    (exits := block.body.exits.toList) gloas exits.exitQuotient exits.increment exits.minimum
    exits.within (exits.summed gloas) opens (fun electra => (queues electra).1) below
    (fun electra => by have := exits.carried electra; omega) exits.inRange exits.held (by omega)
    (fun signed member => by
      have named := Array.mem_toList_iff.mp member
      exact (valid.exits signed named).attested gloas (valid.exitsOpen signed named)
        (valid.exitsUnslashed signed named) started proposedOk slashedOk attestedOk)
    valid.exitsApart
  obtain ⟨changed, changedOk⟩ := foldlM_processBlsToExecutionChange_exists_ok_of_valid
    (changes := block.body.credentialChanges.toList)
    (fun signed member => (valid.changes signed (Array.mem_toList_iff.mp member)).exited started
      proposedOk slashedOk attestedOk exitedOk) valid.changesApart
  have payloadAttestedOk : block.body.payloadVotes.toList.foldlM
      (processPayloadAttestation config checks · gloas ·) changed = .ok changed := by
    by_cases before : fork < .izar
    · have votes := fun attestation (member : attestation ∈ block.body.payloadVotes.toList) =>
        (valid.payloadVotes attestation (Array.mem_toList_iff.mp member)).changed
          (room.committees before) started proposedOk slashedOk attestedOk exitedOk changedOk
      generalize block.body.payloadVotes.toList = attestations at votes
      cases attestations with
      | nil => rfl
      | cons one rest =>
        exact foldlM_processPayloadAttestation_eq_ok_of_valid before
          (votes one List.mem_cons_self).1 fun attestation member =>
            (votes attestation member).2
    · simp [BeaconBlockBody.payloadVotes, before, pure, Except.pure]
  refine ⟨⟨proposed, first, attested, exited, changed, changed, valid.votes.signatureCounts,
    proposedOk, slashedOk, attestedOk, exitedOk, changedOk, payloadAttestedOk, fun pq => ?_⟩, holds⟩
  rw [kept pq]
  exact valid.votes.orbitCount pq

/-- **A valid block from Gloas passes all its steps**, on a state at its slot with room for it. -/
theorem processBlock_exists_ok_of_valid [LawfulSszType (BeaconBlockBody preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {engine : ExecutionEngine preset fork} {state : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {block : BeaconBlock preset fork} {budget scoreBound scale : Nat}
    -- An epoch has at least one slot.
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    -- The preset meets the bounds that the withdrawals need.
    (fits : preset.WithdrawalsFit)
    -- The seed lookahead plus two is below the number of RANDAO mixes kept.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The contents of the block are valid on the state before it.
    (valid : ValidBlock config checks state gloas block)
    -- The checked arithmetic of the block has room in that state.
    (room : BlockRoom config checks engine state gloas block budget scoreBound scale) :
    -- The block passes all its steps.
    ∃ after, processBlock config checks engine state block = .ok after := by
  obtain ⟨input, started⟩ := operationsInput_exists_of_valid (engine := engine) slots fits
    valid.header valid.parent valid.bid room.start
    (parentRequestsPass_of_room gloas (owed := 0) (Nat.le_refl _) room.requests)
  obtain ⟨run, holds⟩ := operationsGloasRun_exists_of_valid apart valid room started
    state.latestBlockHeader.slot
  have altair : .altair ≤ fork := Nat.le_trans (by decide) gloas
  have operated : processOperations config checks input block.body state.latestBlockHeader.slot =
      .ok run.result := by
    simp only [processOperations, gloas, ↓reduceDIte]
    exact processOperationsGloas_eq_result run
  -- Before Izar the sync aggregate comes last.
  obtain ⟨after, synced⟩ : ∃ after, (if before : fork < .izar then
      processSyncAggregate config checks run.result ⟨altair, before⟩
        (block.body.syncAggregate ⟨altair, before⟩) else pure run.result) = .ok after := by
    by_cases before : fork < .izar
    · simp only [before, ↓reduceDIte]
      exact run.processSyncAggregate_exists_ok_of_valid started (room.sync ⟨altair, before⟩)
        (fun balance member => by
          have low := holds.balance_le balance member
          have := room.rewards before
          omega) (valid.sync ⟨altair, before⟩)
    · exact ⟨run.result, by simp only [before, ↓reduceDIte]; rfl⟩
  obtain ⟨first, rfl⟩ := started.exists_run
  refine ⟨after, ?_⟩
  simp only [processBlock, processBlockAltair, altair, ↓reduceDIte,
    stateBeforeOperations_eq_result first, operated, bind, Except.bind]
  exact synced

/-- The proposer signed a block: with a BLS key before Izar, and a leanXMSS key from Izar. -/
structure ValidBlockSignature (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (signed : SignedBeaconBlock preset fork) : Prop where
  /-- Before Izar the BLS signature verifies under the key of the proposer. -/
  bls : ∀ (before : fork < .izar) (validator : Validator),
    getValidator state signed.message.proposerIndex = .ok validator →
      BlsSigned config checks state validator.pubkey DOMAIN_BEACON_PROPOSER none signed.message
        (signed.signature before)
  /-- From Izar the leanXMSS signature does. -/
  xmss : ∀ izar : .izar ≤ fork, XmssSigned config checks state
    (getValidatorXmssPubkey state (Nat.le_trans (by decide) izar) signed.message.proposerIndex)
    DOMAIN_BEACON_PROPOSER none signed.message (signed.xmssSignature izar)

/-- **A valid signed block from Gloas applies** to a state at its slot with room for it.

The proposer signed the block, and the block names the root of the state after it. -/
theorem applySignedBlock_exists_ok_of_valid [LawfulSszType (BeaconBlockBody preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {engine : ExecutionEngine preset fork} {state : BeaconState preset fork}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    {budget scoreBound scale : Nat}
    -- An epoch has at least one slot.
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    -- The preset meets the bounds that the withdrawals need.
    (fits : preset.WithdrawalsFit)
    -- The seed lookahead plus two is below the number of RANDAO mixes kept.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The contents of the block are valid on the state before it.
    (valid : ValidBlock config checks state gloas signed.message)
    -- The checked arithmetic of the block has room in that state.
    (room : BlockRoom config checks engine state gloas signed.message budget scoreBound scale)
    -- When the result is validated, the proposer signed the block.
    (signature : validateResult = true → ValidBlockSignature config checks state signed)
    -- Then the state root of the block is also the root of the state that its steps give.
    (rooted : validateResult = true → ∀ after,
      processBlock config checks engine state signed.message = .ok after →
        hashTreeRoot after = .ok signed.message.stateRoot) :
    -- The signed block applies.
    ∃ after, applySignedBlock config checks engine state signed validateResult = .ok after := by
  obtain ⟨after, processed⟩ :=
    processBlock_exists_ok_of_valid (engine := engine) slots fits apart valid room
  have verified : validateResult = true →
      verifyBlockSignature config checks state signed = .ok true := fun validate => by
    obtain ⟨proposer, found, -⟩ := valid.header.unslashed
    by_cases izar : .izar ≤ fork
    · obtain ⟨domain, root, domainOk, rootOk, verifies⟩ := (signature validate).xmss izar
      simp only [getValidatorXmssPubkey, getValidator_eq_ok_iff.mp found] at verifies
      simp only [verifyBlockSignature, izar, ↓reduceDIte, found, domainOk, rootOk, verifies,
        liftAccessor, liftSsz, Except.mapError, bind, Except.bind, pure, Except.pure]
    · obtain ⟨domain, root, domainOk, rootOk, verifies⟩ :=
        (signature validate).bls (Nat.lt_of_not_le izar) proposer found
      simp only [verifyBlockSignature, izar, ↓reduceDIte, found, domainOk, rootOk, verifies,
        liftAccessor, liftSsz, Except.mapError, bind, Except.bind, pure, Except.pure]
  exact ⟨after, applySignedBlock_eq_result
    { signatureOk := verified, processed := after, processedOk := processed,
      rootOk := fun validate => rooted validate after processed }⟩

end EthLib.Consensus
