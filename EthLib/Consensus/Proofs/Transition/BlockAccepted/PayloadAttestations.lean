module

public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.PtcMembers
-- The proofs use the private frame of the window of payload timeliness committees.
import all EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.ValidatorKeys

/-!
# Proofs: the valid payload attestations of a Gloas or Heze block succeed

A payload attestation votes on the payload of the parent block, as [EIP-7732] specifies.

The conditions on it are facts on the vote, on the parent root and on the state before the block.

A payload attestation changes nothing in the state, so valid ones succeed in any order.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-- A vote for the parent block by members of the payload timeliness committee of its slot. -/
structure ValidPayloadAttestation (config : Config) (checks : SignatureChecks)
    (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork) (parentRoot : Root)
    (attestation : PayloadAttestation preset) : Prop where
  /-- The vote is on the parent of the block. -/
  parent : attestation.data.beaconBlockRoot = parentRoot
  /-- Its slot is the slot before that of the state. -/
  slot : attestation.data.slot.toNat + 1 = state.slot.toNat
  /-- Some member of the committee of that slot votes, and the voters signed the data. -/
  signed : ∃ committee, getPtc config state gloas attestation.data.slot = .ok committee ∧
    ptcAttesters committee attestation.aggregationBits ≠ [] ∧
    ∃ domain root, getDomain config state DOMAIN_PTC_ATTESTER
        (some (computeEpochAtSlot preset attestation.data.slot)) = .ok domain ∧
      computeSigningRoot attestation.data domain = .ok root ∧
      -- The keys are those of the voters, in order of index, with repeats.
      checks.fastAggregateVerify
        (((ptcAttesters committee attestation.aggregationBits).mergeSort (· ≤ ·)).filterMap
          fun index => (state.validators.data[index.toNat]?).map (·.pubkey)).toArray
        (bytesOfVector root) attestation.signature = true

/-- **A valid payload attestation succeeds**, and keeps the state.

The members of the committees must be validators, which `Run.ptcMembersInside` proves on a chain. -/
theorem processPayloadAttestation_eq_ok_of_valid {gloas : .glamsterdam ≤ fork}
    {attestation : PayloadAttestation preset} (early : fork < .izar)
    (inside : PtcMembersInside state)
    (valid : ValidPayloadAttestation config checks state gloas
      state.latestBlockHeader.parentRoot attestation) :
    processPayloadAttestation config checks state gloas attestation = .ok state := by
  obtain ⟨committee, read, voted, domain, root, domainOk, rootOk, verified⟩ := valid.signed
  obtain ⟨indexed, indexedOk⟩ :
      ∃ indexed, getIndexedPayloadAttestation config state gloas attestation = .ok indexed := by
    simp only [getIndexedPayloadAttestation, read, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩
  obtain ⟨committee', read', indices, data, signature⟩ :=
    getIndexedPayloadAttestation_spec indexedOk
  obtain rfl := Except.ok.inj (read.symm.trans read')
  have accepted : isValidIndexedPayloadAttestation config checks state indexed = .ok true := by
    refine isValidIndexedPayloadAttestation_eq_ok_true_iff.mpr ⟨?_, ?_, ?_, domain, root, ?_⟩
    · rw [indices]
      intro empty
      have lengths := congrArg List.length empty
      simp only [List.length_mergeSort, List.length_nil] at lengths
      exact voted (List.length_eq_zero_iff.mp lengths)
    · rw [indices]
      exact mergeSort_sorted _
    · intro index listed
      rw [indices, List.mem_mergeSort] at listed
      exact inside.getPtc read index (mem_of_ptcAttesters listed)
    · rw [data, indices, signature]
      exact ⟨domainOk, rootOk, verified⟩
  have late : ¬.izar ≤ fork := Nat.not_le_of_lt early
  unfold processPayloadAttestation
  simp only [late, ↓reduceIte, valid.parent, valid.slot, ensure, indexedOk,
    liftAccessor, Except.mapError, accepted, bind, Except.bind, pure, Except.pure]

/-- **The valid payload attestations of a block succeed**, and keep the state. -/
theorem foldlM_processPayloadAttestation_eq_ok_of_valid {gloas : .glamsterdam ≤ fork}
    {attestations : List (PayloadAttestation preset)} (early : fork < .izar)
    (inside : PtcMembersInside state)
    (valid : ∀ attestation ∈ attestations, ValidPayloadAttestation config checks state gloas
      state.latestBlockHeader.parentRoot attestation) :
    attestations.foldlM (processPayloadAttestation config checks · gloas ·) state =
      .ok state := by
  induction attestations with
  | nil => rfl
  | cons first rest ih =>
    rw [List.foldlM_cons, processPayloadAttestation_eq_ok_of_valid early inside
      (valid first List.mem_cons_self)]
    exact ih fun attestation listed => valid attestation (List.mem_cons_of_mem _ listed)

/-! ## The steps of a block before its payload attestations -/

/-- A step that keeps the window of committees and the latest block header. -/
private def VotesKept (state after : BeaconState preset fork) : Prop :=
  after.ptcWindow = state.ptcWindow ∧ after.latestBlockHeader = state.latestBlockHeader

private theorem VotesKept.refl (state : BeaconState preset fork) : VotesKept state state :=
  ⟨rfl, rfl⟩

private theorem VotesKept.trans {first second third : BeaconState preset fork}
    (one : VotesKept first second) (two : VotesKept second third) : VotesKept first third :=
  ⟨two.1.trans one.1, two.2.trans one.2⟩

private theorem VotesKept.foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (each : ∀ s x t, step s x = .ok t → VotesKept s t) {items : List α}
    (ok : items.foldlM step state = .ok after) : VotesKept state after :=
  foldlM_ok_rel VotesKept .refl .trans each ok

/-- **A vote that is valid before a block is valid where the payload attestations of it start.**

The members of the committees are then validators too. -/
theorem ValidPayloadAttestation.changed {attestation : PayloadAttestation preset}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {input proposed first attested exited changed : BeaconState preset fork} {parentSlot : Slot}
    -- The fork is Gloas or later.
    {gloas : .glamsterdam ≤ fork}
    -- Each member of a committee of the window is a validator of the registry.
    (inside : PtcMembersInside state)
    (valid : ValidPayloadAttestation config checks state gloas block.parentRoot attestation)
    -- The steps before the payload attestations succeed.
    (started : OperationsInput config checks engine state block input)
    -- The proposer slashings of the block pass on the input state.
    (proposedOk : block.body.proposerSlashings.data.toList.foldlM
      (processProposerSlashing config checks) input = .ok proposed)
    -- Then the attester slashings of the block pass.
    (slashedOk : block.body.attesterSlashings.data.toList.foldlM
      (processAttesterSlashing config checks) proposed = .ok first)
    -- Then the attestations of the block pass.
    (attestedOk : block.body.attestations.data.toList.foldlM
      (processAttestation config checks · parentSlot ·) first = .ok attested)
    -- Then the voluntary exits of the block pass.
    (exitedOk : block.body.exits.toList.foldlM (processVoluntaryExit config checks) attested =
      .ok exited)
    -- Then the credential changes of the block pass.
    (changedOk : block.body.credentialChanges.toList.foldlM
      (processBlsToExecutionChange config checks) exited = .ok changed) :
    -- The committee members are validators, and the vote is valid after the credential changes.
    PtcMembersInside changed ∧ ValidPayloadAttestation config checks changed gloas
      changed.latestBlockHeader.parentRoot attestation := by
  have frame := (frame_operationsInput started).toFrame.trans <|
    (BlockFrame.foldlM (fun _ _ _ ok => frame_processProposerSlashing ok)
      proposedOk).toFrame.trans <|
    (BlockFrame.foldlM (fun _ _ _ ok => frame_processAttesterSlashing ok)
      slashedOk).toFrame.trans <|
    (Frame.foldlM (fun _ _ _ ok => frame_processAttestation ok) attestedOk).trans <|
    (BlockFrame.foldlM (fun _ _ _ ok => frame_processVoluntaryExit ok) exitedOk).toFrame.trans
      (BlockFrame.foldlM (fun _ _ _ ok => frame_processBlsToExecutionChange ok)
        changedOk).toFrame
  -- The header names the parent of the block, and the later steps keep it.
  obtain ⟨parented, headed, executed, revealed, paidOk, headerOk, executionOk, randaoOk,
    eth1Ok⟩ := started
  rw [dite_eq_left gloas] at paidOk
  have bellatrix : .bellatrix ≤ fork := Nat.le_trans (by decide) gloas
  rw [dite_eq_left bellatrix] at executionOk
  have paid := (SameSyncCommittees.processParentExecutionPayload paidOk).2.2.2.1
  obtain ⟨_, -, headedEq⟩ := processBlockHeader_eq headerOk
  have execution : VotesKept headed executed :=
    processBlockExecution_of_writes VotesKept (.refl _) (fun one two => one.trans two)
      (fun ok => ⟨(SameSyncCommittees.processWithdrawals ok).2.2.2.1,
        (payloadInputs_processWithdrawals ok).latestBlockHeader⟩) (fun _ _ => ⟨rfl, rfl⟩)
      executionOk
  have randao : VotesKept executed revealed := by
    obtain ⟨_, rfl⟩ := processRandao_eq randaoOk
    exact ⟨rfl, rfl⟩
  have eth1 : VotesKept revealed input := by
    split at eth1Ok
    · obtain ⟨-, -, rest⟩ := processEth1Data_eq eth1Ok
      rw [← rest]
      exact ⟨rfl, rfl⟩
    · cases eth1Ok
      exact .refl _
  have operated : VotesKept input changed :=
    (VotesKept.foldlM (fun _ _ _ ok => ⟨(SameSyncCommittees.processProposerSlashing ok).2.2.2.1,
      (payloadInputs_processProposerSlashing ok).latestBlockHeader⟩) proposedOk).trans <|
    (VotesKept.foldlM (fun _ _ _ ok => ⟨(SameSyncCommittees.processAttesterSlashing ok).2.2.2.1,
      (payloadInputs_processAttesterSlashing ok).latestBlockHeader⟩) slashedOk).trans <|
    (VotesKept.foldlM (fun _ _ _ ok => ⟨(SameSyncCommittees.processAttestation ok).2.2.2.1,
      (payloadInputs_processAttestation ok).latestBlockHeader⟩) attestedOk).trans <|
    (VotesKept.foldlM (fun _ _ _ ok => (writesRegistry_initiateValidatorExit
      (processVoluntaryExit_initiates ok)).keeps fun _ _ => ⟨rfl, rfl⟩) exitedOk).trans <|
    VotesKept.foldlM (fun _ _ _ ok => by
      obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
      exact (writesRegistry_setValidator run.nextOk).keeps fun _ _ => ⟨rfl, rfl⟩) changedOk
  have rest := execution.trans (randao.trans (eth1.trans operated))
  have window : changed.ptcWindow = state.ptcWindow := by
    rw [rest.1, headedEq]
    exact paid
  have parentRoot : changed.latestBlockHeader.parentRoot = block.parentRoot := by
    rw [rest.2, headedEq]
  refine ⟨inside.of_kept window frame.registryGrows, ?_⟩
  obtain ⟨committee, read, voted, domain, root, domainOk, rootOk, verified⟩ := valid.signed
  refine ⟨by rw [parentRoot]; exact valid.parent, by rw [frame.slot]; exact valid.slot,
    committee, ?_, voted, domain, root, ?_, rootOk, ?_⟩
  · have position : ptcWindowPosition config changed attestation.data.slot =
        ptcWindowPosition config state attestation.data.slot := by
      unfold ptcWindowPosition getCurrentEpoch
      rw [frame.slot]
    rw [← read]
    unfold getPtc
    rw [position, window, frame.slot]
  · rw [← domainOk]
    simp only [getDomain, getCurrentEpoch, frame.slot, frame.forkVersions,
      frame.genesisValidatorsRoot]
  · -- Each voter is a validator, and keeps its key.
    rw [← verified]
    congr 2
    refine filterMap_congr fun index listed => ?_
    have old := inside.getPtc read index
      (mem_of_ptcAttesters (List.mem_mergeSort.mp listed))
    obtain ⟨later, found, key⟩ := validators_getElem?_of_validatorKeys_prefix
      frame.pubkeysPrefix (Array.getElem?_eq_getElem old)
    rw [found, Array.getElem?_eq_getElem old, Option.map_some, Option.map_some, key]

end EthLib.Consensus
