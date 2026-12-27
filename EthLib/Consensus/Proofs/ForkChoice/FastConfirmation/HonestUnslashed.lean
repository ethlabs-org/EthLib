module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
public import EthLib.Consensus.Proofs.ForkChoice.HonestEquivocators
import EthLib.Consensus.Proofs.ForkChoice.BlockAgreement
import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.SlashedNames

/-!
# Proofs: honest validators stay unslashed in the states that honest stores count

A block slashes a validator only through a slashing that names it.

An attester slashing can slash only validators in both attestations, and no honest one is.

So only a proposer slashing is left, and `HonestProposersNotNamed` assumes that none names it.

The network model does not track who signed a block, so it cannot rule that slashing out.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- No block that an honest store holds has a proposer slashing of an honest validator.

An assumption on the run up to the time `last`.

The anchor block is left out, since the anchor state already shows whom it slashed.

An honest proposer signs one block in a slot, so no such slashing should exist.

The model does not derive it: a block carries no statement of its proposer (`statements`). -/
def HonestProposersNotNamed (last : ℕ) : Prop :=
  ∀ w ∈ J, ∀ k, (e.world k).time ≤ last → ∀ (root : Root) (block : BeaconBlock preset fork),
    ((e.world k).state w).blocks[root]? = some block → block ≠ anchorBlock →
    ∀ slashing ∈ block.body.proposerSlashings.data.toList,
      slashing.signedHeader1.message.proposerIndex ∉ J

/-- The votes of each attester slashing in an accepted block conflict. -/
private theorem slashable_of_stateTransition
    -- Two states, an execution engine and a signed block.
    {state after : BeaconState preset fork} {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork}
    -- The block takes `state` to `after`.
    (ok : stateTransition config checks engine state signed true = .ok after)
    {slashing : AttesterSlashing preset fork}
    -- It carries the slashing.
    (carried : slashing ∈ signed.message.body.attesterSlashings.data.toList) :
    -- The two votes of the slashing can be slashed together.
    isSlashableAttestationData slashing.attestation1.data slashing.attestation2.data = true := by
  obtain ⟨run, -⟩ := stateTransition_steps ok
  obtain ⟨_, _, _, _, -, -, slashings, -⟩ := processBlock_folds run.block.processedOk
  obtain ⟨_, _, _, _, -, -, accepted⟩ := foldlM_ok_of_mem carried slashings
  exact (processAttesterSlashing_checks accepted).1

/-- **No honest validator is slashed in a state that an honest store counts, up to `last`.**

Its votes never conflict, so it is not in both attestations of an accepted attester slashing.

It can be in one of them, which does not slash it.

The network model does not track who signed a block, so proposer slashings stay an assumption. -/
theorem Execution.honestCountedStatesUnslashed
    -- The store of the anchor, and a time.
    {anchor : Store preset fork} {last : ℕ}
    -- A slot has a positive duration.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- The fork-choice store built from the anchor is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts there.
    (initial : ∀ w ∈ J, e.start w = anchor)
    -- No honest validator is slashed in the anchor state.
    (clean : ∀ v ∈ J, (slashedFlagAt anchorState v.toNat).getD false = false)
    -- No held block has a proposer slashing of an honest validator.
    (proposers : HonestProposersNotNamed (e := e) last) :
    -- Then each state counted up to that time shows them unslashed.
    HonestCountedStatesUnslashed (e := e) last := by
  intro w receiver k state time counted v honest
  have reachable := e.reachable
    (fun a ha => (initial a ha) ▸ Store.Reachable.anchor anchored) k w receiver
  obtain ⟨root, base, held, counted⟩ := counted
  -- Empty slots keep each flag, so the held state decides.
  suffices flag : (slashedFlagAt base v.toNat).getD false = false by
    rcases counted with rfl | ⟨_, _, _, _, -, -, -, slotsOk⟩
    · exact flag
    · rw [slashedFlagAt_processSlots slotsOk]
      exact flag
  -- An induction along the blocks of the store.
  refine reachable.blockState_induction reachable.blockStatesFromParents
    (fun _ state => (slashedFlagAt state v.toNat).getD false = false) (fun _ _ => clean v honest)
    ?_ held
  intro root block parentState after _ _ signed found _ notAnchor _ message _ transitioned before
  -- The held block came in a message that the holder received, since only the anchor is initial.
  obtain ⟨sent, member, sentMessage⟩ : ∃ sent : SignedBeaconBlock preset fork,
      .block sent ∈ (e.world k).sent ∧ sent.message = block := by
    rcases e.exists_signed_of_blocks found with ⟨started, -⟩ |
      ⟨sent, _, _, member, same, -⟩
    · rw [initial w receiver] at started
      obtain ⟨_, -, blocks, -⟩ := getForkchoiceStore_maps anchored
      rw [blocks, getElem?_insert_root] at started
      split at started
      · exact absurd (Option.some.inj started).symm notAnchor
      · simp at started
    · exact ⟨sent, e.view_subset_sent k w member, same⟩
  by_contra marked
  have marked : slashedFlagAt after v.toNat = some true := by
    revert marked
    cases slashedFlagAt after v.toNat with
    | none => simp
    | some flag => cases flag <;> simp
  obtain ⟨run, rfl⟩ := stateTransition_steps transitioned
  rcases processBlock_slashed_of_slashed run.block.processedOk marked with
    earlier | ⟨slashing, carried, named⟩ | ⟨slashing, carried, index, both, named⟩
  · -- The slots before the block keep the flag of the parent state.
    have kept := slashedFlagAt_processSlots run.advancedOk v.toNat
    rw [before, earlier] at kept
    simp at kept
  · -- A proposer slashing names no honest validator, by assumption.
    refine proposers w receiver k time root block found notAnchor slashing (message ▸ carried) ?_
    rwa [UInt64.toNat_inj.mp named]
  · -- An attester slashing holds two votes of the validator that conflict, against its duty.
    obtain rfl := UInt64.toNat_inj.mp named
    obtain ⟨first, second⟩ := List.mem_filter.mp (mem_sortedSet.mp both)
    have carriedSent : slashing ∈ sent.message.body.attesterSlashings.data := by
      rw [sentMessage, ← message]
      exact Array.mem_toList_iff.mp carried
    have conflict := slashable_of_stateTransition transitioned carried
    rw [e.isSlashableAttestationData_honest slots k honest member member
      (.inr ⟨slashing, carriedSent, .inl ⟨Array.mem_toList_iff.mp first, rfl⟩⟩)
      (.inr ⟨slashing, carriedSent, .inr ⟨by simpa using of_decide_eq_true second, rfl⟩⟩)]
      at conflict
    exact Bool.false_ne_true conflict

end EthLib.Consensus.Models.Network
