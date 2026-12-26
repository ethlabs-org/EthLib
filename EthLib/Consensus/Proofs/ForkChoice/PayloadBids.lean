module

public import EthLib.Consensus.Proofs.ForkChoice.BlockStates
import EthLib.Consensus.Proofs.ForkChoice.StoreEntries
import EthLib.Consensus.Proofs.Transition.Payload
import EthLib.Consensus.Proofs.Transition.PayloadInputs

/-!
# Proofs: the payloads of a reachable store match the bids of their blocks

A store keeps a payload by the root of its block, once the payload passes its checks.

Those checks read the state after the block, and that state holds the bid of the block.

So each payload of a reachable store agrees with the block at its root and with the bid there.
-/

@[expose] public section

namespace EthLib.Consensus

open EthLib EthLib.Base EthLib.Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}
  {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset fork}

/-- Each payload that the store keeps passes the check against the block at its root and its bid. -/
def Store.PayloadsMatchBids (store : Store preset fork) : Prop :=
  ∀ (gloas : .glamsterdam ≤ fork) (root : Root) (envelope : ExecutionPayloadEnvelope preset fork),
    (store.payloads gloas)[root]? = some envelope →
      ∃ block, store.blocks[root]? = some block ∧
        let bid := (block.body.signedExecutionPayloadBid gloas).message
        executionPayloadEnvelopeMatchesBlock gloas envelope root block.slot block.parentRoot
          bid.parentBlockHash bid = .ok ()

/-- In a reachable store, the state of a known block holds the bid of that block.

Its latest block hash is the parent hash of that bid, since no later block has run on it.

The anchor state must hold the bid of the anchor block in the same way. -/
theorem Store.Reachable.blockState_bid
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The fork is Gloas or later.
    (gloas : .glamsterdam ≤ fork)
    -- The latest bid of the anchor state is the bid of the anchor block.
    (anchorBid : anchorState.latestExecutionPayloadBid gloas =
        (anchorBlock.body.signedExecutionPayloadBid gloas).message ∧
      -- Its latest block hash is the parent hash of that bid.
      anchorState.latestBlockHash gloas =
        (anchorBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash)
    {root : Root} {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    -- The store knows `block` at `root`.
    (found : store.blocks[root]? = some block)
    -- The store holds `state` at `root`.
    (stored : store.blockStates[root]? = some state) :
    -- The latest bid of the state is the bid of the block.
    state.latestExecutionPayloadBid gloas = (block.body.signedExecutionPayloadBid gloas).message ∧
      -- The latest block hash of the state is the parent hash of that bid.
      state.latestBlockHash gloas =
        (block.body.signedExecutionPayloadBid gloas).message.parentBlockHash := by
  obtain ⟨post, postOk, anchored, produced⟩ := reachable.blockStatesFromParents found
  rw [stored, Option.some.injEq] at postOk
  subst post
  by_cases same : block = anchorBlock
  · rw [anchored same, same]
    exact anchorBid
  · obtain ⟨parent, checks, engine, signed, -, message, -, transitioned⟩ := produced same
    obtain ⟨run, rfl⟩ := stateTransition_steps transitioned
    subst message
    have bid := latestExecutionPayloadBid_processBlock gloas run.block.processedOk
    exact ⟨bid, by rw [latestBlockHash_processBlock gloas run.block.processedOk, bid]⟩

/-- **In a reachable store, each payload matches the block at its root and the bid of that block.**

The anchor state must be the state after the anchor block, with no later block run on it. -/
theorem Store.Reachable.payloadsMatchBids
    -- The handlers build the store from the anchor block and the anchor state.
    (reachable : Store.Reachable config anchorState anchorBlock store)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The latest header of the anchor state has the parent root of the anchor block.
    (anchorParent : anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot)
    -- From Gloas, the latest bid of the anchor state is the bid of the anchor block.
    (anchorBid : ∀ gloas : .glamsterdam ≤ fork, anchorState.latestExecutionPayloadBid gloas =
        (anchorBlock.body.signedExecutionPayloadBid gloas).message ∧
      -- Its latest block hash is the parent hash of that bid.
      anchorState.latestBlockHash gloas =
        (anchorBlock.body.signedExecutionPayloadBid gloas).message.parentBlockHash) :
    -- Each payload of the store passes the check against its block and the bid of its block.
    store.PayloadsMatchBids := by
  induction reachable with
  | anchor made =>
    intro gloas root envelope kept
    -- A new store keeps no payload.
    obtain ⟨anchorRoot, timeMs, stateRoot, blockRoot, time⟩ := reads_of_getForkchoiceStore made
    simp only [getForkchoiceStore, stateRoot, blockRoot, time, Except.mapError, bind, Except.bind,
      pure, Except.pure, ne_eq, not_true_eq_false, ↓reduceIte, Except.ok.injEq] at made
    subst made
    simp at kept
  | tick _ ticked ih =>
    intro gloas root envelope kept
    rw [Store.onTick_payloads ticked gloas] at kept
    rw [(Store.QuietStep.of_onTick ticked).blocks]
    exact ih gloas root envelope kept
  | block _ added ih =>
    intro gloas root envelope kept
    rw [Store.onBlock_payloads added gloas] at kept
    obtain ⟨block, found, rest⟩ := ih gloas root envelope kept
    rcases Store.onBlock_same_or_insert added with rfl | ⟨blockRoot, -, new, blocks, -⟩
    · exact ⟨block, found, rest⟩
    · refine ⟨block, ?_, rest⟩
      rw [blocks, Std.TreeMap.getElem?_insert]
      have other : blockRoot ≠ root := fun eq => by rw [eq, found] at new; cases new
      simp [other, found]
  | attestation _ attested ih =>
    intro gloas root envelope kept
    rw [Store.onAttestation_payloads attested gloas] at kept
    rw [(Store.QuietStep.of_onAttestation attested).blocks]
    exact ih gloas root envelope kept
  | attesterSlashing _ slashed ih =>
    intro gloas root envelope kept
    rw [Store.onAttesterSlashing_payloads slashed gloas] at kept
    rw [(Store.QuietStep.of_onAttesterSlashing slashed).blocks]
    exact ih gloas root envelope kept
  | payloadAttestation _ voted ih =>
    intro gloas root envelope kept
    -- A vote of the payload committee changes neither the blocks nor the payloads.
    obtain ⟨_, _, rfl⟩ := Store.onPayloadAttestationMessage_onlyPtcVotes voted
    exact ih gloas root envelope kept
  | envelope earlier accepted ih =>
    rename_i before after checks sources gloas' signed
    intro gloas root envelope kept
    obtain ⟨state, stored, -, verified, rfl⟩ := Store.onExecutionPayloadEnvelope_ok accepted
    by_cases same : signed.message.beaconBlockRoot = root
    · subst same
      simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq] at kept
      subst kept
      obtain ⟨block, found⟩ := earlier.known_of_blockState stored
      refine ⟨block, found, ?_⟩
      obtain ⟨bid, hash⟩ := earlier.blockState_bid gloas (anchorBid gloas) found stored
      have slot := earlier.blockState_slot_eq anchorSlot found stored
      have parent : state.latestBlockHeader.parentRoot = block.parentRoot := by
        by_cases isAnchor : block = anchorBlock
        · obtain ⟨post, postOk, anchored, -⟩ := earlier.blockStatesFromParents found
          rw [stored, Option.some.injEq] at postOk
          subst post
          rw [anchored isAnchor, isAnchor, anchorParent]
        · obtain ⟨-, -, _, -, header⟩ := earlier.blockState_header found stored isAnchor
          rw [header]
      have checked := verifyExecutionPayloadEnvelope_ok_iff.mp verified
      dsimp only at checked
      obtain ⟨-, -, parentRoot, builder, randao, gas, blockHash, requests, atSlot, parentHash, -⟩ :=
        checked
      refine executionPayloadEnvelopeMatchesBlock_ok_iff.mpr ?_
      exact ⟨bid ▸ builder, bid ▸ gas, slot ▸ atSlot, rfl, parent ▸ parentRoot, bid ▸ randao,
        bid ▸ blockHash, hash ▸ parentHash, bid ▸ requests⟩
    · obtain ⟨block, found, rest⟩ := ih gloas root envelope (by
        simpa [Std.TreeMap.getElem?_insert, same] using kept)
      exact ⟨block, found, rest⟩

end EthLib.Consensus
