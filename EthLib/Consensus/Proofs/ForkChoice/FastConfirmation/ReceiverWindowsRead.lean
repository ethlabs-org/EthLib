module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HeldHeadAdvance
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalCoverage

/-!
# Proofs: from PQ each near honest receiver reads its committee window

From PQ the committees of a slot come from a shuffling source (`Store.getSlotCommittee`).

That source is the head's ancestor at the slot, processed to the start of the slot's epoch.

A receiver's window ends before its current slot, so in an epoch up to the horizon.

Each source of the window then advances (`HeldHeadAdvanceInputs.shufflingSourcesAdvance`).

So the window reads (`Store.Reachable.getCommitteesBetweenSlots_exists_of_pq`).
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

/-- **From PQ each near honest receiver reads its committee window after a parent.**

The parent is at or after the slot of the anchor block.

The run to the anchor starts at genesis, before PQ, so the anchor holds its ring and sets.

The anchor's registry room and the bounded epochs keep each held registry within the limit. -/
theorem HeldHeadAdvanceInputs.receiverCommitteeWindowsRead {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs lastEpoch : Nat} {horizon : Epoch} {limit : Nat}
    -- The inputs for advancing a held honest state through the horizon hold up to `limit`.
    (inputs : HeldHeadAdvanceInputs (e := e) start step limits budget epochs lastEpoch horizon
      limit)
    -- The preset, the configuration and the anchor meet what the advance reads of them.
    (setting : HeldHeadAdvanceSetting (e := e))
    -- The horizon is before the epoch of the next fork, if there is one.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- The fork is PQ or later, with the ring window and the bounds that let committee windows read.
    (pq : .pq ≤ fork) (ringWindow : RingWindow preset) (fit : config.CommitteeWindowsFit preset)
    -- A slot has a positive duration.
    (slots : 0 < config.SLOT_DURATION_MS) {g : ForkedBeaconState preset}
    -- A run leads from the genesis state `g` to the anchor state.
    (pre : Run config checks g ⟨fork, anchorState⟩) (genesis : Genesis config checks g)
    {anchor : Store preset fork}
    -- The fork-choice store built from the anchor state and block is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts as `anchor`, and the anchor block is at the anchor state's slot.
    (initial : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Through `limit`, the current epoch of each honest store is at most the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- The registry of the anchor state leaves room in the registry limit up to the horizon.
    (room : AnchorRegistryRoom preset anchorState horizon)
    -- Through `limit`, honest stores do not hold the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) limit) :
    -- Take a parent block whose slot is at or after that of the anchor block.
    ∀ parentRoot parent call, anchorBlock.slot ≤ parent.slot →
      -- The committee windows of honest receivers near that parent read, from the call to `limit`.
      ReceiverCommitteeWindowsRead (e := e) parentRoot parent call limit := by
  intro parentRoot parent call anchorLe w receiver k head current first last epoch _ high _ headOk
    _ currentOk epochOk _ firstOk lastOk _
  have reachable := e.reachable (fun a ha => (initial a ha) ▸ Store.Reachable.anchor anchored) k w
    receiver
  have sound := (DirectSafety.run_justified_separated pre genesis).1
  have registries := honestRegistries_of_gated fun gloas => e.honestRegistries_of_room slots gloas
    anchored initial (UInt64.le_of_eq anchorSlot) sound bounded room
  -- The run to the anchor starts before PQ, so the anchor holds its ring and well-formed sets.
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  -- The head is a known block, at or above the justified block.
  obtain ⟨nodes, _, tree, _⟩ := Store.getHead_leaf headOk
  obtain ⟨justifiedBlock, justifiedFound⟩ := Store.filterNodeTree_known tree
  obtain ⟨headBlock, headKnown, -⟩ := Store.slot_le_of_isAncestor justifiedFound
    (Store.isAncestor_getHead headOk)
  -- The window starts after the parent and ends before the receiver's current slot.
  have anchorFirst : anchorBlock.slot ≤ first := by
    have value := (addChecked_ok_iff.mp firstOk).2
    have := UInt64.le_iff_toNat_le.mp anchorLe
    simp only [UInt64.toNat_one] at value
    exact UInt64.le_iff_toNat_le.mpr (by omega)
  obtain ⟨one, lastValue⟩ := subChecked_ok_iff.mp lastOk
  simp only [UInt64.toNat_one] at one lastValue
  have ended : last < current := UInt64.lt_iff_toNat_lt.mpr (by omega)
  -- The window's last epoch is at most the receiver's, which is within the horizon.
  have inHorizon : computeEpochAtSlot preset last ≤ horizon := by
    refine UInt64.le_trans ?_ (bounded w receiver k epoch high epochOk)
    rw [Store.getCurrentStoreEpoch_eq currentOk epochOk, UInt64.le_iff_toNat_le]
    simp only [computeEpochAtSlot, UInt64.toNat_div]
    exact Nat.div_le_div_right (by omega)
  exact reachable.getCommitteesBetweenSlots_exists_of_pq pq ringWindow fit anchorSlot
    (pre.ringHolds ringWindow.lookahead ringWindow.three (.of_lt early _ _))
    (pre.attestingSetsWellFormed ringWindow.seedRoom (.of_lt early _))
    (reachable.parentsBelow (UInt64.le_of_eq anchorSlot) (absent w receiver k high))
    (registries w receiver k high).1 headKnown anchorFirst currentOk ended
    (inputs.shufflingSourcesAdvance setting forkWindow pq receiver high inHorizon)

end EthLib.Consensus.Models.Network
