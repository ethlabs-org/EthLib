module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HeldHeadAdvance
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalCoverage
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CallerWindows

/-!
# Proofs: from PQ the committee windows of fast confirmation read when honest heads advance

From PQ the committees of a slot come from a shuffling source (`Store.getSlotCommittee`).

That source is the state of the head's ancestor at the slot, processed to the epoch's start.

Below the head a held block already ran those slots (`source_advances_of_child`).

So only the state of the head itself needs an assumption, `HonestHeadsAdvance`.

Two epochs are enough: each window ends at most two epochs after a parent at or below the head.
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

/-- An up-to-date honest node can take its head's state through the next two epochs without blocks.

An assumption on the run up to the time `limit`, for epochs up to the horizon.

It assumes the outcome: no epoch transition on the way fails.

One can fail with too few candidates, on a draw that does not end, or on an overflow.

`HeldHeadAdvanceInputs` names conditions that exclude those, and it implies this assumption. -/
def HonestHeadsAdvance (horizon : Epoch) (limit : ℕ) : Prop :=
  ∀ w ∈ J, ∀ k, (e.world k).time ≤ limit →
    UpToDate config checks sources (e.world k).time ((e.world k).view w) ((e.world k).state w) →
    ∀ (head : ForkChoiceNode) (state : BeaconState preset fork),
      ((e.world k).state w).getHead config = .ok head →
      ((e.world k).state w).blockStates[head.root]? = some state →
      ∀ (epoch : Epoch) (start : Slot), getCurrentEpoch state < epoch →
        epoch.toNat ≤ (getCurrentEpoch state).toNat + 2 → epoch ≤ horizon →
        computeStartSlotAtEpoch preset epoch = .ok start →
        ∃ advanced, processSlots config .bls state start = .ok advanced

/-- The held-head advance gives that honest heads advance, so the second asks no more. -/
theorem HeldHeadAdvanceInputs.honestHeadsAdvance {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs lastEpoch : ℕ} {horizon : Epoch} {limit : ℕ}
    -- The inputs of an advance through the epochs up to the horizon hold.
    (inputs : HeldHeadAdvanceInputs (e := e) start step limits budget epochs lastEpoch horizon
      limit)
    -- The preset, the configuration and the anchor meet what the advance reads of them.
    (setting : HeldHeadAdvanceSetting (e := e))
    -- The horizon is before the first epoch of the next consensus fork, if there is one.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- The fork is PQ or later.
    (pq : .pq ≤ fork) :
    -- Then honest heads advance through two epochs.
    HonestHeadsAdvance (e := e) horizon limit := by
  intro w member k time _ head state _ found epoch _ behind _ within startOk
  obtain ⟨advanced, ok, -⟩ := inputs.advance setting forkWindow pq
    ⟨w, member, k, time, head.root, found⟩ behind within startOk
  exact ⟨advanced, ok⟩

section Windows

variable {e : Execution (honestForkChoice config .bls sources anchorState anchorBlock assignment
    genesisTimeMs) J}
  {horizon : Epoch} {limit : ℕ} {anchor : Store preset fork}

/-- **From PQ, each shuffling source of an honest head's window advances to its epoch.**

The window ends at most two epochs after a held parent below the head, within the horizon. -/
theorem HonestHeadsAdvance.shufflingSourcesAdvance
    -- Honest heads advance through two epochs up to the horizon.
    (advance : HonestHeadsAdvance (e := e) horizon limit)
    -- The fork is PQ or later, and an epoch has a slot.
    (pq : .pq ≤ fork) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The fork-choice store built from the anchor is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Honest stores start there, and the anchor block is at the anchor state's slot.
    (initial : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor's registry has room up to the horizon.
    (room : AnchorRegistryRoom preset anchorState horizon)
    -- Honest stores do not hold the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) limit)
    -- The validator `w` is honest, and event `k` is by the limit.
    {w : ValidatorIndex} (member : w ∈ J) {k : ℕ} (time : (e.world k).time ≤ limit)
    -- Its store is up to date there.
    (upToDate : UpToDate config .bls sources (e.world k).time ((e.world k).view w)
      ((e.world k).state w))
    -- The head of that store is `head`.
    {head : ForkChoiceNode} (headOk : ((e.world k).state w).getHead config = .ok head)
    {parentRoot : Root} {parent : BeaconBlock preset fork}
    -- The store holds the block `parent`.
    (parentHeld : ((e.world k).state w).blocks[parentRoot]? = some parent)
    -- The head descends from it.
    (descends : ((e.world k).state w).isAncestor head ⟨parentRoot, .pending⟩ = .ok true)
    {first last : Slot}
    -- The last slot of the window is at most two epochs after that block.
    (near : (computeEpochAtSlot preset last).toNat ≤
      (computeEpochAtSlot preset parent.slot).toNat + 2)
    -- It is within the horizon.
    (within : computeEpochAtSlot preset last ≤ horizon) :
    -- Then each source of the window advances.
    ((e.world k).state w).ShufflingSourcesAdvance config head.root first last := by
  intro slot _ high ancestor source start walk sourceOk behind startOk
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have forward := e.forwardReachableWith
    (fun a ha => (initial a ha) ▸ Store.ForwardReachableWith.anchor anchored) k w member
  have epochLe := epoch_le_of_slot_le (preset := preset) _ _ (UInt64.le_iff_toNat_le.mp high)
  have slotWithin : computeEpochAtSlot preset slot ≤ horizon :=
    UInt64.le_trans (UInt64.le_iff_toNat_le.mpr epochLe) within
  by_cases same : ancestor = ⟨head.root, .pending⟩
  swap
  · -- Below the head, a held block already ran those slots.
    exact forward.source_advances_of_child gloas anchorSlot (absent w member k time) room positive
      walk same sourceOk behind startOk slotWithin
  -- The source is the head's state, which is at the head's slot, at or after the parent's.
  subst same
  have found := Store.blockState_ok_iff.mp sourceOk
  obtain ⟨headBlock, headKnown, parentLe⟩ := Store.slot_le_of_isAncestor parentHeld descends
  have headSlot := forward.reachable.blockState_slot_eq anchorSlot headKnown found
  have parentEpoch := epoch_le_of_slot_le (preset := preset) _ _
    (UInt64.le_iff_toNat_le.mp parentLe)
  have headEpoch : getCurrentEpoch source = computeEpochAtSlot preset headBlock.slot := by
    rw [getCurrentEpoch, headSlot]
  obtain ⟨advanced, ok⟩ := advance w member k time upToDate head source headOk found _ start behind
    (by rw [headEpoch]; omega) slotWithin startOk
  refine ⟨advanced, ok, forward.reachable.registryWithinLimit_of_processSlots gloas room found ok
    (UInt64.le_trans (UInt64.le_iff_toNat_le.mpr ?_) slotWithin)⟩
  rw [getCurrentEpoch_toNat, (processSlots_slot ok).2,
    (computeStartSlotAtEpoch_ok_iff.mp startOk).2, Nat.mul_div_cancel _ positive]

/-- **From PQ each near honest receiver reads its committee window after a parent below its head.**

The run to the anchor starts at genesis, before PQ, so the anchor holds its ring and sets.

The anchor's registry room and the bounded epochs keep each held registry within the limit. -/
theorem HonestHeadsAdvance.receiverCommitteeWindowsRead
    -- Honest heads advance through two epochs up to the horizon.
    (advance : HonestHeadsAdvance (e := e) horizon limit)
    -- The fork is PQ or later, with the ring window and the bounds that let committee windows read.
    (pq : .pq ≤ fork) (ringWindow : RingWindow preset) (fit : config.CommitteeWindowsFit preset)
    -- A slot has a positive duration.
    (slots : 0 < config.SLOT_DURATION_MS) {g : ForkedBeaconState preset}
    -- A run leads from the genesis state `g` to the anchor state.
    (pre : Run config .bls g ⟨fork, anchorState⟩) (genesis : Genesis config .bls g)
    -- The fork-choice store built from the anchor is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Honest stores start there, and the anchor block is at the anchor state's slot.
    (initial : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Through `limit`, the current epoch of each honest store is at most the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- The anchor's registry has room up to the horizon.
    (room : AnchorRegistryRoom preset anchorState horizon)
    -- Honest stores do not hold the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) limit) :
    -- Take a parent block whose slot is at or after that of the anchor block.
    ∀ parentRoot parent call, anchorBlock.slot ≤ parent.slot →
      -- The committee windows of honest receivers near that parent read, from the call to `limit`.
      ReceiverCommitteeWindowsRead (e := e) parentRoot parent call limit := by
  intro parentRoot parent call anchorLe w receiver k head current first last epoch _ high upToDate
    headOk held descends currentOk epochOk near firstOk lastOk _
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
  have epochEq := Store.getCurrentStoreEpoch_eq currentOk epochOk
  have lastLe : (computeEpochAtSlot preset last).toNat ≤ epoch.toNat := by
    rw [epochEq]
    exact epoch_le_of_slot_le _ _ (by omega)
  -- The window's last epoch is at most the receiver's, which is within the horizon.
  have inHorizon : computeEpochAtSlot preset last ≤ horizon :=
    UInt64.le_trans (UInt64.le_iff_toNat_le.mpr lastLe) (bounded w receiver k epoch high epochOk)
  exact reachable.getCommitteesBetweenSlots_exists_of_pq pq ringWindow fit anchorSlot
    (pre.ringHolds ringWindow.lookahead ringWindow.three (.of_lt early _ _))
    (pre.attestingSetsWellFormed ringWindow.seedRoom (.of_lt early _))
    (reachable.parentsBelow (UInt64.le_of_eq anchorSlot) (absent w receiver k high))
    (registries w receiver k high).1 headKnown anchorFirst currentOk ended
    (advance.shufflingSourcesAdvance pq fit.positive anchored initial anchorSlot room absent
      receiver high upToDate headOk held descends (by omega) inHorizon)

/-- **From PQ the caller's head advances through each near receiver's window.** -/
theorem HonestHeadsAdvance.callerWindowCounts
    -- Honest heads advance through two epochs up to the horizon.
    (advance : HonestHeadsAdvance (e := e) horizon limit)
    -- The fork is PQ or later, and an epoch has a slot.
    (pq : .pq ≤ fork) (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The fork-choice store built from the anchor is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Honest stores start there, and the anchor block is at the anchor state's slot.
    (initial : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Through `limit`, the current epoch of each honest store is at most the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- The anchor's registry has room up to the horizon.
    (room : AnchorRegistryRoom preset anchorState horizon)
    -- Honest stores do not hold the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) limit)
    -- The caller is honest.
    {u : ValidatorIndex} (caller : u ∈ J) :
    -- Then the caller's head advances through each near window.
    CallerWindowCounts (e := e) u limit := by
  intro parentRoot parent n callerHead time upToDate callerHeadOk held descends w receiver k _
    current first last epoch _ high _ _ _ currentOk epochOk near _ lastOk _
  -- The window ends before the receiver's current slot, whose epoch is near the parent's.
  have lastValue := (subChecked_ok_iff.mp lastOk).2
  have lastLe : (computeEpochAtSlot preset last).toNat ≤ epoch.toNat := by
    rw [Store.getCurrentStoreEpoch_eq currentOk epochOk]
    exact epoch_le_of_slot_le _ _ (by omega)
  exact advance.shufflingSourcesAdvance pq positive anchored initial anchorSlot room absent caller
    time upToDate callerHeadOk held descends (by omega)
    (UInt64.le_trans (UInt64.le_iff_toNat_le.mpr lastLe) (bounded w receiver k epoch high epochOk))

end Windows

end EthLib.Consensus.Models.Network
