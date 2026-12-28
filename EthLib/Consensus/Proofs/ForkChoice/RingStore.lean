module

public import EthLib.Consensus.Proofs.Transition.RingHolds
public import EthLib.Consensus.Proofs.ForkChoice.AttestingSetsHold
public import EthLib.Consensus.Proofs.ForkChoice.CommitteeAgreement
public import EthLib.Consensus.Proofs.ForkChoice.Checkpoints
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Consensus.Proofs.Transition.SetsKeptBlock

/-!
# Proofs: the attesting sets that a reachable store holds

Take a reachable store whose anchor state holds the window of attesting sets of its current epoch.

Then from PQ every block state and checkpoint state of the store holds its window (`RingHolds`).

So each block state holds the set of its block's epoch.

The justified state then holds the set of the next epoch, which the head reads need.

The anchor block's epoch is a premise, since that block may be at an earlier slot.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- Some count of slots keeps the window of the current epoch. -/
private theorem RingHolds.of_advanceSlots (window : RingWindow preset) :
    ∀ {count : Nat} {state after : BeaconState preset fork},
      advanceSlots config checks count state = .ok after →
        RingHolds state (getCurrentEpoch state).toNat →
          RingHolds after (getCurrentEpoch after).toNat
  | 0, state, after, computed, hold => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ hold
  | count + 1, state, after, computed, hold => by
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    by_cases pq : .pq ≤ fork
    · exact RingHolds.of_advanceSlots window rest
        (RingHolds.of_advanceSlot window.1 window.2 pq nextOk hold)
    · exact .of_lt (Nat.lt_of_not_le pq) _ _

/-- Advancing to a later slot keeps the window of the current epoch. -/
theorem RingHolds.of_processSlots (window : RingWindow preset) {slot : Slot}
    (computed : processSlots config checks state slot = .ok after)
    (hold : RingHolds state (getCurrentEpoch state).toNat) :
    RingHolds after (getCurrentEpoch after).toNat := by
  simp only [processSlots, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨-, -, advanced⟩ := computed
  exact RingHolds.of_advanceSlots window advanced hold

/-- A block keeps the window: it keeps the slot and every set read. -/
theorem RingHolds.of_processBlock {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after)
    (hold : RingHolds state (getCurrentEpoch state).toNat) :
    RingHolds after (getCurrentEpoch after).toNat := by
  refine RingHolds.window_eq ?_ (hold.of_setsKept (setsKept_processBlock computed))
  simp only [getCurrentEpoch, (frame_processBlock computed).slot]

/-- The state transition of a block keeps the window of the current epoch. -/
theorem RingHolds.of_stateTransition (window : RingWindow preset)
    {signed : SignedBeaconBlock preset fork} {validateResult : Bool}
    (computed : stateTransition config checks engine state signed validateResult = .ok after)
    (hold : RingHolds state (getCurrentEpoch state).toNat) :
    RingHolds after (getCurrentEpoch after).toNat := by
  obtain ⟨run, rfl⟩ := stateTransition_steps computed
  exact (hold.of_processSlots window run.advancedOk).of_processBlock run.block.processedOk

/-- Each block state of a store holds the window of its current epoch.

Under the block of its root it meets one of two conditions.

It holds the attesting set of that block's epoch, or is the anchor's state under the anchor block.
-/
private def Store.RingsHold (anchorState : BeaconState preset fork)
    (anchorBlock : BeaconBlock preset fork) (store : Store preset fork) : Prop :=
  ∀ ⦃root : Root⦄ ⦃state : BeaconState preset fork⦄,
    store.blockStates[root]? = some state →
      RingHolds state (getCurrentEpoch state).toNat ∧
      ∀ ⦃block : BeaconBlock preset fork⦄, store.blocks[root]? = some block →
        AttestingSetHeld state (computeEpochAtSlot preset block.slot) ∨
          (block = anchorBlock ∧ state = anchorState)

/-- A block keeps both facts: its new state is at the slot of its block. -/
private theorem Store.onBlock_ringsHold (window : RingWindow preset)
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store after : Store preset fork} {sources : BlockSources preset fork}
    {signed : SignedBeaconBlock preset fork} (holds : store.RingsHold anchorState anchorBlock)
    (added : store.onBlock config checks sources signed = .ok after) :
    after.RingsHold anchorState anchorBlock := by
  obtain same | ⟨blockRoot, -, -, blocks, pre, state, found, transition, states⟩ :=
    Store.onBlock_same_or_insert added
  · subst same
    exact holds
  intro root kept keptFound
  rw [states, Std.TreeMap.getElem?_insert] at keptFound
  split at keptFound
  · rename_i same
    cases keptFound
    have hold := (holds found).1.of_stateTransition window transition
    refine ⟨hold, fun block blockFound => .inl ?_⟩
    rw [blocks, Std.TreeMap.getElem?_insert] at blockFound
    simp only [same, ↓reduceIte] at blockFound
    cases blockFound
    have slot := (stateTransition_slot transition).2
    have current := hold.held_current
    simp only [getCurrentEpoch, slot] at current
    exact current
  · rename_i other
    refine ⟨(holds keptFound).1, fun block blockFound => ?_⟩
    rw [blocks, Std.TreeMap.getElem?_insert] at blockFound
    simp only [other, ↓reduceIte] at blockFound
    exact (holds keptFound).2 blockFound

/-- Both facts hold at every block state of a reachable store, given the window at the anchor. -/
private theorem Store.Reachable.ringsHold (window : RingWindow preset)
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    (reachable : Store.Reachable config anchorState anchorBlock store)
    (anchor : RingHolds anchorState (getCurrentEpoch anchorState).toNat) :
    store.RingsHold anchorState anchorBlock := by
  induction reachable with
  | anchor made =>
    obtain ⟨root, -, blocks, states⟩ := getForkchoiceStore_maps made
    intro blockRoot state found
    rw [states, Std.TreeMap.getElem?_insert] at found
    split at found
    · rename_i same
      cases found
      refine ⟨anchor, fun block blockFound => .inr ⟨?_, rfl⟩⟩
      rw [blocks, Std.TreeMap.getElem?_insert] at blockFound
      simp only [same, ↓reduceIte] at blockFound
      exact (Option.some.inj blockFound).symm
    · simp at found
  | tick _ ticked ih =>
    intro root state found
    rw [(Store.onTick_frame ticked).2.2.2] at found
    refine ⟨(ih found).1, fun block blockFound => (ih found).2 ?_⟩
    rwa [(Store.onTick_frame ticked).2.2.1] at blockFound
  | block _ added ih => exact Store.onBlock_ringsHold window ih added
  | attestation _ attested ih =>
    intro root state found
    rw [(Store.onAttestation_frame attested).2.2.1] at found
    refine ⟨(ih found).1, fun block blockFound => (ih found).2 ?_⟩
    rwa [(Store.onAttestation_frame attested).2.1] at blockFound
  | attesterSlashing _ slashed ih =>
    intro root state found
    rw [(Store.onAttesterSlashing_frame slashed).2.2.1] at found
    refine ⟨(ih found).1, fun block blockFound => (ih found).2 ?_⟩
    rwa [(Store.onAttesterSlashing_frame slashed).2.1] at blockFound
  | payloadAttestation _ voted ih =>
    intro root state found
    rw [(onPayloadAttestationMessage_onlyPtcVotes voted).frame.2.2] at found
    refine ⟨(ih found).1, fun block blockFound => (ih found).2 ?_⟩
    rwa [(onPayloadAttestationMessage_onlyPtcVotes voted).frame.2.1] at blockFound
  | envelope _ accepted ih =>
    intro root state found
    rw [(Store.onExecutionPayloadEnvelope_frame accepted).2.2] at found
    refine ⟨(ih found).1, fun block blockFound => (ih found).2 ?_⟩
    rwa [(Store.onExecutionPayloadEnvelope_frame accepted).2.1] at blockFound

/-- The anchor block's epoch is held when it is at most one before the anchor state's.

It is never after it, since the anchor block is at or before the anchor state's slot. -/
theorem anchorHeld_of_window {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    (anchor : RingHolds anchorState (getCurrentEpoch anchorState).toNat)
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (recent : (getCurrentEpoch anchorState).toNat ≤
      (computeEpochAtSlot preset anchorBlock.slot).toNat + 1) :
    AttestingSetHeld anchorState (computeEpochAtSlot preset anchorBlock.slot) := by
  refine anchor.held ⟨recent, ?_⟩
  have block : (computeEpochAtSlot preset anchorBlock.slot).toNat =
      anchorBlock.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp [computeEpochAtSlot, UInt64.toNat_div]
  have below := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat)
    (UInt64.le_iff_toNat_le.mp anchorSlot)
  rw [getCurrentEpoch_toNat]
  omega

/-- An anchor block at the anchor state's slot has its epoch held. -/
theorem anchorHeld_of_slot_eq {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork}
    (anchor : RingHolds anchorState (getCurrentEpoch anchorState).toNat)
    (anchorSlot : anchorBlock.slot = anchorState.slot) :
    AttestingSetHeld anchorState (computeEpochAtSlot preset anchorBlock.slot) := by
  rw [anchorSlot]
  exact anchor.held_current

/-- Take a reachable store whose anchor state holds the window of its current epoch.

**Then each block state of the store holds the window of its current epoch.** -/
theorem Store.Reachable.ringHolds_of_blockState (window : RingWindow preset)
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    (reachable : Store.Reachable config anchorState anchorBlock store)
    (anchor : RingHolds anchorState (getCurrentEpoch anchorState).toNat)
    {root : Root} {state : BeaconState preset fork}
    (found : store.blockStates[root]? = some state) :
    RingHolds state (getCurrentEpoch state).toNat :=
  (reachable.ringsHold window anchor found).1

/-- **Each block state of a reachable store holds the attesting set of its block's epoch.**

The anchor state must hold the window of its epoch and the set of the anchor block's epoch.
`attestingSetHeld_anchor_of_blockStates` shows the second premise is necessary. -/
theorem Store.Reachable.attestingSetHeld_of_blockState (window : RingWindow preset)
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    (reachable : Store.Reachable config anchorState anchorBlock store)
    (anchor : RingHolds anchorState (getCurrentEpoch anchorState).toNat)
    (anchorHeld : AttestingSetHeld anchorState (computeEpochAtSlot preset anchorBlock.slot))
    {root : Root} {block : BeaconBlock preset fork} {state : BeaconState preset fork}
    (blockFound : store.blocks[root]? = some block)
    (stateFound : store.blockStates[root]? = some state) :
    AttestingSetHeld state (computeEpochAtSlot preset block.slot) := by
  rcases (reachable.ringsHold window anchor stateFound).2 blockFound with held | ⟨rfl, rfl⟩
  · exact held
  · exact anchorHeld

/-- The anchor premise is necessary.

Suppose every block state of the anchor store holds the set of its block's epoch.

Then the anchor state holds the set of the anchor block's epoch. -/
theorem attestingSetHeld_anchor_of_blockStates {anchorState : BeaconState preset fork}
    {anchorBlock : BeaconBlock preset fork} {store : Store preset fork}
    (made : getForkchoiceStore config anchorState anchorBlock = .ok store)
    (held : ∀ ⦃root : Root⦄ ⦃block : BeaconBlock preset fork⦄ ⦃state : BeaconState preset fork⦄,
      store.blocks[root]? = some block → store.blockStates[root]? = some state →
        AttestingSetHeld state (computeEpochAtSlot preset block.slot)) :
    AttestingSetHeld anchorState (computeEpochAtSlot preset anchorBlock.slot) := by
  obtain ⟨root, -, blocks, states⟩ := getForkchoiceStore_maps made
  exact held (root := root) (by rw [blocks]; simp) (by rw [states]; simp)

/-- Take a reachable store whose anchor state holds the window of its current epoch.

**Then each checkpoint state of the store holds the window of its current epoch.**

It is a block state, or one with its slots processed. -/
theorem Store.Reachable.ringHolds_of_checkpointState (window : RingWindow preset)
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    (reachable : Store.Reachable config anchorState anchorBlock store)
    (anchor : RingHolds anchorState (getCurrentEpoch anchorState).toNat)
    {checkpoint : Checkpoint} {state : BeaconState preset fork}
    (found : store.checkpointStates[checkpoint]? = some state) :
    RingHolds state (getCurrentEpoch state).toNat := by
  obtain ⟨base, start, baseFound, -, same | ⟨-, checks, -, processed⟩⟩ :=
    reachable.checkpointStatesFromBlocks found
  · rw [same.2]
    exact reachable.ringHolds_of_blockState window anchor baseFound
  · exact (reachable.ringHolds_of_blockState window anchor baseFound).of_processSlots window
      processed

/-- **The justified state holds the attesting set of the epoch after its own** when that epoch fits.

From PQ the proposer score reads that set (`computeProposerScore_exists_of_pq`). -/
theorem Store.Reachable.attestingSetHeld_next_of_checkpointState (window : RingWindow preset)
    {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
    {store : Store preset fork}
    (reachable : Store.Reachable config anchorState anchorBlock store)
    (anchor : RingHolds anchorState (getCurrentEpoch anchorState).toNat)
    {checkpoint : Checkpoint} {state : BeaconState preset fork}
    (stateOk : store.checkpointState checkpoint = .ok state) {next : Epoch}
    (nextOk : addChecked (getCurrentEpoch state) 1 = .ok next) :
    AttestingSetHeld state next := by
  have hold := reachable.ringHolds_of_checkpointState window anchor
    (Store.checkpointState_ok_iff.mp stateOk)
  have sum := (addChecked_ok_iff.mp nextOk)
  refine hold.held ⟨?_, ?_⟩ <;> simp only [UInt64.toNat_one] at sum <;> omega

/-- The stake of any set of validators is at most the sum of the registry's effective balances:
a position outside the registry weighs nothing. -/
theorem stake_le_effectiveBalanceSum (state : BeaconState preset fork)
    (T : Finset ValidatorIndex) :
    stake (fun v => balanceAt state v.toNat) T ≤ effectiveBalanceSum state := by
  have whole : stake (balanceAt state) (Finset.range state.validators.data.size) =
      effectiveBalanceSum state := by
    rw [effectiveBalanceSum_eq_sum_range, stake, ← List.sum_toFinset _ List.nodup_range]
    congr 1
    ext
    simp
  rw [← whole]
  unfold stake
  rw [← Finset.sum_image (f := balanceAt state) (g := UInt64.toNat)
    (fun a _ b _ same => UInt64.toNat_inj.mp same)]
  refine Finset.sum_le_sum_of_ne_zero fun n _ nonzero => Finset.mem_range.mpr ?_
  refine Nat.lt_of_not_le fun outside => nonzero ?_
  simp [balanceAt, Array.getElem?_eq_none outside]

/-- A cap on the sum of the effective balances caps the unslashed stake of a held set.

From PQ the proposer score reads that stake (`computeProposerScore_exists_of_pq`). -/
theorem unslashedStake_le_of_effectiveBalanceSum_le {state : BeaconState preset fork} {cap : ℕ}
    (supply : effectiveBalanceSum state ≤ cap) (members : List ValidatorIndex) :
    stake (fun v => balanceAt state v.toNat)
      ((unslashedBalancesOf state (some members)).map (·.1)).toFinset ≤ cap :=
  (stake_le_effectiveBalanceSum state _).trans supply

end EthLib.Consensus
