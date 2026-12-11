module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalTransport

/-!
# Proofs: from PQ the caller's window of an epoch holds the epoch's active validators

From PQ the fast confirmation rule reads the committees of each slot in its shuffling source.

A head state that lists the epoch's set is at most one epoch from the epoch.

Each slot's source then keeps the head state's committees of the epoch.

That is `headCommittees_of_shufflingSource`.

So the window holds every validator that the head state lists as active in the epoch.

That is `mem_getCommitteesBetweenSlots_of_active_of_sources`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config}

namespace Store

variable {anchorState : BeaconState preset fork} {anchorBlock : BeaconBlock preset fork}
  {store : Store preset fork}

/-- **From PQ a read of an epoch's whole window holds the head state's active validators.**

A head state that lists the epoch's set holds it in its ring, so it is at most one epoch after it.

Each slot's shuffling source then keeps the head state's committees of the epoch. -/
theorem ForwardReachableWith.mem_getCommitteesBetweenSlots_of_active_of_pq (pq : .pq ≤ fork)
    -- The anchor block is not after its state, and the anchor state holds its ring window.
    (anchorSlot : anchorBlock.slot ≤ anchorState.slot)
    (anchorRing : RingHolds anchorState (getCurrentEpoch anchorState).toNat)
    -- The store runs every handler with the real signature checks, which the rule runs.
    (reached : Store.ForwardReachableWith config .bls anchorState anchorBlock store)
    (window : RingWindow preset)
    -- The ring of mixes is longer than the minimum lookahead plus two epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {head : Root} {headState : BeaconState preset fork}
    (headOk : store.blockState head = .ok headState)
    -- The window is every slot of the epoch.
    {epoch : Epoch} {first last : Slot}
    (firstOk : computeStartSlotAtEpoch preset epoch = .ok first)
    (whole : last.toNat + 1 = first.toNat + preset.SLOTS_PER_EPOCH.toNat)
    {participants : Std.TreeSet ValidatorIndex}
    (read : store.getCommitteesBetweenSlots config head first last = .ok participants)
    {validator : ValidatorIndex} (active : validator ∈ getActiveValidatorIndices headState epoch) :
    validator ∈ participants := by
  have reachable := reached.reachable
  obtain ⟨-, firstValue⟩ := computeStartSlotAtEpoch_ok_iff.mp firstOk
  -- A whole window has a slot, so an epoch has one.
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
    · rw [zero, Nat.mul_zero] at firstValue
      omega
    · exact positive
  -- The longest lookahead exceeds the least one, so it is at least one epoch.
  have maxLookahead : 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := by
    have := window.seedRoom
    omega
  -- The head state lists the epoch's set, so the epoch is in its ring window.
  have held : ∃ attestingSet, getAttestingSet headState pq epoch = .ok attestingSet := by
    unfold getActiveValidatorIndices at active
    simp only [pq, ↓reduceDIte] at active
    split at active
    · exact ⟨_, ‹_›⟩
    · simp at active
  -- So the head state is at most one epoch from the window's epoch.
  obtain ⟨near, headHigh⟩ := ((reachable.ringHolds_of_blockState window anchorRing
    (blockState_ok_iff.mp headOk)) pq epoch).mp held
  -- Each slot's shuffling source keeps the head state's committees of the epoch.
  refine mem_getCommitteesBetweenSlots_of_active_of_sources pq positive read (by omega)
    (by rw [Nat.succ_mul]; omega) (fun slot shuffled inEpoch source => ?_) active
  subst inEpoch
  exact reached.headCommittees_of_shufflingSource anchorSlot window maxLookahead ring headOk
    (by omega) (by omega) source

end Store

end EthLib.Consensus
