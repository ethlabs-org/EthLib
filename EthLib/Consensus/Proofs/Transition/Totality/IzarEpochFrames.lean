module

public import EthLib.Consensus.Proofs.Transition.AttestingKept
public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
public import EthLib.Consensus.Proofs.Transition.EpochJustification
public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Proofs.Transition.SetsKeptEpoch

/-!
# Proofs: what the stages of an epoch leave alone

Each of the 18 stages of an epoch keeps the slot.

Justification is the only stage that writes the finality data: the checkpoints and the bits.

The attesting set update is the only stage that writes the attesting sets.

Each fact holds for one stage and along a trace of stages.
-/

@[expose] public section

namespace EthLib.Consensus

open Base EpochStage EpochTrace

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {stage : EpochStage} {stages : List EpochStage} {state after : BeaconState preset fork}

/-- Every stage after justification keeps the slot, the checkpoints and the bits. -/
theorem epochStage_frame (other : stage ≠ .justification)
    (computed : action config checks stage state = .ok after) : Frame state after := by
  have edge := action_cases.mp computed
  by_cases deposits : stage = .pendingDeposits
  · subst stage
    simp only [Edge] at edge
    split at edge
    · exact (mutatorEpochFrameLaws.processPendingDepositsAtFork edge).toFrame
    · subst edge
      exact Frame.refl _
  by_cases payments : stage = .payments
  · subst stage
    simp only [Edge] at edge
    split at edge
    · exact (frame_processBuilderPendingPayments edge).toFrame
    · subst edge
      exact Frame.refl _
  by_cases participation : stage = .participation
  · subst stage
    simp only [Edge] at edge
    split at edge
    · subst edge
      exact (frame_processParticipationFlagUpdates _ _).toFrame
    · exact (frame_processParticipationRecordUpdates edge).toFrame
  exact (mutatorEpochFrameLaws.toEpochStepLaws.epochEdge
    ⟨other, payments, participation, deposits⟩ computed).toFrame

/-! ## The slot -/

/-- Each of the 18 stages keeps the slot. -/
theorem slot_epochStage (computed : action config checks stage state = .ok after) :
    after.slot = state.slot := by
  by_cases justification : stage = .justification
  · subst stage
    exact processJustificationAndFinalization_slot (action_cases.mp computed)
  exact (epochStage_frame justification computed).slot

/-- A trace of stages keeps the slot. -/
theorem slot_epochTrace (trace : EpochTrace (action config checks) stages state after) :
    after.slot = state.slot :=
  trace.transport (fun (s t : BeaconState preset fork) => t.slot = s.slot) (fun _ => rfl)
    (fun one two => two.trans one) fun _ _ _ _ computed => slot_epochStage computed

/-! ## The finality data -/

/-- The finality data of a state: the three checkpoints and the justification bits. -/
def FinalityKept (state after : BeaconState preset fork) : Prop :=
  after.previousJustifiedCheckpoint = state.previousJustifiedCheckpoint ∧
    after.currentJustifiedCheckpoint = state.currentJustifiedCheckpoint ∧
    after.finalizedCheckpoint = state.finalizedCheckpoint ∧
    after.justificationBits = state.justificationBits

theorem FinalityKept.refl (state : BeaconState preset fork) : FinalityKept state state :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem FinalityKept.trans {first second third : BeaconState preset fork}
    (one : FinalityKept first second) (two : FinalityKept second third) :
    FinalityKept first third :=
  ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1, two.2.2.2.trans one.2.2.2⟩

/-- Every stage after justification keeps the finality data. -/
theorem finalityKept_epochStage (other : stage ≠ .justification)
    (computed : action config checks stage state = .ok after) : FinalityKept state after :=
  let frame := epochStage_frame other computed
  ⟨frame.previousJustified, frame.currentJustified, frame.finalized, frame.justificationBits⟩

/-- A trace without justification keeps the finality data. -/
theorem finalityKept_epochTrace (absent : ∀ k ∈ stages, k ≠ .justification)
    (trace : EpochTrace (action config checks) stages state after) :
    FinalityKept state after :=
  trace.transport FinalityKept FinalityKept.refl FinalityKept.trans fun k member _ _ computed =>
    finalityKept_epochStage (absent k member) computed

/-! ## The attesting sets -/

/-- A trace without the attesting set update keeps every read of an attesting set. -/
theorem setsKept_epochTrace (absent : ∀ k ∈ stages, k ≠ .attestingSetUpdate)
    (trace : EpochTrace (action config checks) stages state after) : SetsKept state after :=
  trace.transport SetsKept SetsKept.refl SetsKept.trans fun k member _ _ computed =>
    setsKept_epochStage (absent k member) computed

/-- The attesting set update keeps the state before PQ, and from PQ writes one set of the ring.

The set is of epoch `w = current + MIN_SEED_LOOKAHEAD + 1`.

A read of another slot of the ring is unchanged, and `w` reads the written set.

Any other epoch in the slot of `w` fails the tag check. -/
theorem attestingSetUpdate_reads
    (computed : action config checks .attestingSetUpdate state = .ok after) :
    (fork < .pq ∧ after = state) ∨ ∃ pq : .pq ≤ fork,
      after.forkVersions = state.forkVersions ∧ ∃ (w : Epoch) (written : AttestingSet preset),
        w.toNat = (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 ∧
        written.epoch = w ∧ ∀ e : Epoch,
          (e % preset.ATTESTING_SET_EPOCHS ≠ w % preset.ATTESTING_SET_EPOCHS →
            getAttestingSet after pq e = getAttestingSet state pq e) ∧
          (e % preset.ATTESTING_SET_EPOCHS = w % preset.ATTESTING_SET_EPOCHS →
            getAttestingSet after pq e =
              if e = w then .ok written else .error (.attestingSetNotHeld e w)) := by
  have edge := action_cases.mp computed
  simp only [Edge] at edge
  split at edge
  · rename_i pq
    refine .inr ⟨pq, (processAttestingSetUpdate_spec edge).2.1, ?_⟩
    exact processAttestingSetUpdate_getAttestingSet_exact edge
  · rename_i early
    exact .inl ⟨Nat.lt_of_not_le early, edge.symm⟩

end EthLib.Consensus
