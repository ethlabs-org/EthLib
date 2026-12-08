module

public import EthLib.Consensus.Proofs.Transition.MixesKept
public import EthLib.Consensus.Proofs.Transition.Chain

/-!
# Proofs: a run in one PQ fork keeps the epoch before its last state

A run of slots and blocks inside one fork from PQ starts in an epoch.

It ends in a state whose previous epoch is that epoch.

It keeps the active indices of that epoch, their checked read, its committees and their count.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A run inside one fork keeps the committees of an epoch, from the first state on.

The epoch is at least the previous epoch of the last state. -/
private theorem committeesKept_of_chainSteps {fork : Fork}
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {t : BeaconState preset fork} {last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, t⟩ last) :
    ∀ w : BeaconState preset fork, last = ⟨fork, w⟩ →
      getPreviousEpoch w ≤ getCurrentEpoch t →
      CommitteesKept config (getCurrentEpoch t) t w := by
  induction steps with
  | refl =>
    intro w same _
    cases same
    exact CommitteesKept.refl _ _
  | @tail middleForked lastForked before step ih =>
    intro w same low
    subst same
    -- The state before the last step is in the same fork.
    obtain ⟨middle, rfl⟩ := fork_eq_of_chainSteps before step
    have start : getCurrentEpoch t ≤ getCurrentEpoch middle :=
      currentEpoch_le_of_chainSteps before
    have forward : getCurrentEpoch middle ≤ getCurrentEpoch w := step.currentEpoch_le
    -- The previous epoch never moves back either.
    have previous : getPreviousEpoch middle ≤ getPreviousEpoch w := by
      rw [UInt64.le_iff_toNat_le, getPreviousEpoch_toNat, getPreviousEpoch_toNat]
      exact Nat.sub_le_sub_right (UInt64.le_iff_toNat_le.mp forward) 1
    have kept := ih middle rfl (UInt64.le_trans previous low)
    rcases step.slot_or_block with slot | ⟨engine, block, processed⟩
    · exact kept.trans (committeesKept_advanceSlot apart slot low start)
    · exact kept.trans
        (committeesKept_processBlock apart processed (UInt64.le_trans previous low) start)

/-- A run at one PQ fork, from a state of an epoch to a state of the next, keeps that epoch.

It keeps its active indices, their checked read, its committees and their count per slot. -/
theorem previousEpochKept_of_chainSteps {fork : Fork} (pq : .pq ≤ fork)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {t w : BeaconState preset fork}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, t⟩ ⟨fork, w⟩)
    (next : getPreviousEpoch w = getCurrentEpoch t) :
    getActiveValidatorIndices w (getCurrentEpoch t) =
        getActiveValidatorIndices t (getCurrentEpoch t) ∧
      getActiveValidatorIndicesChecked w (getCurrentEpoch t) =
        getActiveValidatorIndicesChecked t (getCurrentEpoch t) ∧
      CommitteesKept config (getCurrentEpoch t) t w ∧
      getCommitteeCountPerSlot config w (getCurrentEpoch t) =
        getCommitteeCountPerSlot config t (getCurrentEpoch t) := by
  -- Activity is kept up to the fixed epoch of the first state, which is at least its epoch.
  have active := activeKept_of_chainSteps steps (PqUncrossed.of_pq_le pq)
  have le := getCurrentEpoch_le_activityFixedEpoch t
  have indices := active.getActiveValidatorIndices_eq le
  refine ⟨indices, active.getActiveValidatorIndicesChecked_eq le,
    committeesKept_of_chainSteps apart steps w rfl (UInt64.le_of_eq next), ?_⟩
  -- The count reads only the number of active indices, at the same fork.
  simp only [getCommitteeCountPerSlot, indices]

end EthLib.Consensus
