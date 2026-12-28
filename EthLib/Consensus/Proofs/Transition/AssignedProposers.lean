module

public import EthLib.Consensus.Proofs.Proposers
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.Trace
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.ProposerLookahead
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance

/-!
# Proofs: each proposer of the lookahead names an assigned validator

From Fulu the state keeps the proposers of the current epoch and the next `MIN_SEED_LOOKAHEAD` ones.

Each was drawn active in its epoch, so its activation epoch is assigned.

A step that keeps each validator with an assigned activation keeps the property.

`Proofs/Transition/AssignedProposersRun` carries it along a chain from a state before Fulu.

The same holds from any first state whose lookahead proposers are assigned.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- From Fulu, each entry of the lookahead names a validator of the registry.

That validator has an assigned activation epoch.

Before Fulu the state has no lookahead, and the property holds. -/
def AssignedProposers {f : Fork} (s : BeaconState preset f) : Prop :=
  ∀ fulu : .fusaka ≤ f, ∀ i ∈ (s.proposerLookahead fulu).toList,
    ∃ v, s.validators.data[i.toNat]? = some v ∧ v.activationEpoch ≠ FAR_FUTURE_EPOCH

/-- Each proposer of an epoch names a validator with an assigned activation epoch. -/
theorem getBeaconProposerIndices_assigned {f : Fork} {s : BeaconState preset f} {epoch : Epoch}
    {proposers : Vector ValidatorIndex preset.SLOTS_PER_EPOCH.toNat}
    (ok : getBeaconProposerIndices s epoch = .ok proposers) :
    ∀ i ∈ proposers.toList,
      ∃ v, s.validators.data[i.toNat]? = some v ∧ v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
  intro i member
  obtain ⟨v, found, active⟩ := getBeaconProposerIndices_active ok i member
  exact ⟨v, found, Internal.assigned_of_active active⟩

/-- Proposers stay assigned from one state to another that keeps the lifecycle of the registry.

The two states may be of different forks. -/
theorem AssignedProposers.transfer {f g : Fork} {s : BeaconState preset f}
    {t : BeaconState preset g} (held : AssignedProposers s) (life : RegistryLifecycle s t)
    -- From Fulu, the lookahead of the second state is a lookahead of the first.
    (back : ∀ late : .fusaka ≤ g, ∃ early : .fusaka ≤ f,
      t.proposerLookahead late = s.proposerLookahead early) : AssignedProposers t := by
  intro late i member
  obtain ⟨early, same⟩ := back late
  rw [same] at member
  obtain ⟨v, found, assigned⟩ := held early i member
  obtain ⟨w, read, kept⟩ := life.validators i.toNat v found
  exact ⟨w, read, (kept.activationEpoch assigned) ▸ assigned⟩

/-- Proposers stay assigned when each validator with an assigned activation keeps it.

The two states may be of different forks. -/
theorem AssignedProposers.transferActivated {f g : Fork} {s : BeaconState preset f}
    {t : BeaconState preset g} (held : AssignedProposers s) (life : ActivatedLifecycle s t)
    -- From Fulu, the lookahead of the second state is a lookahead of the first.
    (back : ∀ late : .fusaka ≤ g, ∃ early : .fusaka ≤ f,
      t.proposerLookahead late = s.proposerLookahead early) : AssignedProposers t := by
  intro late i member
  obtain ⟨early, same⟩ := back late
  rw [same] at member
  obtain ⟨v, found, assigned⟩ := held early i member
  obtain ⟨w, read, kept⟩ := life.validators i.toNat v found
  exact ⟨w, read, ((kept assigned).activationEpoch assigned) ▸ assigned⟩

/-- Each entry of a drawn lookahead names a validator with an assigned activation epoch. -/
theorem initializeProposerLookahead_assigned {f : Fork} {s : BeaconState preset f}
    {lookahead : Vector ValidatorIndex
      ((preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat)}
    (ok : initializeProposerLookahead s = .ok lookahead) :
    ∀ i ∈ lookahead.toList,
      ∃ v, s.validators.data[i.toNat]? = some v ∧ v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
  intro i member
  obtain ⟨k, inside, rfl⟩ := List.getElem_of_mem member
  obtain ⟨_, _, -, computed, drawn⟩ :=
    initializeProposerLookahead_drawn ok k (by simpa using inside)
  exact getBeaconProposerIndices_assigned computed _ (by simpa using drawn)

/-- A successful update of the lookahead keeps each of its proposers assigned. -/
theorem AssignedProposers.refresh {f : Fork} {s t : BeaconState preset f}
    {fulu : .fusaka ≤ f} (held : AssignedProposers s)
    (ok : processProposerLookahead s fulu = .ok t) : AssignedProposers t := by
  obtain ⟨epoch, _, rest⟩ := bind_ok_iff.mp ok
  obtain ⟨last, drawn, final⟩ := bind_ok_iff.mp rest
  cases final
  intro _ i member
  obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
  simp only [Vector.getElem_toList, Vector.getElem_ofFn]
  split
  · exact held fulu _ (by simp)
  · exact getBeaconProposerIndices_assigned drawn _ (by simp)

/-- A state before Fulu has no lookahead, so each proposer of it is assigned. -/
theorem AssignedProposers.of_lt_fusaka {fork : Fork} {state : BeaconState preset fork}
    -- The fork is before Fulu.
    (before : fork < .fusaka) :
    -- Every proposer of the lookahead is assigned.
    AssignedProposers state :=
  fun fulu => (Nat.not_le_of_lt before fulu).elim

/-- A proposer read from a state that holds the property names an assigned validator.

Before Fulu the proposer is drawn from the active validators, so it is assigned too. -/
theorem AssignedProposers.selected {f : Fork} {s : BeaconState preset f}
    (held : AssignedProposers s) {proposer : ValidatorIndex}
    (ok : getBeaconProposerIndex s = .ok proposer) :
    ∃ v, s.validators.data[proposer.toNat]? = some v ∧
      v.activationEpoch ≠ FAR_FUTURE_EPOCH := by
  unfold getBeaconProposerIndex at ok
  split at ok
  · -- From Fulu the proposer is an entry of the lookahead.
    rename_i fulu
    split at ok
    · cases ok
    · cases ok
      exact held fulu _ (by apply List.getElem_mem)
  · -- Before Fulu the proposer is drawn from the active validators of the epoch.
    rename_i notFulu
    obtain ⟨seed, _, rest⟩ := bind_ok_iff.mp ok
    obtain ⟨active, checked, drawn⟩ := bind_ok_iff.mp rest
    have before : f < .pq := Nat.lt_trans (Nat.lt_of_not_le notFulu) (by decide)
    obtain ⟨v, found, live⟩ :=
      (mem_iff_of_getActiveValidatorIndicesChecked_ok (.of_lt before s) checked).mp
        (List.mem_toArray.mp (mem_of_computeProposerIndex drawn))
    -- Before PQ the active-index test is ordinary activity.
    rw [isAttestingAtFork_of_lt before] at live
    exact ⟨v, found, Internal.assigned_of_active live⟩

end EthLib.Consensus
