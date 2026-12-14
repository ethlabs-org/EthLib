module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBranchDrift
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.Committees

/-!
# The pin's window from the finalized state: one fork, joiners fixed at `fin`, and the transport

From PQ the pin's branches run from the finalized state `fin` to their last states.

The end reserves of the branches read their own states, and the call's allowance reads the call's.

This file proves the facts about that window that the transport from the ends to the call needs.

- Every state of the window has `fin`'s fork.
- The keys that join the active set at an end of the window are those that `fin` schedules.
- A key that `fin` schedules inside the window is a riser of the pin at every end before it joins.

`PinEndsTransport` is the premise that each end's kept rise and falls are at most the call's.

The upgrade's merge rise is not read here: `PinUpgradeWindow.mergeGain_eq_zero_of_window` drops it.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- Every state between two states of one fork has that fork.

An upgrade raises the fork, and no step lowers it (`fork_le_of_chainSteps`). -/
theorem pinWindow_fork_eq {fin last : BeaconState preset fork} {middle : ForkedBeaconState preset}
    (toMiddle : Relation.ReflTransGen (ChainStep config checks) ⟨fork, fin⟩ middle)
    (toLast : Relation.ReflTransGen (ChainStep config checks) middle ⟨fork, last⟩) :
    middle.fork = fork :=
  Fork.ctorIdx_injective (Nat.le_antisymm (fork_le_of_chainSteps toLast)
    (fork_le_of_chainSteps toMiddle))

/-- From PQ, the keys active at an epoch up to `fin`'s fixed epoch are those active at `fin`.

The run's start fixes activity up to its current epoch plus `MAX_SEED_LOOKAHEAD`.

So each end of the window reads the activity of the epochs it compares from `fin`. -/
theorem pinWindow_active_eq {fin z : BeaconState preset fork} (pq : .pq ≤ fork)
    (toZ : Relation.ReflTransGen (ChainStep config checks) ⟨fork, fin⟩ ⟨fork, z⟩) {epoch : Epoch}
    (fixed : epoch ≤ activityFixedEpoch fin) (i : ℕ) :
    isActiveAt z epoch i = isActiveAt fin epoch i :=
  activeKept_of_chainSteps_of_pq toZ pq epoch fixed i

/-- A key joins the active set at an end of the window exactly when `fin` schedules it so.

The end's epoch `e` and the next one must be within `fin`'s fixed epoch. -/
theorem pinWindow_joining_eq {fin z : BeaconState preset fork} (pq : .pq ≤ fork)
    (toZ : Relation.ReflTransGen (ChainStep config checks) ⟨fork, fin⟩ ⟨fork, z⟩)
    (fixed : getCurrentEpoch z + 1 ≤ activityFixedEpoch fin)
    (noWrap : getCurrentEpoch z < getCurrentEpoch z + 1)
    (i : ℕ) :
    (isActiveAt z (getCurrentEpoch z) i = false ∧ isActiveAt z (getCurrentEpoch z + 1) i = true) ↔
      (isActiveAt fin (getCurrentEpoch z) i = false ∧
        isActiveAt fin (getCurrentEpoch z + 1) i = true) := by
  rw [pinWindow_active_eq pq toZ (UInt64.le_trans (UInt64.le_of_lt noWrap) fixed) i,
    pinWindow_active_eq pq toZ fixed i]

/-- A key active at some epoch from the next one up to the window's end is a riser of the pin.

It reads only the state's own registry entry. -/
theorem pinUpcomingAt_of_activeAt {state : BeaconState preset fork} {windowEnd epoch : Epoch}
    {i : ℕ} (active : isActiveAt state epoch i = true) (after : getCurrentEpoch state + 1 ≤ epoch)
    (reach : epoch ≤ windowEnd) : pinUpcomingAt state windowEnd i = true := by
  obtain ⟨v, found, live⟩ := isActiveAt_eq_true_iff.mp active
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at live
  unfold pinUpcomingAt
  refine Bool.or_eq_true_iff.mpr (.inr ?_)
  rw [found]
  simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨UInt64.le_trans after reach, UInt64.le_trans live.1 reach⟩,
    UInt64.lt_of_le_of_lt after live.2⟩, UInt64.lt_of_le_of_lt live.1 live.2⟩

/-- From PQ, a key that `fin` schedules active inside the window is a riser at every end before it.

Take an end `z` of a branch from `fin`, and an epoch after `z`'s and within the window.

If `fin` holds the key active at that epoch, `z`'s registry does too, and the key is a riser at `z`.

So a pending joiner's rise before it joins is in each end's kept rise (`pinEndRise_le_keptRise`). -/
theorem pinUpcomingAt_of_scheduled {fin z : BeaconState preset fork} (pq : .pq ≤ fork)
    (toZ : Relation.ReflTransGen (ChainStep config checks) ⟨fork, fin⟩ ⟨fork, z⟩)
    {windowEnd epoch : Epoch} (fixed : windowEnd ≤ activityFixedEpoch fin) {i : ℕ}
    (scheduled : isActiveAt fin epoch i = true) (after : getCurrentEpoch z + 1 ≤ epoch)
    (reach : epoch ≤ windowEnd) : pinUpcomingAt z windowEnd i = true :=
  pinUpcomingAt_of_activeAt
    ((pinWindow_active_eq pq toZ (UInt64.le_trans reach fixed) i).trans scheduled) after reach

/-! ## The transport from the ends to the call -/

section Execution

variable {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- An assumption on the run from PQ: each branch end's kept rise and falls are at most the call's.

Take the calls and the branches of `BridgeFits`, with any runs of both branches.

At a slot step of either run that ends an epoch, read the pin-only reserve at the step's input.

Its kept rise is at most the call's (`pinCallParts`), and so are its falls.

Route (J) of pq-orbit-swarm task 349 proves `PinBalanceDriftWithin` from it at depth 4 or less. -/
def PinEndsTransport (g : ForkedBeaconState preset) (last : ℕ) : Prop :=
  ∀ (pq : .pq ≤ fork), ∀ u ∈ J, ∀ n (node : ForkChoiceNode)
    (pulled anc fin : BeaconState preset fork)
    (target : Checkpoint),
    (e.world n).time ≤ last →
    ((e.world n).state u).getHead config = .ok node →
    ((e.world n).state u).getPulledUpHeadState config node.root = .ok pulled →
    ((e.world n).state u).getCurrentTarget config node.root = .ok target →
    ((e.world n).state u).blockStates[target.root]? = some anc →
    (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin) →
    (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
    ∀ w ∈ J, ∀ k (root : Root) (base counted split : BeaconState preset fork),
    (e.world k).time ≤ last →
    ((e.world k).state w).blockStates[root]? = some base →
    (counted = base ∨ ∃ slot, processSlots config checks base slot = .ok counted) →
    Nonempty (Run config checks g ⟨fork, fin⟩) →
    Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) →
    ∀ (toPulled : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
      (toCounted : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩),
    anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch split →
    getCurrentEpoch pulled ≤ getCurrentEpoch counted →
    (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
    pinDepth pulled fin ≤ 4 →
    (∀ v ∈ heldCoreSets split pq ∪ heldCoreSets pulled pq,
      (slashedFlagAt pulled v.toNat).getD false = false) →
    (∀ v ∈ heldCoreSets split pq ∪ heldCoreSets counted pq,
      (slashedFlagAt counted v.toNat).getD false = false) →
    ∀ (z : BeaconState preset fork) (y : ForkedBeaconState preset)
      (computed : advanceSlotAcross config checks ⟨fork, z⟩ = .ok y),
    (toPulled.Contains (Step.slot computed) ∨ toCounted.Contains (Step.slot computed)) →
    getCurrentEpoch z < getCurrentEpoch y.state →
    (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)).keptRise ≤
        (pinCallParts config pulled fin).keptRise ∧
      (pinEndGainLoss config z fin (getCurrentEpoch pulled + 1)).falls ≤
        (pinCallParts config pulled fin).falls

end Execution

end EthLib.Consensus.Models.Network
