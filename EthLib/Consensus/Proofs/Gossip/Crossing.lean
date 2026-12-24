module

public import EthLib.Consensus.Gossip.Crossing
public import EthLib.Consensus.Proofs.ForkChoice.Store
public import EthLib.Consensus.Proofs.Gossip.Attestation
public import EthLib.Consensus.Proofs.Gossip.Payload
public import EthLib.Consensus.Proofs.Transition.ForkBoundary

/-!
# Proofs: Izar gossip while a node still reads Heze blocks and states

- On a view with no Heze block, each check gives what the check on an Izar store gives.
- What each check reads of a Heze state, at the switch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Networking.Gossip Networking.Gossip.ValidationResult

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## States across the switch -/

/-- An Izar state advances as on a store of Izar alone, since no fork follows Izar. -/
theorem ForkedBeaconState.izarStateAt_of_izar {state : BeaconState preset .pq} {slot : Slot} :
    (⟨.pq, state⟩ : ForkedBeaconState preset).izarStateAt config checks slot =
      (processSlots config checks state slot).mapError .transition := by
  unfold ForkedBeaconState.izarStateAt
  rw [processSlotsAcross_of_before (by simp [Config.nextFork])]
  cases processSlots config checks state slot <;> rfl

namespace CrossingView

variable {view : CrossingView preset}

/-- Whether a view holds no Heze block, as on a node that started from an Izar block. -/
structure OnlyIzar (view : CrossingView preset) : Prop where
  /-- It knows no Heze block. -/
  blocks : ∀ root : Root, view.heze.blocks[root]? = none
  /-- It holds no Heze state. -/
  states : ∀ root : Root, view.heze.blockStates[root]? = none
  /-- It holds no payload of a Heze block. -/
  payloads : ∀ root : Root, view.heze.isPayloadVerified (by decide) root = false

section Agreement

variable (only : view.OnlyIzar)
include only

theorem header?_of_onlyIzar (root : Root) :
    view.header? root = (view.izar.blocks[root]?).map fun block => (block.slot, block.parentRoot) := by
  unfold header?
  cases view.izar.blocks[root]? <;> simp [only.blocks]

theorem state?_of_onlyIzar (root : Root) :
    view.state? root = (view.izar.blockStates[root]?).map (ForkedBeaconState.mk .pq) := by
  unfold state?
  cases view.izar.blockStates[root]? <;> simp [only.states]

theorem blockState_of_onlyIzar (root : Root) :
    view.blockState root = (view.izar.blockState root).map (ForkedBeaconState.mk .pq) := by
  unfold blockState Store.blockState
  rw [state?_of_onlyIzar only]
  cases view.izar.blockStates[root]? <;> rfl

theorem isPayloadVerified_of_onlyIzar (root : Root) :
    view.isPayloadVerified root = view.izar.isPayloadVerified (by decide) root := by
  simp [isPayloadVerified, only.payloads]

theorem ancestor_of_onlyIzar (root : Root) (slot : Slot) (status : PayloadStatus) :
    view.ancestor root slot = (view.izar.getAncestor ⟨root, status⟩ slot).map (·.root) := by
  fun_induction view.ancestor root slot generalizing status with
  | case1 root missing =>
    rw [header?_of_onlyIzar only, Option.map_eq_none_iff] at missing
    rw [Store.getAncestor]
    split <;> simp_all [throw, throwThe, MonadExceptOf.throw, Except.map]
  | case2 root blockSlot parentRoot found low =>
    rw [header?_of_onlyIzar only, Option.map_eq_some_iff] at found
    obtain ⟨block, known, same⟩ := found
    cases same
    rw [Store.getAncestor]
    split <;> simp_all [pure, Except.pure, Except.map]
  | case3 root blockSlot parentRoot found high missing =>
    rw [header?_of_onlyIzar only, Option.map_eq_some_iff] at found
    obtain ⟨block, known, same⟩ := found
    cases same
    rw [header?_of_onlyIzar only, Option.map_eq_none_iff] at missing
    rw [Store.getAncestor]
    split
    · simp_all
    · rename_i other same
      rw [known, Option.some.injEq] at same
      subst same
      rw [ite_eq_right high]
      split
      · rfl
      · simp_all
  | case4 root blockSlot parentRoot found high parentSlot snd parentFound lower ih =>
    rw [header?_of_onlyIzar only, Option.map_eq_some_iff] at found parentFound
    obtain ⟨block, known, same⟩ := found
    cases same
    obtain ⟨parent, parentKnown, same⟩ := parentFound
    cases same
    rw [Store.getAncestor_step (node := ⟨root, status⟩) known high parentKnown lower]
    exact ih _
  | case5 root blockSlot parentRoot found high parentSlot snd parentFound notLower =>
    rw [header?_of_onlyIzar only, Option.map_eq_some_iff] at found parentFound
    obtain ⟨block, known, same⟩ := found
    cases same
    obtain ⟨parent, parentKnown, same⟩ := parentFound
    cases same
    rw [Store.getAncestor]
    split
    · simp_all
    · rename_i other same
      rw [known, Option.some.injEq] at same
      subst same
      rw [ite_eq_right high]
      split
      · simp_all
      · rename_i above same
        rw [parentKnown, Option.some.injEq] at same
        subst same
        rw [dite_eq_right notLower]
        rfl

theorem checkpointBlock_of_onlyIzar (root : Root) (epoch : Epoch) :
    view.checkpointBlock root epoch = view.izar.getCheckpointBlock root epoch := by
  unfold checkpointBlock Store.getCheckpointBlock
  cases computeStartSlotAtEpoch preset epoch with
  | error => rfl
  | ok start =>
    simp only [Except.mapError, bind, Except.bind, ancestor_of_onlyIzar only root start .pending]
    cases view.izar.getAncestor ⟨root, .pending⟩ start <;> rfl

theorem votedBlockOutcome_of_onlyIzar (root : Root) :
    view.votedBlockOutcome root = EthLib.Consensus.votedBlockOutcome view.izar root := by
  unfold votedBlockOutcome EthLib.Consensus.votedBlockOutcome
  rw [header?_of_onlyIzar only, state?_of_onlyIzar only, Option.isSome_map, Option.isSome_map]
  simp [Std.TreeMap.isSome_getElem?_eq_contains]

theorem voteOutcome_of_onlyIzar (statuses : PayloadStatuses) (data : AttestationData) :
    view.voteOutcome statuses data =
      EthLib.Consensus.voteOutcome view.izar statuses data := by
  unfold voteOutcome EthLib.Consensus.voteOutcome voteAncestryOutcome attestationPayloadOutcome
    Store.block
  simp only [checkpointBlock_of_onlyIzar only, header?_of_onlyIzar only,
    isPayloadVerified_of_onlyIzar only]
  cases view.izar.getCheckpointBlock data.beaconBlockRoot data.target.epoch with
  | error => rfl
  | ok target =>
    cases view.izar.getCheckpointBlock data.beaconBlockRoot
        view.izar.finalizedCheckpoint.epoch with
    | error =>
      by_cases same : (target == data.target.root) = true <;>
        simp [same, bind, Except.bind, rejectUnless, andThenM, pure, Except.pure]
    | ok finalized =>
      by_cases same : (target == data.target.root) = true <;>
        by_cases final : (finalized == view.izar.finalizedCheckpoint.root) = true <;>
        cases view.izar.blocks[data.beaconBlockRoot]? <;>
        simp (config := { decide := true }) [same, final, bind, Except.bind, rejectUnless,
          ignoreUnless, andThenM, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- **On an Izar store the crossing checks of a vote are the checks of the Izar topic.**

The head is the one of the fork choice, and the state after it is of an epoch from `F` on. -/
theorem validateSingleAttestation_of_onlyIzar {seen : Seen} {statuses : PayloadStatuses}
    {attestation : SingleAttestationPq} {currentTimeMs subnetId : UInt64} {node : ForkChoiceNode}
    (headOf : view.izar.getHead config = .ok node) (same : node.root = view.head) :
    view.validateSingleAttestation config checks seen statuses attestation currentTimeMs subnetId =
      validateSingleAttestationPq config checks seen view.izar statuses (by decide) attestation
        currentTimeMs subnetId := by
  have state : ∀ (head : BeaconState preset .pq) (target : Epoch),
      headStateAtEpoch config checks ⟨.pq, head⟩ target =
        gossipStateAtEpoch config checks head target := by
    intro head target
    unfold headStateAtEpoch gossipStateAtEpoch
    simp only [ForkedBeaconState.izarStateAt_of_izar]
    rfl
  unfold validateSingleAttestation validateSingleAttestationPq gossipHeadState
  simp only [votedBlockOutcome_of_onlyIzar only, voteOutcome_of_onlyIzar only,
    blockState_of_onlyIzar only, headOf, same, bind, Except.bind]
  cases view.izar.blockState view.head with
  | error => rfl
  | ok head => simp only [Except.map, state]

end Agreement

end CrossingView

end EthLib.Consensus
