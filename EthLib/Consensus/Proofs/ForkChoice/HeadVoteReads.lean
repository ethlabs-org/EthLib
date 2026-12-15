module

public import EthLib.Consensus.Proofs.ForkChoice.CoreVoteReads

/-!
# Proofs: from PQ the head reads the votes of the justified core

The walk, its weights and the boost read the votes of the justified state's current core.

Source: gloas/fork-choice.md:536-675 and pq/fork-choice.md:332-415 at c9ff9d9a8.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork}

namespace Store

/-! ## The reads of the head that hold no vote -/

section Frame

variable (config : Config) (store : Store preset fork)
  (messages : Std.TreeMap ValidatorIndex (LatestMessage fork)) (equivocators : List ValidatorIndex)

@[simp] theorem proposerBoostRoot_withVotes :
    (store.withVotes messages equivocators).proposerBoostRoot = store.proposerBoostRoot := rfl

@[simp] theorem blocks_withVotes :
    (store.withVotes messages equivocators).blocks = store.blocks := rfl

@[simp] theorem finalizedCheckpoint_withVotes :
    (store.withVotes messages equivocators).finalizedCheckpoint = store.finalizedCheckpoint := rfl

@[simp] theorem unrealizedJustifiedCheckpoint_withVotes :
    (store.withVotes messages equivocators).unrealizedJustifiedCheckpoint =
      store.unrealizedJustifiedCheckpoint := rfl

@[simp] theorem getCurrentSlot_withVotes :
    (store.withVotes messages equivocators).getCurrentSlot config = store.getCurrentSlot config :=
  rfl

@[simp] theorem getCurrentStoreEpoch_withVotes :
    (store.withVotes messages equivocators).getCurrentStoreEpoch config =
      store.getCurrentStoreEpoch config := rfl

@[simp] theorem getVotingSource_withVotes (root : Root) :
    (store.withVotes messages equivocators).getVotingSource config root =
      store.getVotingSource config root := rfl

@[simp] theorem unrealizedJustification_withVotes (root : Root) :
    (store.withVotes messages equivocators).unrealizedJustification root =
      store.unrealizedJustification root := rfl

@[simp] theorem getCheckpointBlock_withVotes (root : Root) (epoch : Epoch) :
    (store.withVotes messages equivocators).getCheckpointBlock root epoch =
      store.getCheckpointBlock root epoch := by
  simp only [getCheckpointBlock, getAncestor_withVotes]

@[simp] theorem getNodeChildren_withVotes (node : ForkChoiceNode) :
    (store.withVotes messages equivocators).getNodeChildren node = store.getNodeChildren node :=
  rfl

@[simp] theorem nodeRank_withVotes (node : ForkChoiceNode) :
    (store.withVotes messages equivocators).nodeRank node = store.nodeRank node := rfl

@[simp] theorem isViableLeaf_withVotes (node : ForkChoiceNode) :
    (store.withVotes messages equivocators).isViableLeaf config node =
      store.isViableLeaf config node := by
  unfold isViableLeaf
  simp only [getCheckpointBlock_withVotes]
  rfl

/-- The viable subtree below a node reads no vote. -/
@[simp] theorem filterNodeTree_withVotes (node : ForkChoiceNode) :
    (store.withVotes messages equivocators).filterNodeTree config node =
      store.filterNodeTree config node := by
  -- By strong induction on the rank, which falls from a node to each child.
  suffices ∀ n node, store.nodeRank node = n →
      (store.withVotes messages equivocators).filterNodeTree config node =
        store.filterNodeTree config node from this _ node rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro node rank
    conv => lhs; rw [filterNodeTree]
    conv => rhs; rw [filterNodeTree]
    simp only [getNodeChildren_withVotes, isViableLeaf_withVotes]
    have step : (fun child => if _lower : (store.withVotes messages equivocators).nodeRank child <
          (store.withVotes messages equivocators).nodeRank node then
          (store.withVotes messages equivocators).filterNodeTree config child
        else throw (ForkChoiceError.parentSlotNotLower child.root)) =
        fun child => if _lower : store.nodeRank child < store.nodeRank node then
          store.filterNodeTree config child
        else throw (ForkChoiceError.parentSlotNotLower child.root) :=
      funext fun child => dite_congr rfl (fun lower => ih _ (rank ▸ lower) child rfl)
        (fun _ => rfl)
    rw [step]

@[simp] theorem getFilteredNodeTree_withVotes :
    (store.withVotes messages equivocators).getFilteredNodeTree config =
      store.getFilteredNodeTree config := by
  simp only [getFilteredNodeTree, filterNodeTree_withVotes, justifiedCheckpoint_withVotes]

@[simp] theorem tiebreaker_withVotes (node : ForkChoiceNode) :
    (store.withVotes messages equivocators).tiebreaker config node =
      store.tiebreaker config node := rfl

@[simp] theorem isPreviousSlotPayloadDecision_withVotes (node : ForkChoiceNode) :
    (store.withVotes messages equivocators).isPreviousSlotPayloadDecision config node =
      store.isPreviousSlotPayloadDecision config node := rfl

@[simp] theorem ptcTimely_withVotes (gloas : .glamsterdam ≤ fork) (root : Root) :
    (store.withVotes messages equivocators).ptcTimely gloas root = store.ptcTimely gloas root :=
  rfl

@[simp] theorem getProposerScore_withVotes :
    (store.withVotes messages equivocators).getProposerScore config =
      store.getProposerScore config := by
  simp only [getProposerScore, getCheckpointState_withVotes, justifiedCheckpoint_withVotes]

end Frame

/-! ## The head reads the votes of the justified core -/

section Head

variable (pq : .pq ≤ fork) (config : Config) (store : Store preset fork)
  (messages : Std.TreeMap ValidatorIndex (LatestMessage fork)) (equivocators : List ValidatorIndex)

/-- The votes that the walk's weights read: the unslashed justified core's. -/
def JustifiedVotesAgree : Prop :=
  ∀ justified, store.getCheckpointState config store.justifiedCheckpoint = .ok justified →
    store.VotesAgreeOn messages equivocators
      fun index => InCurrentCore justified pq index ∧ RegisteredUnslashed justified index

/-- The equivocators that the boost reads, through the weakness of the boosted block's parent.

They are the justified core's members in that parent's committees, slashed members included. -/
def BoostEquivocatorsAgree : Prop :=
  ∀ justified block,
    store.getCheckpointState config store.justifiedCheckpoint = .ok justified →
    store.block store.proposerBoostRoot = .ok block →
    store.EquivocatorsAgreeOn equivocators
      fun index => InCurrentCore justified pq index ∧ store.InHeadCommittees block.parentRoot index

/-- From PQ whether the boost applies reads the equivocators of the boosted block's parent.

It reads the unslashed justified core's votes, and the justified core's equivocators there. -/
theorem shouldApplyProposerBoost_withVotes (gloas : .glamsterdam ≤ fork)
    (votes : JustifiedVotesAgree pq config store messages equivocators)
    (boost : BoostEquivocatorsAgree pq config store equivocators) :
    (store.withVotes messages equivocators).shouldApplyProposerBoost config gloas =
      store.shouldApplyProposerBoost config gloas := by
  unfold shouldApplyProposerBoost
  simp only [proposerBoostRoot_withVotes, block_withVotes, ptcTimely_withVotes, blocks_withVotes]
  by_cases unboosted : store.proposerBoostRoot = Vector.replicate 32 0
  · simp only [unboosted, ↓reduceIte]
  simp only [unboosted, ↓reduceIte]
  cases blockOk : store.block store.proposerBoostRoot with
  | error e => simp only [bind, Except.bind]
  | ok block =>
    simp only [bind, Except.bind,
      isHeadWeak_withVotes pq config store messages equivocators block.parentRoot
        fun justified justifiedOk =>
          ⟨votes justified justifiedOk, boost justified block justifiedOk blockOk⟩]

/-- From PQ a node's weight reads the votes of the justified core.

The votes come from the tally of the justified state, as the head computes it once. -/
theorem getWeight_withVotes (votes : JustifiedVotesAgree pq config store messages equivocators)
    (boost : BoostEquivocatorsAgree pq config store equivocators) (node : ForkChoiceNode) :
    (store.withVotes messages equivocators).getWeight config
        ((store.withVotes messages equivocators).justifiedTally config) node =
      store.getWeight config (store.justifiedTally config) node := by
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  unfold getWeight justifiedTally
  simp only [getCheckpointState_withVotes, justifiedCheckpoint_withVotes,
    isPreviousSlotPayloadDecision_withVotes, gloas, ↓reduceDIte, ↓reduceIte,
    shouldApplyProposerBoost_withVotes pq config store messages equivocators gloas votes boost,
    proposerBoostRoot_withVotes, isAncestor_withVotes, getProposerScore_withVotes]
  cases justifiedOk : store.getCheckpointState config store.justifiedCheckpoint with
  | error e => simp only [bind, Except.bind]
  | ok justified =>
    -- The score from the tally of a state is the attestation score in that state.
    have score : (store.withVotes messages equivocators).scoreFromTally
        ((store.withVotes messages equivocators).tallyVotes justified) node =
        store.scoreFromTally (store.tallyVotes justified) node :=
      getAttestationScore_withVotes pq store messages equivocators node justified
        (votes justified justifiedOk)
    simp only [bind, Except.bind, pure, Except.pure, score]

/-- From PQ weighing a node reads the votes of the justified core. -/
theorem weighNode_withVotes (votes : JustifiedVotesAgree pq config store messages equivocators)
    (boost : BoostEquivocatorsAgree pq config store equivocators) :
    (store.withVotes messages equivocators).weighNode config
        ((store.withVotes messages equivocators).justifiedTally config) =
      store.weighNode config (store.justifiedTally config) := by
  funext node
  simp only [weighNode, tiebreaker_withVotes,
    getWeight_withVotes pq config store messages equivocators votes boost]

/-- From PQ the heaviest child of a node reads the votes of the justified core. -/
theorem heaviestChild_withVotes (votes : JustifiedVotesAgree pq config store messages equivocators)
    (boost : BoostEquivocatorsAgree pq config store equivocators) (nodes : List ForkChoiceNode)
    (node : ForkChoiceNode) :
    (store.withVotes messages equivocators).heaviestChild config
        ((store.withVotes messages equivocators).justifiedTally config) nodes node =
      store.heaviestChild config (store.justifiedTally config) nodes node := by
  simp only [heaviestChild, getNodeChildren_withVotes,
    weighNode_withVotes pq config store messages equivocators votes boost]

/-- From PQ the walk from a node reads the votes of the justified core. -/
theorem getHeadFrom_withVotes (votes : JustifiedVotesAgree pq config store messages equivocators)
    (boost : BoostEquivocatorsAgree pq config store equivocators) (nodes : List ForkChoiceNode)
    (head : ForkChoiceNode) :
    (store.withVotes messages equivocators).getHeadFrom config
        ((store.withVotes messages equivocators).justifiedTally config) nodes head =
      store.getHeadFrom config (store.justifiedTally config) nodes head := by
  -- By strong induction on the rank, which falls at each step of the walk.
  suffices ∀ n head, store.nodeRank head = n →
      (store.withVotes messages equivocators).getHeadFrom config
          ((store.withVotes messages equivocators).justifiedTally config) nodes head =
        store.getHeadFrom config (store.justifiedTally config) nodes head from this _ head rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro head rank
    conv => lhs; rw [getHeadFrom]
    conv => rhs; rw [getHeadFrom]
    rw [heaviestChild_withVotes pq config store messages equivocators votes boost]
    cases childOk : store.heaviestChild config (store.justifiedTally config) nodes head with
    | error e => simp only [bind, Except.bind]
    | ok child =>
      simp only [bind, Except.bind]
      cases child with
      | none => rfl
      | some child =>
        simp only [nodeRank_withVotes]
        exact dite_congr rfl (fun lower => ih _ (rank ▸ lower) child rfl) (fun _ => rfl)

/-- From PQ the head reads the latest messages and equivocations of the justified core only.

The weights read the votes of the unslashed members of the justified state's current core.

The boost reads the equivocations of that core's members in the boosted parent's committees.

That second read includes slashed members, as the parent's weakness counts them. -/
theorem getHead_withVotes (votes : JustifiedVotesAgree pq config store messages equivocators)
    (boost : BoostEquivocatorsAgree pq config store equivocators) :
    (store.withVotes messages equivocators).getHead config = store.getHead config := by
  unfold getHead
  simp only [getFilteredNodeTree_withVotes, justifiedCheckpoint_withVotes,
    getHeadFrom_withVotes pq config store messages equivocators votes boost]

/-! ## The inputs that follow the head -/

/-- From PQ the committees of a slot at the head read the votes of the justified core only. -/
theorem getSlotCommittee_ofHead_withVotes
    (votes : JustifiedVotesAgree pq config store messages equivocators)
    (boost : BoostEquivocatorsAgree pq config store equivocators) (slot : Slot) :
    ((store.withVotes messages equivocators).getHead config >>= fun head =>
        (store.withVotes messages equivocators).getSlotCommittee config head.root slot) =
      (store.getHead config >>= fun head => store.getSlotCommittee config head.root slot) := by
  simp only [getHead_withVotes pq config store messages equivocators votes boost,
    getSlotCommittee_withVotes]

/-- From PQ the pulled-up head state reads the votes of the justified core only. -/
theorem getPulledUpHeadState_ofHead_withVotes
    (votes : JustifiedVotesAgree pq config store messages equivocators)
    (boost : BoostEquivocatorsAgree pq config store equivocators) :
    ((store.withVotes messages equivocators).getHead config >>= fun head =>
        (store.withVotes messages equivocators).getPulledUpHeadState config head.root) =
      (store.getHead config >>= fun head => store.getPulledUpHeadState config head.root) := by
  simp only [getHead_withVotes pq config store messages equivocators votes boost,
    getPulledUpHeadState_withVotes]

/-- From PQ the current target reads the votes of the justified core only. -/
theorem getCurrentTarget_ofHead_withVotes
    (votes : JustifiedVotesAgree pq config store messages equivocators)
    (boost : BoostEquivocatorsAgree pq config store equivocators) :
    ((store.withVotes messages equivocators).getHead config >>= fun head =>
        (store.withVotes messages equivocators).getCurrentTarget config head.root) =
      (store.getHead config >>= fun head => store.getCurrentTarget config head.root) := by
  simp only [getHead_withVotes pq config store messages equivocators votes boost,
    getCurrentTarget_withVotes]

end Head

end Store

end EthLib.Consensus
