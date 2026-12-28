import PqRing.DrawSyncControl
import EthLib.Consensus.Proofs.ForkChoice.HeadVoteReads

/-!
# `isHeadWeak` reads the equivocation of a slashed member of the justified core

Agreement on the unslashed justified core alone does not preserve `isHeadWeak`.

The store's boost root names no stored block, so `BoostEquivocatorsAgree` holds vacuously here.

This control separates `isHeadWeak` only, for the PQ-FORK section on the head's reads.

It is written for pq-orbit-swarm task 427.

Its state is on the minimal preset at PQ, at slot 0 of epoch 0.

Its registry is one validator at the Electra cap, and that validator is slashed.

Every stored attesting set is that of epoch 0, whose core is validator 0 and whose orbit is empty.

The head block is at slot 7, whose one committee is validator 0.

The store holds no latest message, and the justified state is the head's state.

- `weak_without`: with no equivocator, the head is weak.
- `strong_with`: with validator 0 as the one equivocator, it is not.
- `boost_needed`: the two stores agree on the votes of the unslashed justified core.
  The one difference is a slashed member of that core in the head's committee.
  So whether the head is weak reads that member's equivocation, as `is_head_weak` does.
-/

namespace EthLib.Consensus.HeadWeakSlashedControl

open Base DrawSyncControl

/-- A slashed validator at the Electra cap. -/
def slashedV : Validator := { electraV with slashed := true }

/-- The attesting set of epoch 0 whose core is validator 0, with no orbit. -/
def coreZero : AttestingSet Preset.minimal :=
  ⟨0, ⟨#[0], by decide⟩, ⟨#[], Nat.zero_le _⟩, 0⟩

/-- A minimal-preset PQ state at slot 0 whose registry is the slashed validator. -/
noncomputable def state : BeaconState Preset.minimal .pq :=
  { anyState Preset.minimal .pq (by decide) with
    validators := .ofData #[slashedV] rfl
    attestingSets := fun _ => Vector.replicate _ coreZero }

/-- The head's root. -/
def headRoot : Root := Vector.replicate 32 1

/-- The justified checkpoint, at epoch 0. -/
def justified : Checkpoint := ⟨0, Vector.replicate 32 2⟩

/-- A bid at PQ with every field zero or empty. -/
def bid : SignedExecutionPayloadBid Preset.minimal .pq where
  message := ⟨Vector.replicate 32 0, Vector.replicate 32 0, Vector.replicate 32 0,
    Vector.replicate 32 0, Vector.replicate 20 0, 0, 0, 0, 0, 0,
    ⟨#[], Serialization.Ssz.withinBound_zero _⟩, Vector.replicate 32 0⟩
  signature := fun pq => absurd pq (by decide)
  xmssSignature := fun _ => Vector.replicate _ 0

/-- A block body at PQ with every field empty or zero. -/
def body : BeaconBlockBody Preset.minimal .pq where
  randaoReveal := fun pq => absurd pq (by decide)
  vrfReveal := fun _ => Vector.replicate _ (Vector.replicate 40 0)
  eth1Data := fun pq => absurd pq (by decide)
  graffiti := Vector.replicate 32 0
  proposerSlashings := ⟨#[], Serialization.Ssz.withinBound_zero _⟩
  attesterSlashings := ⟨#[], Serialization.Ssz.withinBound_zero _⟩
  attestations := ⟨#[], Serialization.Ssz.withinBound_zero _⟩
  deposits := fun pq => absurd pq (by decide)
  voluntaryExits := fun pq => absurd pq (by decide)
  syncAggregate := fun during => absurd during.2 (by decide)
  executionPayload := fun during => absurd during.2 (by decide)
  blsToExecutionChanges := fun during => absurd during.2 (by decide)
  blobKzgCommitments := fun during => absurd during.2 (by decide)
  executionRequests := fun during => absurd during.2 (by decide)
  signedExecutionPayloadBid := fun _ => bid
  payloadAttestations := fun during => absurd during.2 (by decide)
  parentExecutionRequests := fun _ => ExecutionRequests.empty _ _

/-- The head block, at slot 7: the last slot of epoch 0 on the minimal preset. -/
noncomputable def headBlock : BeaconBlock Preset.minimal .pq :=
  ⟨7, 0, Vector.replicate 32 2, Vector.replicate 32 0, body⟩

/-- The minimal configuration with Izar, and so PQ, from epoch 0. -/
def config : Config := { Config.minimal with IZAR_FORK_EPOCH := 0 }

/-- A store with the head block, whose state and the justified state are `state`.

It holds no latest message and no equivocator. -/
noncomputable def store : Store Preset.minimal .pq where
  timeMs := 0
  genesisTimeMs := 0
  justifiedCheckpoint := justified
  finalizedCheckpoint := justified
  unrealizedJustifiedCheckpoint := justified
  unrealizedFinalizedCheckpoint := justified
  proposerBoostRoot := Vector.replicate 32 0
  equivocatingIndices := []
  blocks := Std.TreeMap.empty.insert headRoot headBlock
  blockStates := Std.TreeMap.empty.insert headRoot state
  blockTimeliness := ∅
  ptcTimeliness := fun _ => ∅
  checkpointStates := Std.TreeMap.empty.insert justified state
  latestMessages := ∅
  unrealizedJustifications := ∅
  payloads := fun _ => ∅
  payloadTimelinessVote := fun _ => ∅
  payloadDataAvailabilityVote := fun _ => ∅

/-- An answer whose optional value is a Boolean is that Boolean. -/
theorem ok_of_toOption {result : Except ForkChoiceError Bool} {value : Bool}
    (read : result.toOption = some value) : result = .ok value := by
  cases result <;> simp_all [Except.toOption]

/-- A count whose optional value is a number is that number. -/
theorem ok_of_count {result : Except AccessorError UInt64} {value : UInt64}
    (read : result.toOption = some value) : result = .ok value := by
  cases result <;> simp_all [Except.toOption]

/-- A committee whose optional value is an array is that array. -/
theorem ok_of_committee {result : Except AccessorError (Array ValidatorIndex)}
    {value : Array ValidatorIndex} (read : result.toOption = some value) : result = .ok value := by
  cases result <;> simp_all [Except.toOption]

/-- With no equivocator, the head is weak: its weight 0 is below the threshold. -/
theorem weak_without : store.isHeadWeak config headRoot = .ok true :=
  ok_of_toOption (by decide +kernel)

/-- With validator 0 as the one equivocator, the head is not weak. -/
theorem strong_with :
    (store.withVotes store.latestMessages [0]).isHeadWeak config headRoot = .ok false :=
  ok_of_toOption (by decide +kernel)

/-- The justified state is `state`. -/
theorem justifiedState : store.getCheckpointState config store.justifiedCheckpoint = .ok state :=
  rfl

/-- The attesting set of epoch 0 is `coreZero`. -/
theorem heldSet : getAttestingSet state (by decide) (getCurrentEpoch state) = .ok coreZero := rfl

/-- Validator 0 is slashed in `state`. -/
theorem slashed0 : ¬ RegisteredUnslashed state 0 := by
  rintro ⟨validator, found, unslashed⟩
  have same : validator = slashedV := by
    have held : state.validators.data[0]? = some slashedV := rfl
    exact Option.some.inj (found.symm.trans held)
  subst same
  simp [slashedV] at unslashed

/-- Validator 0 is in the core of the justified state. -/
theorem inCore0 : InCurrentCore state (by decide) 0 := ⟨coreZero, heldSet, by decide⟩

/-- Validator 0 is in the committee of the head's slot. -/
theorem inCommittee0 : store.InHeadCommittees headRoot 0 := by
  refine ⟨state, headBlock, 1, 0, #[0], rfl, rfl, ?_, by decide, ?_, by simp⟩
  · exact ok_of_count (by decide +kernel)
  · exact ok_of_committee (by decide +kernel)

/-- The two stores agree on the votes of the unslashed justified core, which is empty.

Yet the head is weak in one and not in the other, through a slashed core member's equivocation. -/
theorem boost_needed :
    Store.JustifiedVotesAgree (by decide) config store store.latestMessages [0] ∧
      InCurrentCore state (by decide) 0 ∧ ¬ RegisteredUnslashed state 0 ∧
      store.InHeadCommittees headRoot 0 ∧
      (store.withVotes store.latestMessages [0]).isHeadWeak config headRoot ≠
        store.isHeadWeak config headRoot := by
  refine ⟨?_, inCore0, slashed0, inCommittee0, by rw [strong_with, weak_without]; simp⟩
  intro justified known index ⟨⟨set, held, member⟩, unslashed⟩
  rw [justifiedState, Except.ok.injEq] at known
  subst known
  rw [heldSet, Except.ok.injEq] at held
  subst held
  have zero : index = 0 := by simpa [coreZero] using member
  subst zero
  exact absurd unslashed slashed0

#print axioms boost_needed

end EthLib.Consensus.HeadWeakSlashedControl
