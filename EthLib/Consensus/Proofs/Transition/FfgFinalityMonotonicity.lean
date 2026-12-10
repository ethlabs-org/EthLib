module

public import EthLib.Consensus.Proofs.Models.Ffg.Monotonicity
public import EthLib.Consensus.Proofs.Transition.FfgFinalityChain

/-!
# Proofs: a chain's finalized checkpoint in larger vote and weight sets

The chain theorem uses the votes of its block steps and the balances of its justifying states.

Adding votes and allowed weights keeps its finalized checkpoint slack-finalized.

Its validator sets and second sets stay those of the chain theorem.

This result does not identify validator indices or establish root ancestry across two chains.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models Models.Ffg

variable {ν β : Type*} {block : Root → β}

/-- Adding attestation data adds votes to the model. -/
theorem ffgVotes_mono {attested more : Set (ν × AttestationData)} (included : attested ⊆ more) :
    ffgVotes block attested ⊆ ffgVotes block more :=
  Set.image_mono included

variable {preset : Preset} {config : Config} {checks : SignatureChecks} [Preorder β]
  {attested : Set (ValidatorIndex × AttestationData)}
  {W : Models.Ffg.Checkpoint β → Set (ValidatorIndex → ℕ)}

/-- A chain's finalized checkpoint remains slack-finalized with more votes and allowed weights.

The validator sets are the active sets read in the last state, as in the chain theorem.

The larger sets must contain the votes and justifying balances of the run.

The preset, stake and root-order hypotheses of the chain theorem are unchanged. -/
theorem slackFinalized_activeSetAt_of_chainSteps_of_subset
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 3 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {state : BeaconState preset fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    {phase0 : fork = .phase0}
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state)
    {last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ last)
    (beforePq : last.fork < .pq)
    (meets : ∀ forked after,
      Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ forked →
      ChainStep config checks forked after →
      Relation.ReflTransGen (ChainStep config checks) after last →
      SlackStepBounds block forked after)
    (weights : ∀ c, justifyingBalances config checks block ⟨fork, state⟩ last c ⊆ W c)
    (votes : runVotes config checks ⟨fork, state⟩ last ⊆ attested) :
    SlackFinalized (fun c => activeSetAt last.state c.epoch)
      (fun c => activeSetAt last.state (c.epoch + 1)) W (block (Vector.replicate 32 0))
      (ffgVotes block attested) (last.state.finalizedCheckpoint.toFfg block) :=
  (slackFinalized_activeSetAt_of_chainSteps positive window apart computed steps beforePq
    meets).mono
    weights (ffgVotes_mono votes)

/-- On one run from genesis, the finalized checkpoint stays slack-finalized in larger sets.

The validator sets are those of `slackFinalized_justifyingSet_on`, at every fork.

It takes the same `boundary`, which the specification forces at the epoch before PQ.

The larger sets must contain the votes and justifying balances of the run. -/
theorem slackFinalized_justifyingSet_on_of_subset
    [Fact preset.JustifyingSlotApart]
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 3 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {state : BeaconState preset fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    {phase0 : fork = .phase0}
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state)
    (separated : config.ForkEpochsSeparated) {last : ForkedBeaconState preset}
    (tail : Run config checks ⟨fork, state⟩ last)
    -- The justifying steps of a checkpoint of the epoch before PQ read one set.
    (boundary : ∀ e, e + 1 = config.PQ_FORK_EPOCH.toNat → JustifyingSetsAgreeOnAt block tail e)
    (meets : ∀ {u v : ForkedBeaconState preset} (step : Step config checks u v),
      tail.Contains step → SlackStepBounds block u v)
    (weights : ∀ c, justifyingBalances config checks block ⟨fork, state⟩ last c ⊆ W c)
    (votes : runVotes config checks ⟨fork, state⟩ last ⊆ attested) :
    SlackFinalized (justifyingSetOn block tail) (justifyingNextSetOn block tail) W
      (block (Vector.replicate 32 0)) (ffgVotes block attested)
      (last.state.finalizedCheckpoint.toFfg block) :=
  (slackFinalized_justifyingSet_on positive window apart computed separated tail boundary
    meets).mono
    weights (ffgVotes_mono votes)

end EthLib.Consensus
