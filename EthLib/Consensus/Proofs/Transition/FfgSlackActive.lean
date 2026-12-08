module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.FfgSlackChain

/-!
# Proofs: along a chain, the justified checkpoints are slack-justified for the active sets

The theorem on chains takes the sets, weights and votes of the model as parameters.

Here they come from the chain itself:

- The validator set of a checkpoint is the active set of its epoch, in the last state of the run.
- Its second set is the active set of the next epoch, in the last state.
- Its weights are the effective balances of each state at the end of its epoch or the next one.
- The votes are those that the block steps between the first and the last state cast.

From the step that justifies a checkpoint of an epoch on, the active set of that epoch stays fixed.

The blocks of the model can also be the roots themselves, ordered by the links of reached states.

The slack is the stake of the set `E(V t, U t)` of Gasper §8.6, Definition 8.1.

The paper is [arXiv 2003.03052v3](https://arxiv.org/abs/2003.03052v3).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models Models.Ffg

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {β : Type*} [Preorder β]
  {block : Root → β}

/-- The active set of an epoch of the model in a state.

An epoch of 2^64 or more wraps to a smaller one, so the next set of the last epoch is that of 0. -/
def activeSetAt {fork : Fork} (state : BeaconState preset fork) (epoch : ℕ) :
    Finset ValidatorIndex :=
  (getActiveValidatorIndices state epoch.toUInt64).toFinset

/-- The active set of an epoch of the model, read at the number of an epoch of the state. -/
@[simp] theorem activeSetAt_toNat {fork : Fork} (state : BeaconState preset fork) (epoch : Epoch) :
    activeSetAt state epoch.toNat = (getActiveValidatorIndices state epoch).toFinset := by
  simp only [activeSetAt, UInt64.ofNat_toNat]

/-- The effective balances of each state whose next step may justify a checkpoint.

The state lies on any run of steps from the first state to the last one.

A map from roots to blocks that tells roots apart keeps the set small. -/
def justifyingBalances (config : Config) (checks : SignatureChecks) (block : Root → β)
    (first last : ForkedBeaconState preset) (c : Models.Ffg.Checkpoint β) :
    Set (ValidatorIndex → ℕ) :=
  {weights | ∃ forked after, Relation.ReflTransGen (ChainStep config checks) first forked ∧
    -- Its next step on that run is a slot that ends an epoch.
    --
    -- The epoch step of that slot may justify the checkpoint.
    --
    -- The finalization rules may read it.
    --
    -- That step need not justify the checkpoint.
    ChainStep config checks forked after ∧ after.state.slot ≠ forked.state.slot ∧
    (forked.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 ∧
    Relation.ReflTransGen (ChainStep config checks) after last ∧
    -- The epoch of the checkpoint is the previous or the current epoch of the state.
    ∃ (current : Bool) (root : Root),
      getBlockRoot forked.state
          (if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state) =
        .ok root ∧
      -- Its block is that of the root that the state records for the start of that epoch.
      c = ⟨block root,
        (if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state).toNat⟩ ∧
      weights = fun index => balanceAt forked.state index.toNat}

/-- The votes that the block steps between the first and the last state cast.

The step lies on any run of steps from the first state to the last one.

So the set may hold votes of several runs, which only widens the voters that the theorem allows. -/
def runVotes (config : Config) (checks : SignatureChecks)
    (first last : ForkedBeaconState preset) : Set (ValidatorIndex × AttestationData) :=
  {vote | ∃ forked after, Relation.ReflTransGen (ChainStep config checks) first forked ∧
    Relation.ReflTransGen (ChainStep config checks) after last ∧
    -- A block casts a vote for each validator that the bits of one of its attestations show.
    --
    -- The committees are those of the state before the block.
    --
    -- The block accepts each of its attestations only when the signature checks accept it.
    --
    -- Reading such a vote as signed by its validator assumes the BLS checks.
    --
    -- It also assumes unforgeable aggregates.
    --
    -- So the voters of a link are validators whose attestations a block of some run applied.
    vote ∈ blockStepVotes config checks forked after}

/-- The active sets, the balances and the votes of a run meet the hypotheses of one of its steps.

The step lies on a run from the first state to the last one.

It must meet the bounds on the stake and the blocks.

The run must end before PQ: from PQ the active indices are the attesting set, and pruning drops
the records of an epoch once it is old, so the last state no longer reads that set. -/
theorem SlackStepHypotheses.of_activeSetAt
    {first forked after last : ForkedBeaconState preset} (beforePq : last.fork < .pq)
    (reach : Relation.ReflTransGen (ChainStep config checks) first forked)
    (step : ChainStep config checks forked after)
    (rest : Relation.ReflTransGen (ChainStep config checks) after last)
    (bounds : SlackStepBounds block forked after) :
    SlackStepHypotheses config checks (fun c => activeSetAt last.state c.epoch)
      (fun c => activeSetAt last.state (c.epoch + 1))
      (justifyingBalances config checks block first last) (runVotes config checks first last)
      block forked after := by
  -- The active set of an epoch is fixed from the step that justifies a checkpoint of it on.
  --
  -- So the last state gives the validator set that this step reads.
  have afterEarly : after.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest) beforePq
  have forkedEarly : forked.fork < .pq := Nat.lt_of_le_of_lt step.fork_le afterEarly
  have kept : ActiveKept (getCurrentEpoch forked.state) forked.state last.state :=
    ((step.activeKept_of_beforePq afterEarly).trans
      ((activeKept_of_chainSteps_of_beforePq rest beforePq).mono
        (activityFixedEpoch_mono step.currentEpoch_le))).mono
        (getCurrentEpoch_le_activityFixedEpoch _)
  refine ⟨bounds, fun vote member => ⟨forked, after, reach, rest, member⟩,
    fun moved boundary current root rootOk => ?_⟩
  have previous := getPreviousEpoch_toNat forked.state
  set epoch := if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state
    with epochEq
  have recent : epoch = getPreviousEpoch forked.state ∨ epoch = getCurrentEpoch forked.state := by
    cases current
    · exact .inl rfl
    · exact .inr rfl
  have below : epoch ≤ getCurrentEpoch forked.state := by
    rcases recent with same | same
    · rw [same, UInt64.le_iff_toNat_le, previous]
      omega
    · rw [same]
      exact UInt64.le_refl _
  have activeEq : activeSetAt last.state epoch.toNat =
      (getActiveValidatorIndices forked.state epoch).toFinset := by
    rw [activeSetAt_toNat, kept.getActiveValidatorIndices_eq below forkedEarly beforePq]
  refine ⟨activeEq, ⟨forked, after, reach, step, moved, boundary, rest, current, root, rootOk,
    rfl, rfl⟩, ?_⟩
  dsimp only
  -- For a checkpoint of the current epoch, the step reads no second set.
  --
  -- Its validators that exit at the next epoch then count as slack, which that step does not need.
  by_cases same : epoch = getCurrentEpoch forked.state
  · rw [activeEq, same]
    exact Finset.inter_subset_left
  -- The previous epoch is then below the current one, so its next epoch is the current one.
  --
  -- So the last state also gives the second set that the step reads.
  have previousEq : epoch = getPreviousEpoch forked.state := recent.resolve_right same
  have next : epoch.toNat + 1 = (getCurrentEpoch forked.state).toNat := by
    have ne := mt UInt64.toNat_inj.mp same
    rw [previousEq, previous] at ne ⊢
    omega
  rw [next, activeSetAt_toNat _ (getCurrentEpoch forked.state),
    kept.getActiveValidatorIndices_eq (UInt64.le_refl _) forkedEarly beforePq]
  exact Finset.inter_subset_right

/-- The active sets, the balances and the votes of a run meet the hypotheses of each of its steps.

Each step on any run from the first state to the last one must meet the bounds of a step.

The run must end before PQ, as for one step. -/
theorem SlackStepHypotheses.of_activeSetAt_of_chainSteps {first last : ForkedBeaconState preset}
    (beforePq : last.fork < .pq)
    (meets : ∀ forked after,
      Relation.ReflTransGen (ChainStep config checks) first forked →
      ChainStep config checks forked after →
      Relation.ReflTransGen (ChainStep config checks) after last →
      SlackStepBounds block forked after)
    (forked after : ForkedBeaconState preset)
    (reach : Relation.ReflTransGen (ChainStep config checks) first forked)
    (step : ChainStep config checks forked after)
    (rest : Relation.ReflTransGen (ChainStep config checks) after last) :
    SlackStepHypotheses config checks (fun c => activeSetAt last.state c.epoch)
      (fun c => activeSetAt last.state (c.epoch + 1))
      (justifyingBalances config checks block first last) (runVotes config checks first last)
      block forked after :=
  .of_activeSetAt beforePq reach step rest (meets forked after reach step rest)

/-- The roots ordered by the links of reached states meet the bounds of each step of a run.

Each step on any run from the first state to the last one must meet the bound on the stake. -/
theorem SlackStepBounds.of_toChainRoot {first last : ForkedBeaconState preset}
    (large : ∀ forked after,
      Relation.ReflTransGen (ChainStep config checks) first forked →
      ChainStep config checks forked after →
      Relation.ReflTransGen (ChainStep config checks) after last →
      after.state.slot ≠ forked.state.slot →
      (forked.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * stake (fun index => balanceAt forked.state index.toNat)
          (getActiveValidatorIndices forked.state (getCurrentEpoch forked.state)).toFinset)
    (forked after : ForkedBeaconState preset)
    (reach : Relation.ReflTransGen (ChainStep config checks) first forked)
    (step : ChainStep config checks forked after)
    (rest : Relation.ReflTransGen (ChainStep config checks) after last) :
    SlackStepBounds (toChainRoot config checks first) forked after :=
  ⟨large forked after reach step rest,
    fun _ member => Relation.ReflTransGen.single ⟨after, reach.tail step, member⟩⟩

/-- Along a run of steps of a chain from genesis, both justified checkpoints are slack-justified.

The sets of a checkpoint are the active sets of its epoch and the next one, in the last state.

Its weights are the effective balances of each state at the end of its epoch or the next one.

The votes are those that the block steps between genesis and the last state cast.

Each step on any run between them must meet the bounds on the stake and the blocks.

The genesis block of the model is the block of the zero root. -/
theorem slackJustifiedCheckpoints_activeSetAt_of_chainSteps
    -- An epoch must have at least one slot, and the buffer of roots must cover two epochs.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead must leave room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {state : BeaconState preset fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    {phase0 : fork = .phase0}
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state)
    {last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ last)
    -- The run ends before PQ, where the last state no longer reads the attesting sets of old
    -- epochs.
    (beforePq : last.fork < .pq)
    -- The order of the blocks is an assumption on the map from roots to blocks.
    (meets : ∀ forked after,
      Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ forked →
      ChainStep config checks forked after →
      Relation.ReflTransGen (ChainStep config checks) after last →
      SlackStepBounds block forked after) :
    SlackJustifiedCheckpoints (fun c => activeSetAt last.state c.epoch)
      (fun c => activeSetAt last.state (c.epoch + 1))
      (justifyingBalances config checks block ⟨fork, state⟩ last) (block (Vector.replicate 32 0))
      (ffgVotes block (runVotes config checks ⟨fork, state⟩ last)) block last.state :=
  -- The validator set of a checkpoint is the active set of its epoch in the last state.
  --
  -- Its second set is the active set of the next epoch in the last state.
  --
  -- Its weights are the effective balances of each state at the end of its epoch or the next one.
  --
  -- That state must record its root for its epoch.
  --
  -- The votes are those that the block steps between genesis and the last state cast.
  --
  -- Each vote comes from an attestation that a block of some run between them applied.
  --
  -- Each step then asks only the stake, the order of the blocks and the preset.
  slackJustifiedCheckpoints_of_chainSteps positive window apart computed steps
    (SlackStepHypotheses.of_activeSetAt_of_chainSteps beforePq meets)

/-- Along a run of steps of a chain from genesis, both justified checkpoints are slack-justified.

The blocks of the model are the roots, ordered by the links of the states that genesis reaches.

The sets are the active sets, the weights the effective balances, and the votes those of the run.

The genesis block of the model is the zero root. -/
theorem slackJustifiedCheckpoints_chainRoot_of_chainSteps
    -- An epoch must have at least one slot, and the buffer of roots must cover two epochs.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead must leave room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {state : BeaconState preset fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    {phase0 : fork = .phase0}
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state)
    {last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ last)
    -- The run ends before PQ, as above.
    (beforePq : last.fork < .pq)
    -- Each step on any run between genesis and the last state must meet the bound on the stake.
    (large : ∀ forked after,
      Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ forked →
      ChainStep config checks forked after →
      Relation.ReflTransGen (ChainStep config checks) after last →
      after.state.slot ≠ forked.state.slot →
      (forked.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * stake (fun index => balanceAt forked.state index.toNat)
          (getActiveValidatorIndices forked.state (getCurrentEpoch forked.state)).toFinset) :
    SlackJustifiedCheckpoints (fun c => activeSetAt last.state c.epoch)
      (fun c => activeSetAt last.state (c.epoch + 1))
      (justifyingBalances config checks (toChainRoot config checks ⟨fork, state⟩)
        ⟨fork, state⟩ last)
      (toChainRoot config checks ⟨fork, state⟩ (Vector.replicate 32 0))
      (ffgVotes (toChainRoot config checks ⟨fork, state⟩)
        (runVotes config checks ⟨fork, state⟩ last))
      (toChainRoot config checks ⟨fork, state⟩) last.state :=
  slackJustifiedCheckpoints_activeSetAt_of_chainSteps positive window apart computed steps beforePq
    -- Two roots are linked when a state that genesis reaches records them at consecutive slots.
    --
    -- The zero root is also linked to the root recorded at slot zero.
    --
    -- Then the order of the blocks holds by construction, and the step asks only the stake.
    (SlackStepBounds.of_toChainRoot large)

/-! ## The sets that the justifying steps read

From PQ the active indices are the attesting set, and pruning drops the records of an old epoch.

So the last state of a run no longer reads the set of an old checkpoint.

The sets below are instead those that the steps justifying a checkpoint read. -/

/-- A step of a run that may justify a checkpoint, read at its previous or current epoch.

It is a step of `justifyingBalances`: a slot that ends an epoch, on a run from the first state to
the last one, and the root that the state records for the epoch is that of the checkpoint. -/
def JustifyingAt (config : Config) (checks : SignatureChecks) (block : Root → β)
    (first last : ForkedBeaconState preset) (c : Models.Ffg.Checkpoint β)
    (forked : ForkedBeaconState preset) (current : Bool) : Prop :=
  ∃ after root, Relation.ReflTransGen (ChainStep config checks) first forked ∧
    ChainStep config checks forked after ∧ after.state.slot ≠ forked.state.slot ∧
    (forked.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 ∧
    Relation.ReflTransGen (ChainStep config checks) after last ∧
    getBlockRoot forked.state
        (if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state) =
      .ok root ∧
    c = ⟨block root,
      (if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state).toNat⟩

/-- Every validator index, as a finite set. -/
noncomputable def allValidatorIndices : Finset ValidatorIndex :=
  (Finset.range UInt64.size).image Nat.toUInt64

theorem mem_allValidatorIndices (index : ValidatorIndex) : index ∈ allValidatorIndices :=
  Finset.mem_image.mpr ⟨index.toNat, Finset.mem_range.mpr index.toNat_lt, by simp⟩

open Classical in
/-- The validator set of a checkpoint: the validators active at its epoch at a justifying step. -/
noncomputable def justifyingSet (config : Config) (checks : SignatureChecks) (block : Root → β)
    (first last : ForkedBeaconState preset) (c : Models.Ffg.Checkpoint β) :
    Finset ValidatorIndex :=
  allValidatorIndices.filter fun index => ∃ forked current,
    JustifyingAt config checks block first last c forked current ∧
      index ∈ getActiveValidatorIndices forked.state
        (if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state)

open Classical in
/-- The second set of a checkpoint: the validators active at the next epoch at each justifying
step. -/
noncomputable def justifyingNextSet (config : Config) (checks : SignatureChecks)
    (block : Root → β) (first last : ForkedBeaconState preset) (c : Models.Ffg.Checkpoint β) :
    Finset ValidatorIndex :=
  allValidatorIndices.filter fun index => ∀ forked current,
    JustifyingAt config checks block first last c forked current →
      index ∈ getActiveValidatorIndices forked.state
        ((if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state) + 1)

/-- The justifying steps of one checkpoint read one set at its epoch.

Before PQ that holds, by `JustifyingSetsAgree.of_beforePq`.

From PQ it is an assumption: two branches can justify one checkpoint from two states. -/
def JustifyingSetsAgree (config : Config) (checks : SignatureChecks) (block : Root → β)
    (first last : ForkedBeaconState preset) : Prop :=
  ∀ c one current₁ two current₂,
    JustifyingAt config checks block first last c one current₁ →
    JustifyingAt config checks block first last c two current₂ →
    (getActiveValidatorIndices one.state
        (if current₁ then getCurrentEpoch one.state else getPreviousEpoch one.state)).toFinset =
      (getActiveValidatorIndices two.state
        (if current₂ then getCurrentEpoch two.state else getPreviousEpoch two.state)).toFinset

omit [Preorder β] in
/-- Before PQ the justifying steps of a checkpoint read one set: that of the last state. -/
theorem JustifyingSetsAgree.of_beforePq {first last : ForkedBeaconState preset}
    (beforePq : last.fork < .pq) : JustifyingSetsAgree config checks block first last := by
  -- Each justifying step reads the set of the last state at the epoch of the checkpoint.
  have reads : ∀ c forked current,
      JustifyingAt config checks block first last c forked current →
      (getActiveValidatorIndices forked.state (if current then getCurrentEpoch forked.state
          else getPreviousEpoch forked.state)).toFinset = activeSetAt last.state c.epoch := by
    rintro c forked current ⟨after, root, -, step, -, -, rest, -, rfl⟩
    have afterEarly : after.fork < .pq :=
      Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest) beforePq
    have forkedEarly : forked.fork < .pq := Nat.lt_of_le_of_lt step.fork_le afterEarly
    have kept : ActiveKept (getCurrentEpoch forked.state) forked.state last.state :=
      ((step.activeKept_of_beforePq afterEarly).trans
        ((activeKept_of_chainSteps_of_beforePq rest beforePq).mono
          (activityFixedEpoch_mono step.currentEpoch_le))).mono
          (getCurrentEpoch_le_activityFixedEpoch _)
    have below : (if current then getCurrentEpoch forked.state
        else getPreviousEpoch forked.state) ≤ getCurrentEpoch forked.state := by
      have previous := getPreviousEpoch_toNat forked.state
      cases current
      · simp only [Bool.false_eq_true, ↓reduceIte, UInt64.le_iff_toNat_le, previous]
        omega
      · exact UInt64.le_refl _
    rw [activeSetAt_toNat, kept.getActiveValidatorIndices_eq below forkedEarly beforePq]
  intro c one current₁ two current₂ first' second'
  rw [reads c one current₁ first', reads c two current₂ second']

/-- The sets that the justifying steps read, the balances and the votes of a run meet the hypotheses
of one of its steps, at every fork.

The justifying steps of each checkpoint must read one set. -/
theorem SlackStepHypotheses.of_justifyingSet
    {first forked after last : ForkedBeaconState preset}
    (agree : JustifyingSetsAgree config checks block first last)
    (reach : Relation.ReflTransGen (ChainStep config checks) first forked)
    (step : ChainStep config checks forked after)
    (rest : Relation.ReflTransGen (ChainStep config checks) after last)
    (bounds : SlackStepBounds block forked after) :
    SlackStepHypotheses config checks (justifyingSet config checks block first last)
      (justifyingNextSet config checks block first last)
      (justifyingBalances config checks block first last) (runVotes config checks first last)
      block forked after := by
  refine ⟨bounds, fun vote member => ⟨forked, after, reach, rest, member⟩,
    fun moved boundary current root rootOk => ?_⟩
  set epoch := if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state
    with epochEq
  have here : JustifyingAt config checks block first last ⟨block root, epoch.toNat⟩ forked
      current := ⟨after, root, reach, step, moved, boundary, rest, rootOk, rfl⟩
  -- The validator set of the checkpoint is the set that this step reads.
  have setEq : justifyingSet config checks block first last ⟨block root, epoch.toNat⟩ =
      (getActiveValidatorIndices forked.state epoch).toFinset := by
    ext index
    simp only [justifyingSet, Finset.mem_filter, mem_allValidatorIndices, true_and,
      List.mem_toFinset]
    constructor
    · rintro ⟨other, current', there, member⟩
      have same := agree _ other current' forked current there here
      rw [← List.mem_toFinset, ← same, List.mem_toFinset]
      exact member
    · intro member
      exact ⟨forked, current, here, member⟩
  refine ⟨setEq, ⟨forked, after, reach, step, moved, boundary, rest, current, root, rootOk,
    rfl, rfl⟩, ?_⟩
  -- For a checkpoint of the current epoch the validator set already lies in the current epoch.
  by_cases same : epoch = getCurrentEpoch forked.state
  · rw [setEq, ← same]
    exact Finset.inter_subset_left
  -- For the previous epoch, the second set holds what this step reads at the next epoch.
  have previous := getPreviousEpoch_toNat forked.state
  have next : epoch + 1 = getCurrentEpoch forked.state := by
    have earlier : epoch = getPreviousEpoch forked.state := by
      cases current
      · rfl
      · exact absurd rfl same
    have ne := mt UInt64.toNat_inj.mp same
    apply UInt64.toNat_inj.mp
    rw [earlier, previous] at ne
    rw [earlier, UInt64.toNat_add, UInt64.toNat_one, previous]
    have := (getCurrentEpoch forked.state).toNat_lt
    omega
  intro index member
  have second := (Finset.mem_inter.mp member).2
  simp only [justifyingNextSet, Finset.mem_filter, mem_allValidatorIndices, true_and]
    at second
  have := second forked current here
  rw [← epochEq, next] at this
  exact List.mem_toFinset.mpr this

/-- Along a run of steps of a chain from genesis, both justified checkpoints are slack-justified,
at every fork.

The validator sets are those that the justifying steps read, which must agree for each checkpoint.

The weights and the votes are those of `slackJustifiedCheckpoints_activeSetAt_of_chainSteps`. -/
theorem slackJustifiedCheckpoints_justifyingSet_of_chainSteps
    -- An epoch must have at least one slot, and the buffer of roots must cover two epochs.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead must leave room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {state : BeaconState preset fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    {phase0 : fork = .phase0}
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state)
    {last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ last)
    -- The justifying steps of each checkpoint read one set.
    (agree : JustifyingSetsAgree config checks block ⟨fork, state⟩ last)
    -- The order of the blocks is an assumption on the map from roots to blocks.
    (meets : ∀ forked after,
      Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ forked →
      ChainStep config checks forked after →
      Relation.ReflTransGen (ChainStep config checks) after last →
      SlackStepBounds block forked after) :
    SlackJustifiedCheckpoints (justifyingSet config checks block ⟨fork, state⟩ last)
      (justifyingNextSet config checks block ⟨fork, state⟩ last)
      (justifyingBalances config checks block ⟨fork, state⟩ last) (block (Vector.replicate 32 0))
      (ffgVotes block (runVotes config checks ⟨fork, state⟩ last)) block last.state :=
  slackJustifiedCheckpoints_of_chainSteps positive window apart computed steps
    fun forked after reach step rest =>
      .of_justifyingSet agree reach step rest (meets forked after reach step rest)

end EthLib.Consensus
