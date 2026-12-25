module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.FfgSlackChain
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.OnForkSchedule
import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.RunKept
import EthLib.Consensus.Proofs.Transition.Genesis
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.Slot
import EthLib.Consensus.Proofs.UpgradeAttestingSets
import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
import EthLib.Consensus.Proofs.Transition.ActiveKeptPq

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
      c =
        { block := block root
          epoch := (if current then getCurrentEpoch forked.state
            else getPreviousEpoch forked.state).toNat } ∧
      weights = fun index => balanceAt forked.state index.toNat}

omit [Preorder β] in
/-- Each weight of a checkpoint is the effective balances of a state on the chain. -/
theorem exists_state_of_mem_justifyingBalances {block : Root → β}
    {first last : ForkedBeaconState preset} {c : Models.Ffg.Checkpoint β}
    {weights : ValidatorIndex → ℕ}
    -- The map `weights` is a justifying balance of `c` on runs from `first` to `last`.
    (member : weights ∈ justifyingBalances config checks block first last c) :
    -- Steps of the chain take `first` to some state `forked`.
    ∃ forked after, Relation.ReflTransGen (ChainStep config checks) first forked ∧
      -- One step of the chain takes `forked` to `after`.
      ChainStep config checks forked after ∧
      -- That step changes the slot.
      after.state.slot ≠ forked.state.slot ∧
      -- Steps of the chain take `after` to `last`.
      Relation.ReflTransGen (ChainStep config checks) after last ∧
      -- The slot of `forked` is the last of an epoch.
      (forked.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 ∧
      -- The weights are the effective balances of `forked`.
      weights = (fun i => balanceAt forked.state i.toNat) ∧
      -- Some epoch `epoch` witnesses the epoch of the checkpoint.
      ∃ epoch : Epoch,
        -- That epoch is the current epoch of `forked`.
        (epoch = getCurrentEpoch forked.state ∨
          -- Or that epoch is the previous epoch of `forked`.
          epoch = getPreviousEpoch forked.state) ∧
        -- The checkpoint has that epoch.
        c.epoch = epoch.toNat := by
  obtain ⟨forked, after, toForked, step, moves, ends, toLast, current, root, -, rfl, rfl⟩ :=
    member
  exact ⟨forked, after, toForked, step, moves, toLast, ends, rfl,
    if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state,
    by cases current <;> simp, rfl⟩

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

/-- A run keeps activity up to an epoch it reads, from its first state to its last.

The epoch is below the first epoch of Izar, whose upgrade lowers exits only to that epoch.

Or the run does not cross into Izar. -/
private theorem activeKept_read {one two : ForkedBeaconState preset}
    (ordered : Relation.ReflTransGen (ChainStep config checks) one two) {read : Epoch}
    (le : read ≤ activityFixedEpoch one.state)
    (within : read < config.IZAR_FORK_EPOCH ∨ IzarUncrossed one.fork two.fork) :
    ActiveKept read one.state two.state := by
  rcases within with early | crossing
  · have kept := activeKept_of_chainSteps ordered
    exact fun epoch below position =>
      kept.eq_of_lt (UInt64.le_trans below le) (UInt64.lt_of_le_of_lt below early) position
  · rcases crossing with before | late
    · exact (activeKept_of_chainSteps_of_beforePq ordered before).mono le
    · exact (activeKept_of_chainSteps_of_pq ordered late).mono le

/-- Two branches from one state read one active set at each epoch that activity fixes there.

The bound is the current epoch of the shared state plus `MAX_SEED_LOOKAHEAD`, capped at `2^64 - 1`.

Each branch is a run of steps of a chain from the shared state.

Both branches end before PQ, where the active set is no longer read from the registry.

The epoch is below the Izar fork epoch, or neither branch crosses into Izar. -/
theorem activeSetAt_eq_of_chainSteps {shared left right : ForkedBeaconState preset}
    -- Chain steps lead from `shared` to `left`, and others from `shared` to `right`.
    (toLeft : Relation.ReflTransGen (ChainStep config checks) shared left)
    (toRight : Relation.ReflTransGen (ChainStep config checks) shared right) {epoch : Epoch}
    -- The epoch is at most the fixed epoch of `shared`.
    (fixed : epoch ≤ activityFixedEpoch shared.state)
    -- Both branches end before PQ.
    (leftEarly : left.fork < .pq) (rightEarly : right.fork < .pq)
    -- The epoch is before the Izar fork epoch, or neither branch crosses into Izar.
    (within : epoch < config.IZAR_FORK_EPOCH ∨
      IzarUncrossed shared.fork left.fork ∧ IzarUncrossed shared.fork right.fork) :
    -- The two branches have the same active set in that epoch.
    activeSetAt left.state epoch.toNat = activeSetAt right.state epoch.toNat := by
  have sharedEarly : shared.fork < .pq :=
    Nat.lt_of_le_of_lt (fork_le_of_chainSteps toLeft) leftEarly
  -- Each run keeps the activity of the shared state up to the epoch.
  rw [activeSetAt_toNat, activeSetAt_toNat,
    (activeKept_read toLeft fixed (within.imp_right And.left)).getActiveValidatorIndices_eq
      (UInt64.le_refl _) sharedEarly leftEarly,
    (activeKept_read toRight fixed (within.imp_right And.right)).getActiveValidatorIndices_eq
      (UInt64.le_refl _) sharedEarly rightEarly]

/-- The active sets, balances and votes of a run meet the hypotheses of one of its steps. -/
theorem SlackStepHypotheses.of_activeSetAt
    {first forked after last : ForkedBeaconState preset}
    -- The run ends before PQ: from PQ a later ring write can overwrite the checkpoint's set.
    (beforePq : last.fork < .pq)
    -- The step reads an epoch below the Izar fork epoch, or no later step crosses into Izar.
    --
    -- The upgrade to Izar lowers exits only to its own epoch, which is that epoch or later.
    (side : getCurrentEpoch forked.state < config.IZAR_FORK_EPOCH ∨
      IzarUncrossed forked.fork last.fork)
    -- Steps of the chain take `first` to `forked`.
    (reach : Relation.ReflTransGen (ChainStep config checks) first forked)
    -- One step of the chain takes `forked` to `after`.
    (step : ChainStep config checks forked after)
    -- Steps of the chain take `after` to `last`.
    (rest : Relation.ReflTransGen (ChainStep config checks) after last)
    -- The step meets the bounds on the stake and the blocks.
    (bounds : SlackStepBounds block forked after) :
    -- The step meets the hypotheses with the active sets that `last` reads.
    SlackStepHypotheses config checks (fun c => activeSetAt last.state c.epoch)
      (fun c => activeSetAt last.state (c.epoch + 1))
      -- The weights are the justifying balances, and the votes are those of the run.
      (justifyingBalances config checks block first last) (runVotes config checks first last)
      block forked after := by
  -- The active set of an epoch is fixed from the step that justifies a checkpoint of it on.
  --
  -- So the last state gives the validator set that this step reads.
  have afterEarly : after.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest) beforePq
  have forkedEarly : forked.fork < .pq := Nat.lt_of_le_of_lt step.fork_le afterEarly
  have kept : ActiveKept (getCurrentEpoch forked.state) forked.state last.state :=
    activeKept_read (.head step rest) (getCurrentEpoch_le_activityFixedEpoch _) side
  refine ⟨bounds, fun vote member => ⟨forked, after, reach, rest, member⟩,
    fun moved boundary current _ root rootOk => ?_⟩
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
      (justificationVoters forked.state epoch).toFinset := by
    simp only [justificationVoters,
      (show ¬ .pq ≤ forked.fork from Nat.not_le_of_lt forkedEarly), ↓reduceDIte]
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
  simp only [justificationVoters,
    (show ¬ .pq ≤ forked.fork from Nat.not_le_of_lt forkedEarly), ↓reduceDIte]
  exact Finset.inter_subset_right

/-- The active sets, balances and votes of a run meet the hypotheses of each of its steps. -/
theorem SlackStepHypotheses.of_activeSetAt_of_chainSteps {first last : ForkedBeaconState preset}
    -- The run ends before PQ, and it does not cross into Izar.
    (beforePq : last.fork < .pq) (within : IzarUncrossed first.fork last.fork)
    -- Each step on a run from `first` to `last` meets the bounds of a step.
    (meets : ∀ forked after,
      Relation.ReflTransGen (ChainStep config checks) first forked →
      ChainStep config checks forked after →
      Relation.ReflTransGen (ChainStep config checks) after last →
      SlackStepBounds block forked after)
    -- Two states `forked` and `after`.
    (forked after : ForkedBeaconState preset)
    -- Steps of the chain take `first` to `forked`.
    (reach : Relation.ReflTransGen (ChainStep config checks) first forked)
    -- One step of the chain takes `forked` to `after`.
    (step : ChainStep config checks forked after)
    -- Steps of the chain take `after` to `last`.
    (rest : Relation.ReflTransGen (ChainStep config checks) after last) :
    -- The step meets the hypotheses with the active sets that `last` reads.
    SlackStepHypotheses config checks (fun c => activeSetAt last.state c.epoch)
      (fun c => activeSetAt last.state (c.epoch + 1))
      -- The weights are the justifying balances, and the votes are those of the run.
      (justifyingBalances config checks block first last) (runVotes config checks first last)
      block forked after :=
  .of_activeSetAt beforePq (.inr (within.suffix (fork_le_of_chainSteps reach))) reach step rest
    (meets forked after reach step rest)

/-- A run that starts on the schedule reads, at each state before Izar, an epoch before Izar.

The forks must start in order. -/
theorem izarSide_of_onSchedule (ordered : config.ForkEpochsOrdered)
    {first forked last : ForkedBeaconState preset} (on : OnForkSchedule config first)
    (reach : Relation.ReflTransGen (ChainStep config checks) first forked) :
    getCurrentEpoch forked.state < config.IZAR_FORK_EPOCH ∨
      IzarUncrossed forked.fork last.fork := by
  have scheduled : OnForkSchedule config forked := by
    induction reach with
    | refl => exact on
    | tail _ step ih =>
      cases step with
      | slot ok => exact advanceSlotAcross_onForkSchedule ordered ih ok
      | block engine signed _ ok =>
        unfold OnForkSchedule at ih ⊢
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
        rw [(frame_processBlock blockRun.processedOk).slot]
        exact ih
  by_cases izar : .izar ≤ forked.fork
  · exact .inr (.inr izar)
  · refine .inl (UInt64.not_le.mp fun late => izar ?_)
    unfold OnForkSchedule at scheduled
    rw [scheduled]
    exact (Config.izar_le_forkAtEpoch_iff ordered _).mpr late

/-- The active sets, the balances and the votes of a run meet the hypotheses of each of its steps.

Each step on any run from the first state to the last one must meet the bounds of a step.

The run must end before PQ and start on the schedule, with the forks starting in order.

It may cross into Izar: each state before Izar then reads an epoch before the Izar fork epoch. -/
theorem SlackStepHypotheses.of_activeSetAt_of_chainSteps_onSchedule
    -- The forks start in order.
    {first last : ForkedBeaconState preset} (ordered : config.ForkEpochsOrdered)
    -- The first state is on the fork schedule, and the last state is before PQ.
    (on : OnForkSchedule config first) (beforePq : last.fork < .pq)
    -- Each step on a run from `first` to `last` meets the bounds of a step.
    (meets : ∀ forked after,
      Relation.ReflTransGen (ChainStep config checks) first forked →
      ChainStep config checks forked after →
      Relation.ReflTransGen (ChainStep config checks) after last →
      SlackStepBounds block forked after)
    -- Take two states, `forked` and `after`.
    (forked after : ForkedBeaconState preset)
    -- The step from `forked` to `after` lies on a run from `first` to `last`.
    (reach : Relation.ReflTransGen (ChainStep config checks) first forked)
    (step : ChainStep config checks forked after)
    (rest : Relation.ReflTransGen (ChainStep config checks) after last) :
    -- The step meets its hypotheses, where the sets are the active sets of the last state.
    SlackStepHypotheses config checks (fun c => activeSetAt last.state c.epoch)
      -- The next set of an epoch is the active set of the epoch after it.
      (fun c => activeSetAt last.state (c.epoch + 1))
      -- The weights are those of the states that may justify, and the votes are those of the runs.
      (justifyingBalances config checks block first last) (runVotes config checks first last)
      block forked after :=
  .of_activeSetAt beforePq (izarSide_of_onSchedule ordered on reach) reach step rest
    (meets forked after reach step rest)

/-- The roots ordered by the links of reached states meet the bounds of each step of a run. -/
theorem SlackStepBounds.of_toChainRoot {first last : ForkedBeaconState preset}
    -- Take a step from `forked` to `after` on a run from `first` to `last`.
    (large : ∀ forked after,
      Relation.ReflTransGen (ChainStep config checks) first forked →
      ChainStep config checks forked after →
      Relation.ReflTransGen (ChainStep config checks) after last →
      -- Suppose the step changes the slot.
      after.state.slot ≠ forked.state.slot →
      -- Suppose the slot of `forked` is the last of an epoch.
      (forked.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 →
      -- Then three increments are less than twice the current voter stake of `forked`.
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * stake (fun index => balanceAt forked.state index.toNat)
          (justificationVoters forked.state (getCurrentEpoch forked.state)).toFinset)
    -- Two states `forked` and `after`.
    (forked after : ForkedBeaconState preset)
    -- Steps of the chain take `first` to `forked`.
    (reach : Relation.ReflTransGen (ChainStep config checks) first forked)
    -- One step of the chain takes `forked` to `after`.
    (step : ChainStep config checks forked after)
    -- Steps of the chain take `after` to `last`.
    (rest : Relation.ReflTransGen (ChainStep config checks) after last) :
    -- The step meets the bounds, with the roots of the chains from `first` as blocks.
    SlackStepBounds (toChainRoot config checks first) forked after :=
  ⟨large forked after reach step rest,
    fun _ member => Relation.ReflTransGen.single ⟨after, reach.tail step, member⟩⟩

/-- Along a run of steps of a chain from genesis, both justified checkpoints are slack-justified. -/
theorem slackJustifiedCheckpoints_activeSetAt_of_chainSteps
    -- An epoch must have at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of roots must cover two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead must leave room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {state : BeaconState preset fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The genesis fork is Phase 0.
    {phase0 : fork = .phase0}
    -- Genesis from the Eth1 block hash, its timestamp and the deposits gives `state`.
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state)
    {last : ForkedBeaconState preset}
    -- Steps of the chain take the genesis state to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ last)
    -- The run ends before Izar.
    --
    -- From PQ the last state no longer reads the attesting sets of old epochs.
    --
    -- The upgrade to Izar lowers exits, which changes the active sets of later epochs.
    (beforePq : last.fork < .izar)
    -- Each step on any run from genesis to the last state must meet the bounds on stake and blocks.
    (meets : ∀ forked after,
      Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ forked →
      ChainStep config checks forked after →
      Relation.ReflTransGen (ChainStep config checks) after last →
      -- The step meets the bounds on the stake and the order of the blocks of the model.
      SlackStepBounds block forked after) :
    -- Both justified checkpoints are slack-justified, with the active set of an epoch in `last`.
    SlackJustifiedCheckpoints (fun c => activeSetAt last.state c.epoch)
      -- The second set of a checkpoint is the active set of the next epoch, in the last state.
      (fun c => activeSetAt last.state (c.epoch + 1))
      -- The weights of a checkpoint are effective balances at the end of its epoch or the next.
      (justifyingBalances config checks block ⟨fork, state⟩ last)
      -- The genesis block of the model is the block of the zero root.
      (block (Vector.replicate 32 0))
      -- The votes are those that the block steps between genesis and the last state cast.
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
    (SlackStepHypotheses.of_activeSetAt_of_chainSteps (Nat.lt_trans beforePq (by decide))
      (.inl beforePq) meets)

/-- Along a run of steps of a chain from genesis, both justified checkpoints are slack-justified. -/
theorem slackJustifiedCheckpoints_chainRoot_of_chainSteps
    -- An epoch must have at least one slot.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- The buffer of roots must cover two epochs.
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead must leave room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {fork : Fork} {state : BeaconState preset fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit}
    -- The genesis fork is Phase 0.
    {phase0 : fork = .phase0}
    -- Genesis from the Eth1 block hash, its timestamp and the deposits gives `state`.
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state)
    {last : ForkedBeaconState preset}
    -- Steps of the chain take the genesis state to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ last)
    -- The run ends before Izar, as above.
    (beforePq : last.fork < .izar)
    -- Each step on any run between genesis and the last state must meet the bound on the stake.
    (large : ∀ forked after,
      Relation.ReflTransGen (ChainStep config checks) ⟨fork, state⟩ forked →
      ChainStep config checks forked after →
      Relation.ReflTransGen (ChainStep config checks) after last →
      after.state.slot ≠ forked.state.slot →
      (forked.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 →
      3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 * stake (fun index => balanceAt forked.state index.toNat)
          (justificationVoters forked.state (getCurrentEpoch forked.state)).toFinset) :
    -- Both justified checkpoints are slack-justified, with the active set of an epoch in `last`.
    SlackJustifiedCheckpoints (fun c => activeSetAt last.state c.epoch)
      -- The second set of a checkpoint is the active set of the next epoch, in the last state.
      (fun c => activeSetAt last.state (c.epoch + 1))
      -- The weights of a checkpoint are effective balances at the end of its epoch or the next.
      (justifyingBalances config checks (toChainRoot config checks ⟨fork, state⟩)
        ⟨fork, state⟩ last)
      -- The genesis block of the model is the zero root.
      (toChainRoot config checks ⟨fork, state⟩ (Vector.replicate 32 0))
      -- The votes are those that the block steps between genesis and the last state cast.
      (ffgVotes (toChainRoot config checks ⟨fork, state⟩)
        (runVotes config checks ⟨fork, state⟩ last))
      -- The blocks are the roots, ordered by the links of the states that genesis reaches.
      (toChainRoot config checks ⟨fork, state⟩) last.state :=
  slackJustifiedCheckpoints_activeSetAt_of_chainSteps positive window apart computed steps beforePq
    -- Two roots are linked when a state that genesis reaches records them at consecutive slots.
    --
    -- The zero root is also linked to the root recorded at slot zero.
    --
    -- Then the order of the blocks holds by construction, and the step asks only the stake.
    (SlackStepBounds.of_toChainRoot large)

/-! ## The sets that the justifying steps read

From PQ the active indices are the attesting set, and a later epoch can overwrite its ring slot.

So the last state of a run no longer reads the set of an old checkpoint.

The sets below are instead those that the steps justifying a checkpoint read. -/

/-- A step of a run that may justify a checkpoint, read at its previous or current epoch.

It is a step of `justifyingBalances` at which the state records the checkpoint's root for the epoch.

Such a step is a slot that ends an epoch, on a run from the first state to the last one. -/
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
      index ∈ justificationVoters forked.state
        (if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state)

open Classical in
/-- The second set of a checkpoint.

Those are the validators active at the next epoch at each justifying step. -/
noncomputable def justifyingNextSet (config : Config) (checks : SignatureChecks)
    (block : Root → β) (first last : ForkedBeaconState preset) (c : Models.Ffg.Checkpoint β) :
    Finset ValidatorIndex :=
  allValidatorIndices.filter fun index => ∀ forked current,
    JustifyingAt config checks block first last c forked current →
      index ∈ justificationVoters forked.state
        ((if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state) + 1)

/-- The justifying steps of one checkpoint read one set at its epoch.

Before PQ that holds, by `JustifyingSetsAgree.of_beforePq`.

From PQ it is an assumption: two branches can justify one checkpoint from two states. -/
def JustifyingSetsAgree (config : Config) (checks : SignatureChecks) (block : Root → β)
    (first last : ForkedBeaconState preset) : Prop :=
  ∀ c one current₁ two current₂,
    JustifyingAt config checks block first last c one current₁ →
    JustifyingAt config checks block first last c two current₂ →
    (justificationVoters one.state
        (if current₁ then getCurrentEpoch one.state else getPreviousEpoch one.state)).toFinset =
      (justificationVoters two.state
        (if current₂ then getCurrentEpoch two.state else getPreviousEpoch two.state)).toFinset

omit [Preorder β] in
/-- Before PQ the justifying steps of a checkpoint read one set: that of the last state. -/
theorem JustifyingSetsAgree.of_beforePq {first last : ForkedBeaconState preset}
    (beforePq : last.fork < .pq) (within : IzarUncrossed first.fork last.fork) :
    JustifyingSetsAgree config checks block first last := by
  -- Each justifying step reads the set of the last state at the epoch of the checkpoint.
  have reads : ∀ c forked current,
      JustifyingAt config checks block first last c forked current →
      (justificationVoters forked.state (if current then getCurrentEpoch forked.state
          else getPreviousEpoch forked.state)).toFinset = activeSetAt last.state c.epoch := by
    rintro c forked current ⟨after, root, reach, step, -, -, rest, -, rfl⟩
    have afterEarly : after.fork < .pq :=
      Nat.lt_of_le_of_lt (fork_le_of_chainSteps rest) beforePq
    have forkedEarly : forked.fork < .pq := Nat.lt_of_le_of_lt step.fork_le afterEarly
    have kept : ActiveKept (getCurrentEpoch forked.state) forked.state last.state :=
      activeKept_read (.head step rest) (getCurrentEpoch_le_activityFixedEpoch _)
        (.inr (within.suffix (fork_le_of_chainSteps reach)))
    have below : (if current then getCurrentEpoch forked.state
        else getPreviousEpoch forked.state) ≤ getCurrentEpoch forked.state := by
      have previous := getPreviousEpoch_toNat forked.state
      cases current
      · simp only [Bool.false_eq_true, ↓reduceIte, UInt64.le_iff_toNat_le, previous]
        omega
      · exact UInt64.le_refl _
    simp only [justificationVoters,
      (show ¬ .pq ≤ forked.fork from Nat.not_le_of_lt forkedEarly), ↓reduceDIte]
    rw [activeSetAt_toNat, kept.getActiveValidatorIndices_eq below forkedEarly beforePq]
  intro c one current₁ two current₂ first' second'
  rw [reads c one current₁ first', reads c two current₂ second']

/-! ## One run

`JustifyingSetsAgree` reads every path of chain steps from the first state to the last one.

One run orders its own steps.

The model supplies no ordering or root-binding evidence across different paths.

The run-indexed form reads only the steps of one run. -/

/-- A step of the run `tail` that may justify a checkpoint, read at its previous or current epoch.

It is `JustifyingAt`, restricted to the steps of one run. -/
def JustifyingAtOn (block : Root → β) {first last : ForkedBeaconState preset}
    (tail : Run config checks first last) (c : Models.Ffg.Checkpoint β)
    (forked : ForkedBeaconState preset) (current : Bool) : Prop :=
  ∃ (after : ForkedBeaconState preset) (step : Step config checks forked after) (root : Root),
    tail.Contains step ∧ after.state.slot ≠ forked.state.slot ∧
    (forked.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 ∧
    getBlockRoot forked.state
        (if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state) =
      .ok root ∧
    c = ⟨block root,
      (if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state).toNat⟩

/-- The justifying steps of one run read one set at the epoch of each checkpoint. -/
def JustifyingSetsAgreeOn (block : Root → β) {first last : ForkedBeaconState preset}
    (tail : Run config checks first last) : Prop :=
  ∀ c one current₁ two current₂,
    JustifyingAtOn block tail c one current₁ → JustifyingAtOn block tail c two current₂ →
    (justificationVoters one.state
        (if current₁ then getCurrentEpoch one.state else getPreviousEpoch one.state)).toFinset =
      (justificationVoters two.state
        (if current₂ then getCurrentEpoch two.state else getPreviousEpoch two.state)).toFinset

omit [Preorder β] in
/-- A justifying step of a run is a justifying step of its chain. -/
theorem JustifyingAtOn.justifyingAt {block : Root → β} {first last : ForkedBeaconState preset}
    {tail : Run config checks first last} {c : Models.Ffg.Checkpoint β}
    {forked : ForkedBeaconState preset} {current : Bool}
    (on : JustifyingAtOn block tail c forked current) :
    JustifyingAt config checks block first last c forked current := by
  obtain ⟨after, step, root, member, moved, boundary, rootOk, rfl⟩ := on
  obtain ⟨pre, post, -⟩ := tail.contains_split step member
  exact ⟨after, root, pre.chainSteps, step.chainStep, moved, boundary, post.chainSteps, rootOk,
    rfl⟩

/-- The input of a step of a run reaches the end of the run. -/
private theorem Run.contains_reach {first last u v : ForkedBeaconState preset}
    {tail : Run config checks first last} {step : Step config checks u v}
    (member : tail.Contains step) : Relation.ReflTransGen (ChainStep config checks) u last := by
  obtain ⟨-, post, -⟩ := tail.contains_split step member
  exact ((Run.nil.snoc step).append post).chainSteps

/-- The start of a run reaches the input of each of its steps. -/
private theorem Run.contains_from {first last u v : ForkedBeaconState preset}
    {tail : Run config checks first last} {step : Step config checks u v}
    (member : tail.Contains step) : Relation.ReflTransGen (ChainStep config checks) first u := by
  obtain ⟨pre, -, -⟩ := tail.contains_split step member
  exact pre.chainSteps

/-- The inputs of two steps of one run are ordered. -/
private theorem Run.contains_ordered {first : ForkedBeaconState preset} :
    ∀ {last u₁ v₁ u₂ v₂ : ForkedBeaconState preset} {tail : Run config checks first last}
      {one : Step config checks u₁ v₁} {two : Step config checks u₂ v₂},
      tail.Contains one → tail.Contains two →
      Relation.ReflTransGen (ChainStep config checks) u₁ u₂ ∨
        Relation.ReflTransGen (ChainStep config checks) u₂ u₁
  | _, _, _, _, _, _, _, _, .last _ _, .last _ _ => .inl .refl
  | _, _, _, _, _, _, _, _, .last _ _, .earlier member _ => .inr (Run.contains_reach member)
  | _, _, _, _, _, _, _, _, .earlier member _, .last _ _ => .inl (Run.contains_reach member)
  | _, _, _, _, _, _, _, _, .earlier one' _, .earlier two' _ => Run.contains_ordered one' two'

/-- A successful non-genesis PQ boundary reads the previous attesting set before updating it. -/
private theorem previousHeld_of_boundary {s : BeaconState preset .pq} {after}
    (step : Step config checks ⟨.pq, s⟩ after) (moves : after.state.slot ≠ s.slot)
    (ends : (s.slot + 1) % preset.SLOTS_PER_EPOCH = 0) (later : getCurrentEpoch s ≠ GENESIS_EPOCH) :
    ∃ set, getAttestingSet s (by decide) (getPreviousEpoch s) = .ok set := by
  obtain ⟨fork, t⟩ := after
  have pq : Base.Fork.pq ≤ fork := step.chainStep.fork_le
  obtain rfl : fork = .pq := by cases fork <;> first | rfl | exact absurd pq (by decide)
  rcases step.chainStep.slot_or_block with slot | ⟨_, _, block⟩
  · obtain ⟨run, rfl⟩ := advanceSlot_steps slot
    obtain ⟨_, cached⟩ := processSlot_ok run.cachedOk
    have next : run.next = s.slot + 1 := by
      apply UInt64.toNat_inj.mp
      have := run.next.toNat_lt_size
      have sum := run.next_toNat
      rw [run.next_toNat, UInt64.toNat_add, UInt64.toNat_one]
      simp only [UInt64.size] at *
      omega
    have crossed := run.epochedOk
    rw [next, processEpochIfLastSlot_of_boundary ends] at crossed
    obtain ⟨before, scored, head, updated, -⟩ := processEpoch_cut .inactivity crossed
    have sets : SetsKept run.cached before := head.transport SetsKept SetsKept.refl
      (fun a b => a.trans b) fun k member _ _ ok => setsKept_epochStage (fun eq => by
        subst eq; exact absurd member (by decide)) ok
    have slotEq := (stepKeeps_epochTrace (show Base.Fork.altair ≤ .pq by decide) head).2.1
    have current : getCurrentEpoch before = getCurrentEpoch s := by
      simp [getCurrentEpoch, slotEq, cached]
    have prev : getPreviousEpoch before = getPreviousEpoch s := by simp [getPreviousEpoch, current]
    have edge := EpochStage.action_cases.mp updated
    simp only [EpochStage.Edge, show Base.Fork.altair ≤ .pq by decide, ↓reduceDIte,
      processInactivityUpdates, current, later, ↓reduceIte] at edge
    obtain ⟨_, eligible, -⟩ := bind_ok_iff.mp edge
    unfold getEligibleValidatorIndices at eligible
    obtain ⟨_, active, -⟩ := bind_ok_iff.mp eligible
    cases read : getAttestingSet before (by decide) (getPreviousEpoch s) with
    | error err =>
      simp [liftAccessor, Except.mapError, getActiveValidatorIndicesChecked, prev, read, bind,
        Except.bind] at active
    | ok set => exact ⟨set, by rw [sets.getAttestingSet_eq, cached] at read; exact read⟩
  · exact (moves (processBlock_slot block)).elim

/-- A successful read of an old epoch after a slot must already have returned that set before it.
An epoch update can only write a later tag. -/
private theorem read_before_slot {s t : BeaconState preset .pq} {e : Epoch} {set}
    (slot : advanceSlot config checks s = .ok t) (old : e ≤ getCurrentEpoch s)
    (read : getAttestingSet t (by decide) e = .ok set) :
    getAttestingSet s (by decide) e = .ok set := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps slot
  obtain ⟨_, cached⟩ := processSlot_ok run.cachedOk
  change getAttestingSet run.epoched _ e = _ at read
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨_, crossed⟩ | ⟨_, unchanged⟩
  · obtain ⟨w, written, tag, -, reads⟩ := processEpoch_getAttestingSet_exact (by decide) crossed
    by_cases collision : e % preset.ATTESTING_SET_EPOCHS = w % preset.ATTESTING_SET_EPOCHS
    · have lt := UInt64.le_iff_toNat_le.mp old
      have ne : e ≠ w := by
        intro eq
        subst e
        rw [cached] at tag
        change _ = (getCurrentEpoch s).toNat + _ + 1 at tag
        omega
      rw [(reads e).2 collision, ite_eq_right ne] at read; contradiction
    · rw [(reads e).1 collision, cached] at read; exact read
  · rw [unchanged, cached] at read; exact read

private theorem read_before_chain {s t : BeaconState preset .pq} {e : Epoch} {set}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨.pq, s⟩ ⟨.pq, t⟩)
    (old : e ≤ getCurrentEpoch s) (read : getAttestingSet t (by decide) e = .ok set) :
    getAttestingSet s (by decide) e = .ok set := by
  generalize last : (⟨.pq, t⟩ : ForkedBeaconState preset) = y at steps
  induction steps generalizing t with
  | refl => cases last; exact read
  | tail rest step ih =>
    subst last
    obtain ⟨m, rfl⟩ := fork_eq_of_chainSteps rest step
    apply ih (t := m) _ rfl
    rcases step.slot_or_block with slot | ⟨_, _, block⟩
    · exact read_before_slot slot (UInt64.le_trans old (currentEpoch_le_of_chainSteps rest)) read
    · rwa [getAttestingSet_processBlock (by decide) block] at read

/-- Steps of a chain between two states of one fork are a run step. -/
private theorem runKept_of_chainSteps {fork : Fork} {s t : BeaconState preset fork}
    (steps : Relation.ReflTransGen (ChainStep config checks) ⟨fork, s⟩ ⟨fork, t⟩) :
    RunKept s t := by
  generalize last : (⟨fork, t⟩ : ForkedBeaconState preset) = y at steps
  induction steps generalizing t with
  | refl =>
    simp only [ForkedBeaconState.mk.injEq, heq_eq_eq, true_and] at last
    subst last
    exact .refl _
  | tail rest step ih =>
    subst last
    obtain ⟨m, rfl⟩ := fork_eq_of_chainSteps rest step
    rcases ChainStep.slot_or_block step with slot | ⟨_, _, block⟩
    · exact (ih rfl).trans (runKept_advanceSlot slot)
    · exact (ih rfl).trans (runKept_processBlock block)

omit [Preorder β] in
/-- From PQ, two justifying steps of a checkpoint, the first before the second, read one set. -/
private theorem justifyingAtOn_agree_of_pq {block : Root → β}
    {first last : ForkedBeaconState preset} {tail : Run config checks first last}
    {c : Models.Ffg.Checkpoint β}
    {one two : ForkedBeaconState preset} {current₁ current₂ : Bool}
    (pqOne : .pq ≤ one.fork)
    (atOne : JustifyingAtOn block tail c one current₁)
    (atTwo : JustifyingAtOn block tail c two current₂)
    (ordered : Relation.ReflTransGen (ChainStep config checks) one two) :
    (justificationVoters one.state
        (if current₁ then getCurrentEpoch one.state else getPreviousEpoch one.state)).toFinset =
      (justificationVoters two.state
        (if current₂ then getCurrentEpoch two.state else getPreviousEpoch two.state)).toFinset := by
  obtain ⟨_, _, rootOne, -, -, -, -, sameOne⟩ := atOne
  obtain ⟨_, stepTwo, rootTwo, -, moves, ends, -, sameTwo⟩ := atTwo
  -- Both states are of the PQ fork, the last one.
  obtain ⟨forkOne, s⟩ := one
  obtain ⟨forkTwo, t⟩ := two
  have lastFork : ∀ f : Fork, .pq ≤ f → f = .pq := by
    intro f le
    cases f <;> first | rfl | exact absurd le (by decide)
  obtain rfl := lastFork forkOne pqOne
  obtain rfl := lastFork forkTwo (Nat.le_trans pqOne (fork_le_of_chainSteps ordered))
  have run := runKept_of_chainSteps ordered
  -- The two steps read one epoch.
  set e₁ := if current₁ then getCurrentEpoch s else getPreviousEpoch s with e₁Eq
  set e₂ := if current₂ then getCurrentEpoch t else getPreviousEpoch t with e₂Eq
  have sameNat : e₁.toNat = e₂.toNat := by
    have := sameOne.symm.trans sameTwo
    simp only [Models.Ffg.Checkpoint.mk.injEq] at this
    exact this.2
  have same : e₁ = e₂ := UInt64.toNat_inj.mp sameNat
  have previousOne := getPreviousEpoch_toNat s
  have previousTwo := getPreviousEpoch_toNat t
  have below : e₁.toNat ≤ (getCurrentEpoch s).toNat := by
    rw [e₁Eq]; cases current₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have above : (getCurrentEpoch t).toNat ≤ e₂.toNat + 1 := by
    rw [e₂Eq]; cases current₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have kept : justificationVoters t e₁ = justificationVoters s e₁ := by
    simp only [justificationVoters, (show Fork.pq ≤ .pq by decide), ↓reduceDIte]
    by_cases eq : getCurrentEpoch t = getCurrentEpoch s
    · rw [(run.sameEpoch eq).1.getAttestingSet_eq (by decide) e₁]
    have lt := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_le_of_ne run.later (Ne.symm eq))
    have prev : getPreviousEpoch t = e₁ := UInt64.toNat_inj.mp (by omega)
    have later : getCurrentEpoch t ≠ GENESIS_EPOCH := by
      intro h
      rw [h] at lt
      change _ < 0 at lt
      omega
    obtain ⟨set, read⟩ := previousHeld_of_boundary stepTwo moves ends later
    rw [prev] at read
    rw [read, read_before_chain ordered (UInt64.le_iff_toNat_le.mpr below) read]
  rw [← same, kept]

omit [Preorder β] in
/-- On one run that does not cross the PQ upgrade, the steps justifying a checkpoint read one set.

Before PQ it is `JustifyingSetsAgree.of_beforePq`.

From PQ the update between the two justifying reads writes a different ring slot.

A run that crosses the upgrade can fail it.

The last step before PQ reads every validator active at its epoch.

The first PQ step reads the empty attesting set stored for the preceding epoch. -/
theorem JustifyingSetsAgreeOn.of_noCrossing {block : Root → β}
    {first last : ForkedBeaconState preset}
    (tail : Run config checks first last)
    (sides : (last.fork < .pq ∧ IzarUncrossed first.fork last.fork) ∨ .pq ≤ first.fork) :
    JustifyingSetsAgreeOn block tail := by
  intro c one current₁ two current₂ atOne atTwo
  rcases sides with ⟨beforePq, within⟩ | pq
  · exact JustifyingSetsAgree.of_beforePq beforePq within c one current₁ two current₂
      atOne.justifyingAt atTwo.justifyingAt
  obtain ⟨_, _, _, memberOne, -⟩ := id atOne
  obtain ⟨_, _, _, memberTwo, -⟩ := id atTwo
  have reachOne := Run.contains_from memberOne
  have reachTwo := Run.contains_from memberTwo
  rcases Run.contains_ordered memberOne memberTwo with ordered | ordered
  · exact justifyingAtOn_agree_of_pq
      (Nat.le_trans pq (fork_le_of_chainSteps reachOne)) atOne atTwo ordered
  · exact (justifyingAtOn_agree_of_pq
      (Nat.le_trans pq (fork_le_of_chainSteps reachTwo)) atTwo atOne ordered).symm

/-- The justifying steps of one run, for the checkpoints of one epoch, read one set. -/
def JustifyingSetsAgreeOnAt (block : Root → β) {first last : ForkedBeaconState preset}
    (tail : Run config checks first last) (e : ℕ) : Prop :=
  ∀ c one current₁ two current₂, c.epoch = e →
    JustifyingAtOn block tail c one current₁ → JustifyingAtOn block tail c two current₂ →
    (justificationVoters one.state
        (if current₁ then getCurrentEpoch one.state else getPreviousEpoch one.state)).toFinset =
      (justificationVoters two.state
        (if current₂ then getCurrentEpoch two.state else getPreviousEpoch two.state)).toFinset

omit [Preorder β] in
/-- Agreement on a run is agreement at each epoch. -/
theorem JustifyingSetsAgreeOn.iff_forall_at {block : Root → β}
    {first last : ForkedBeaconState preset} {tail : Run config checks first last} :
    JustifyingSetsAgreeOn block tail ↔ ∀ e, JustifyingSetsAgreeOnAt block tail e :=
  ⟨fun agree _ c one current₁ two current₂ _ => agree c one current₁ two current₂,
    fun agree c one current₁ two current₂ => agree c.epoch c one current₁ two current₂ rfl⟩

omit [Preorder β] in
/-- A justifying step of a checkpoint reads it at its current epoch or the one before. -/
private theorem JustifyingAtOn.epoch_bounds {block : Root → β}
    {first last : ForkedBeaconState preset} {tail : Run config checks first last}
    {c : Models.Ffg.Checkpoint β} {forked : ForkedBeaconState preset} {current : Bool}
    (on : JustifyingAtOn block tail c forked current) :
    c.epoch ≤ (getCurrentEpoch forked.state).toNat ∧
      (getCurrentEpoch forked.state).toNat ≤ c.epoch + 1 := by
  obtain ⟨_, _, _, -, -, -, -, rfl⟩ := on
  have previous := getPreviousEpoch_toNat forked.state
  cases current <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

omit [Preorder β] in
/-- Before PQ, two justifying steps of a checkpoint, the first before the second, read one set. -/
private theorem justifyingAtOn_agree_of_beforePq {block : Root → β}
    {first last : ForkedBeaconState preset} {tail : Run config checks first last}
    {c : Models.Ffg.Checkpoint β} {one two : ForkedBeaconState preset} {current₁ current₂ : Bool}
    (atOne : JustifyingAtOn block tail c one current₁)
    (atTwo : JustifyingAtOn block tail c two current₂)
    (ordered : Relation.ReflTransGen (ChainStep config checks) one two)
    (early : two.fork < .pq)
    (within : c.epoch < config.IZAR_FORK_EPOCH.toNat ∨ IzarUncrossed one.fork two.fork) :
    (justificationVoters one.state
        (if current₁ then getCurrentEpoch one.state else getPreviousEpoch one.state)).toFinset =
      (justificationVoters two.state
        (if current₂ then getCurrentEpoch two.state else getPreviousEpoch two.state)).toFinset := by
  have boundsOne := atOne.epoch_bounds
  obtain ⟨_, _, _, -, -, -, -, sameOne⟩ := atOne
  obtain ⟨_, _, _, -, -, -, -, sameTwo⟩ := atTwo
  have sameNat := congrArg Models.Ffg.Checkpoint.epoch (sameOne.symm.trans sameTwo)
  simp only at sameNat
  have same := UInt64.toNat_inj.mp sameNat
  have oneEarly : one.fork < .pq := Nat.lt_of_le_of_lt (fork_le_of_chainSteps ordered) early
  have previous := getPreviousEpoch_toNat one.state
  have below : (if current₁ then getCurrentEpoch one.state else getPreviousEpoch one.state) ≤
      activityFixedEpoch one.state := by
    refine UInt64.le_trans (UInt64.le_iff_toNat_le.mpr ?_)
      (getCurrentEpoch_le_activityFixedEpoch _)
    cases current₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  -- The epoch read is that of the checkpoint.
  have kept := activeKept_read ordered below (within.imp_left fun lt => by
    rw [UInt64.lt_iff_toNat_lt]
    simp only [sameOne] at lt
    exact lt)
  simp only [justificationVoters, (show ¬ .pq ≤ one.fork from Nat.not_le_of_lt oneEarly),
    (show ¬ .pq ≤ two.fork from Nat.not_le_of_lt early), ↓reduceDIte]
  rw [← same, kept.getActiveValidatorIndices_eq (UInt64.le_refl _) oneEarly early]

omit [Preorder β] in
/-- On a run on the schedule, the steps justifying a checkpoint read one set.

That holds at every epoch but the one before PQ.

Both steps that justify a checkpoint of epoch `e` read at epoch `e` or `e + 1`.

Before `e + 1` reaches the first epoch of PQ, both states are before PQ.

From `e` at that epoch on, both are PQ states, and the intervening update preserves the set.

At `e + 1 = IZAR_FORK_EPOCH` one step can be Heze and the other PQ, which read different sets. -/
theorem JustifyingSetsAgreeOnAt.of_ne_upgrade {block : Root → β}
    {first last : ForkedBeaconState preset} (ordered : config.ForkEpochsOrdered)
    (onForkSchedule : OnForkSchedule config first)
    (tail : Run config checks first last) {e : ℕ}
    (away : e + 1 ≠ config.IZAR_FORK_EPOCH.toNat) : JustifyingSetsAgreeOnAt block tail e := by
  -- A state of the run is at Izar or later exactly from the Izar fork epoch.
  have izarOf : ∀ {u v} (step : Step config checks u v), tail.Contains step →
      (.izar ≤ u.fork ↔ config.IZAR_FORK_EPOCH.toNat ≤ (getCurrentEpoch u.state).toNat) := by
    intro u v step member
    obtain ⟨pre, -, -⟩ := tail.contains_split step member
    have on : u.fork = config.consensusForkAtEpoch (getCurrentEpoch u.state) :=
      pre.onForkSchedule ordered onForkSchedule
    rw [← UInt64.le_iff_toNat_le, ← Config.izar_le_forkAtEpoch_iff ordered, ← on]
  -- The fork of a state of the run follows its epoch.
  have forkOf : ∀ {u v} (step : Step config checks u v), tail.Contains step →
      (u.fork = .pq ↔ config.IZAR_FORK_EPOCH.toNat ≤ (getCurrentEpoch u.state).toNat) := by
    intro u v step member
    obtain ⟨pre, -, -⟩ := tail.contains_split step member
    have on : u.fork = config.consensusForkAtEpoch (getCurrentEpoch u.state) :=
      pre.onForkSchedule ordered onForkSchedule
    rw [← UInt64.le_iff_toNat_le, ← Config.forkAtEpoch_eq_pq_iff, ← on]
  have below : ∀ f : Fork, f ≠ .pq → f < .pq := by
    intro f ne
    cases f <;> first | exact absurd rfl ne | decide
  have key : ∀ c one current₁ two current₂, c.epoch = e →
      JustifyingAtOn block tail c one current₁ → JustifyingAtOn block tail c two current₂ →
      Relation.ReflTransGen (ChainStep config checks) one two →
      (justificationVoters one.state
          (if current₁ then getCurrentEpoch one.state else getPreviousEpoch one.state)).toFinset =
        (justificationVoters two.state
          (if current₂ then getCurrentEpoch two.state
            else getPreviousEpoch two.state)).toFinset := by
    intro c one current₁ two current₂ epoch atOne atTwo ordered
    obtain ⟨lowOne, -⟩ := atOne.epoch_bounds
    obtain ⟨-, highTwo⟩ := atTwo.epoch_bounds
    obtain ⟨_, stepOne, _, memberOne, -⟩ := id atOne
    obtain ⟨_, stepTwo, _, memberTwo, -⟩ := id atTwo
    by_cases early : e + 1 < config.IZAR_FORK_EPOCH.toNat
    · refine justifyingAtOn_agree_of_beforePq atOne atTwo ordered (below _ fun pq => ?_) ?_
      · have := (forkOf stepTwo memberTwo).mp pq
        omega
      -- Below the Izar fork epoch the upgrade to Izar leaves the sets alone.
      --
      -- From it, both states are at Izar or later.
      by_cases low : e < config.IZAR_FORK_EPOCH.toNat
      · exact .inl (epoch ▸ low)
      · exact .inr (.inr ((izarOf stepOne memberOne).mpr (by omega)))
    · have pqOne := (forkOf stepOne memberOne).mpr (by omega)
      exact justifyingAtOn_agree_of_pq (pqOne ▸ Nat.le_refl _) atOne atTwo ordered
  intro c one current₁ two current₂ epoch atOne atTwo
  obtain ⟨_, _, _, memberOne, -⟩ := id atOne
  obtain ⟨_, _, _, memberTwo, -⟩ := id atTwo
  rcases Run.contains_ordered memberOne memberTwo with ordered | ordered
  · exact key c one current₁ two current₂ epoch atOne atTwo ordered
  · exact (key c two current₂ one current₁ epoch atTwo atOne ordered).symm

/-- Take the sets that the justifying steps read, the balances and the votes of a run.

They meet the hypotheses of one of its steps, at every fork.

The justifying steps of each checkpoint must read one set.

Superseded by the run-indexed `SlackStepHypotheses.of_justifyingSetOn`, which readers use.

`JustifyingSetsAgree` is a root-binding hypothesis over paths, kept for history only. -/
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
    fun moved boundary current _ root rootOk => ?_⟩
  set epoch := if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state
    with epochEq
  have here : JustifyingAt config checks block first last ⟨block root, epoch.toNat⟩ forked
      current := ⟨after, root, reach, step, moved, boundary, rest, rootOk, rfl⟩
  -- The validator set of the checkpoint is the set that this step reads.
  have setEq : justifyingSet config checks block first last ⟨block root, epoch.toNat⟩ =
      (justificationVoters forked.state epoch).toFinset := by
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

/-- Along a run of steps of a chain from genesis, both justified checkpoints are slack-justified.

That holds at every fork.

The validator sets are those that the justifying steps read, which must agree for each checkpoint.

The weights and the votes are those of `slackJustifiedCheckpoints_activeSetAt_of_chainSteps`.

Superseded by the run-indexed `slackJustifiedCheckpoints_justifyingSet_on`, which readers use.

`JustifyingSetsAgree` is a root-binding hypothesis over paths, kept for history only. -/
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

/-! ## The core on one run

The sets of a checkpoint are those that the justifying steps of one run read.

The weights and the votes stay those of every path from the first state to the last one. -/

open Classical in
/-- The validator set of a checkpoint on one run.

It holds the validators active at its epoch at a justifying step of the run. -/
noncomputable def justifyingSetOn (block : Root → β) {first last : ForkedBeaconState preset}
    (tail : Run config checks first last) (c : Models.Ffg.Checkpoint β) :
    Finset ValidatorIndex :=
  allValidatorIndices.filter fun index => ∃ forked current,
    JustifyingAtOn block tail c forked current ∧
      index ∈ justificationVoters forked.state
        (if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state)

open Classical in
/-- The second set of a checkpoint on one run.

It holds the validators active at the next epoch at each justifying step of the run. -/
noncomputable def justifyingNextSetOn (block : Root → β) {first last : ForkedBeaconState preset}
    (tail : Run config checks first last) (c : Models.Ffg.Checkpoint β) :
    Finset ValidatorIndex :=
  allValidatorIndices.filter fun index => ∀ forked current,
    JustifyingAtOn block tail c forked current →
      index ∈ justificationVoters forked.state
        ((if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state) + 1)

/-- A run whose every step meets its hypotheses is a chain of slack steps. -/
theorem Run.slackSteps {V U : Models.Ffg.Checkpoint β → Finset ValidatorIndex}
    {W : Models.Ffg.Checkpoint β → Set (ValidatorIndex → ℕ)}
    {attested : Set (ValidatorIndex × AttestationData)} {block : Root → β}
    {first last : ForkedBeaconState preset} (tail : Run config checks first last)
    (meets : ∀ {u v : ForkedBeaconState preset} (step : Step config checks u v),
      tail.Contains step → SlackStepHypotheses config checks V U W attested block u v) :
    Relation.ReflTransGen (SlackStep config checks V U W attested block) first last := by
  induction tail with
  | nil => exact .refl
  | snoc pre step ih =>
    exact (ih fun next member => meets next (.earlier member step)).tail
      ⟨step.chainStep, meets step (.last pre step)⟩

/-- Each justifying step of a checkpoint whose test passes reads what every justifying step reads.

Before PQ the condition is on every justifying step; from PQ only on one whose test passes.

The validator set of the checkpoint, the union of those reads, is then the read of such a step. -/
def JustifyingSetsCoverOn (block : Root → β) {first last : ForkedBeaconState preset}
    (tail : Run config checks first last) : Prop :=
  ∀ c one current₁ two current₂, JustifyingAtOn block tail c one current₁ →
    (.pq ≤ one.fork → StepJustifies one.state current₁) →
    JustifyingAtOn block tail c two current₂ →
    (justificationVoters two.state
        (if current₂ then getCurrentEpoch two.state else getPreviousEpoch two.state)).toFinset ⊆
      (justificationVoters one.state
        (if current₁ then getCurrentEpoch one.state else getPreviousEpoch one.state)).toFinset

/-- The sets that the justifying steps of a run read meet the hypotheses of each of its steps.

So do the balances and the votes, at every fork.

Each justifying step of a checkpoint whose test passes must read what the others read. -/
theorem SlackStepHypotheses.of_justifyingSetOn {block : Root → β}
    {first last forked after : ForkedBeaconState preset} {tail : Run config checks first last}
    (cover : JustifyingSetsCoverOn block tail)
    (step : Step config checks forked after) (contained : tail.Contains step)
    (bounds : SlackStepBounds block forked after) :
    SlackStepHypotheses config checks (justifyingSetOn block tail) (justifyingNextSetOn block tail)
      (justifyingBalances config checks block first last) (runVotes config checks first last)
      block forked after := by
  obtain ⟨pre, post, -⟩ := tail.contains_split step contained
  have reach := pre.chainSteps
  have rest := post.chainSteps
  refine ⟨bounds, fun vote member => ⟨forked, after, reach, rest, member⟩,
    fun moved boundary current justifies root rootOk => ?_⟩
  set epoch := if current then getCurrentEpoch forked.state else getPreviousEpoch forked.state
    with epochEq
  have here : JustifyingAtOn block tail ⟨block root, epoch.toNat⟩ forked current :=
    ⟨after, step, root, contained, moved, boundary, rootOk, rfl⟩
  -- The validator set of the checkpoint is the set that this step reads.
  have setEq : justifyingSetOn block tail ⟨block root, epoch.toNat⟩ =
      (justificationVoters forked.state epoch).toFinset := by
    ext index
    simp only [justifyingSetOn, Finset.mem_filter, mem_allValidatorIndices, true_and,
      List.mem_toFinset]
    constructor
    · rintro ⟨other, current', there, member⟩
      exact List.mem_toFinset.mp
        (cover _ forked current other current' here justifies there (List.mem_toFinset.mpr member))
    · intro member
      exact ⟨forked, current, here, member⟩
  refine ⟨setEq, ⟨forked, after, reach, step.chainStep, moved, boundary, rest, current, root,
    rootOk, rfl, rfl⟩, ?_⟩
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
  simp only [justifyingNextSetOn, Finset.mem_filter, mem_allValidatorIndices, true_and]
    at second
  have := second forked current here
  rw [← epochEq, next] at this
  exact List.mem_toFinset.mpr this

/-! ## The epoch before PQ

The upgrade writes the attesting set of the epoch before it empty.

`upgradeAttestingSets_previousSet` states it.

So from PQ the test of that epoch weighs a target balance of one increment, and fails. -/

/-- After the direct upgrade to Izar, a read of the epoch before it is its empty set.

The lookaheads that the upgrade draws last write no set. -/
private theorem upgradeToIzar1880_previousSet {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet post (by decide) (getCurrentEpoch post - 1) = .ok attestingSet) :
    attestingSet = .empty (getCurrentEpoch post - 1) := by
  obtain ⟨p, q, setsOk, fresh, eq⟩ := upgradeToIzar1880_attestingSets ok
  have versions : post.forkVersions = q.forkVersions := by rw [eq]
  have sets : post.attestingSets = q.attestingSets := by rw [eq]
  have epoch : getCurrentEpoch post = getCurrentEpoch q := by
    rw [eq]
    rfl
  rw [SetsKept.getAttestingSet_eq
    (SetsKept.of_eq (state := q) (after := post) versions sets)] at read
  rw [epoch] at read ⊢
  exact upgradeAttestingSets_previousSet setsOk (fun _ => fresh) read

/-- Upgrades that reach PQ from a fork before it leave the epoch before the current one empty.

A successful read of that epoch is the empty set of it. -/
private theorem processUpgrades_previousSet {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) (early : forked.fork < .pq)
    (pq : .pq ≤ after.fork) {attestingSet : AttestingSet preset}
    (read : getAttestingSet after.state pq (getCurrentEpoch after.state - 1) = .ok attestingSet) :
    attestingSet = .empty (getCurrentEpoch after.state - 1) := by
  have held := processUpgrades_induction (property := fun s : ForkedBeaconState preset =>
      s.fork < .pq ∨ ∃ late : .pq ≤ s.fork, ∀ {set : AttestingSet preset},
        getAttestingSet s.state late (getCurrentEpoch s.state - 1) = .ok set →
          set = .empty (getCurrentEpoch s.state - 1))
    (fun {pre post} _ stepOk => by
      by_cases below : post.val.fork < .pq
      · exact .inl below
      -- An upgrade into PQ is the upgrade from Heze.
      obtain ⟨_, upgraded, -, postEq, upgradedOk⟩ :=
        upgradeNext_toPq stepOk (Nat.le_of_not_lt below)
      rw [postEq]
      exact .inr ⟨Nat.le_refl _, fun readOk => upgradeToIzar1880_previousSet upgradedOk readOk⟩)
    (.inl early) computed
  rcases held with below | ⟨_, empty⟩
  · exact absurd pq (Nat.not_le_of_lt below)
  · exact empty read

/-- A PQ fork is the last one. -/
private theorem fork_eq_pq {f : Fork} (late : .pq ≤ f) : f = .pq := by
  cases f <;> first | rfl | exact absurd late (by decide)

/-- On a run on the schedule from before PQ, the epoch before PQ reads as empty through its epoch.

Take a PQ state of the run whose epoch is at most the PQ fork epoch.

A successful read of the epoch before PQ there is the empty set of that epoch.

The step that crosses into PQ writes it, and a later step of that epoch keeps each successful read.
-/
private theorem Run.previousSet_empty (ordered : config.ForkEpochsOrdered)
    {first last : ForkedBeaconState preset} (onForkSchedule : OnForkSchedule config first)
    (early : first.fork < .pq) (run : Run config checks first last) (pq : .pq ≤ last.fork)
    (within : (getCurrentEpoch last.state).toNat ≤ config.IZAR_FORK_EPOCH.toNat)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet last.state pq (config.IZAR_FORK_EPOCH - 1) = .ok attestingSet) :
    attestingSet = .empty (config.IZAR_FORK_EPOCH - 1) := by
  -- The first state is before the PQ fork epoch, so that epoch is at least one.
  have positive : 0 < config.IZAR_FORK_EPOCH.toNat := by
    have notLe : ¬ config.IZAR_FORK_EPOCH ≤ getCurrentEpoch first.state := fun le => by
      have atPq := (Config.forkAtEpoch_eq_pq_iff _).mpr le
      have firstPq : first.fork = .pq := onForkSchedule.trans atPq
      rw [firstPq] at early
      exact absurd early (by decide)
    have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp notLe)
    omega
  have beforeNat : (config.IZAR_FORK_EPOCH - 1).toNat = config.IZAR_FORK_EPOCH.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
    simp
  -- A PQ state of the run is at the PQ fork epoch or later.
  have atPq : ∀ {x : ForkedBeaconState preset}, Run config checks first x → .pq ≤ x.fork →
      config.IZAR_FORK_EPOCH ≤ getCurrentEpoch x.state := fun prefixRun late =>
    (Config.forkAtEpoch_eq_pq_iff _).mp
      ((prefixRun.onForkSchedule ordered onForkSchedule).symm.trans (fork_eq_pq late))
  induction run with
  | nil => exact absurd pq (Nat.not_le_of_lt early)
  | @snoc u x pre step ih =>
    have xAt := UInt64.le_iff_toNat_le.mp (atPq (.snoc pre step) pq)
    by_cases uPq : .pq ≤ u.fork
    · -- A step inside PQ keeps each successful read of an epoch up to its own.
      have uAt := UInt64.le_iff_toNat_le.mp (atPq pre uPq)
      have uLe := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
      have single := Relation.ReflTransGen.single step.chainStep
      obtain ⟨uFork, uState⟩ := u
      obtain ⟨xFork, xState⟩ := x
      obtain rfl := fork_eq_pq uPq
      obtain rfl := fork_eq_pq pq
      exact ih uPq (by omega) (read_before_chain single
        (UInt64.le_iff_toNat_le.mpr (by rw [beforeNat]; omega)) read)
    · -- The step that crosses into PQ is a slot, whose upgrades write the empty set.
      cases step with
      | slot ok =>
        obtain ⟨_, -, upgraded⟩ := bind_ok_iff.mp ok
        have curEq : getCurrentEpoch x.state = config.IZAR_FORK_EPOCH :=
          UInt64.toNat_inj.mp (by omega)
        have empty := processUpgrades_previousSet upgraded (Nat.lt_of_not_le uPq) pq
          (by rw [curEq]; exact read)
        rwa [curEq] at empty
      | block => exact absurd pq uPq

/-- `Run.previousSet_empty` from genesis, with no schedule premise.

A PQ state reached from genesis is at the PQ fork epoch or later (`Run.pqForkEpoch_le`). -/
theorem Run.previousSet_empty_of_genesis {first last : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) first)
    (positive : 0 < config.IZAR_FORK_EPOCH.toNat) (run : Run config checks first last)
    (pq : .pq ≤ last.fork)
    (within : (getCurrentEpoch last.state).toNat ≤ config.IZAR_FORK_EPOCH.toNat)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet last.state pq (config.IZAR_FORK_EPOCH - 1) = .ok attestingSet) :
    attestingSet = .empty (config.IZAR_FORK_EPOCH - 1) := by
  have early : first.fork < .pq := by rw [genesis.phase0]; decide
  have beforeNat : (config.IZAR_FORK_EPOCH - 1).toNat = config.IZAR_FORK_EPOCH.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
    simp
  -- A PQ state of the run is at the PQ fork epoch or later.
  have atPq : ∀ {x : ForkedBeaconState preset}, Run config checks first x → .pq ≤ x.fork →
      config.IZAR_FORK_EPOCH ≤ getCurrentEpoch x.state := fun prefixRun late =>
    prefixRun.pqForkEpoch_le genesis late
  induction run with
  | nil => exact absurd pq (Nat.not_le_of_lt early)
  | @snoc u x pre step ih =>
    have xAt := UInt64.le_iff_toNat_le.mp (atPq (.snoc pre step) pq)
    by_cases uPq : .pq ≤ u.fork
    · -- A step inside PQ keeps each successful read of an epoch up to its own.
      have uAt := UInt64.le_iff_toNat_le.mp (atPq pre uPq)
      have uLe := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
      have single := Relation.ReflTransGen.single step.chainStep
      obtain ⟨uFork, uState⟩ := u
      obtain ⟨xFork, xState⟩ := x
      obtain rfl := fork_eq_pq uPq
      obtain rfl := fork_eq_pq pq
      exact ih uPq (by omega) (read_before_chain single
        (UInt64.le_iff_toNat_le.mpr (by rw [beforeNat]; omega)) read)
    · -- The step that crosses into PQ is a slot, whose upgrades write the empty set.
      cases step with
      | slot ok =>
        obtain ⟨_, -, upgraded⟩ := bind_ok_iff.mp ok
        have curEq : getCurrentEpoch x.state = config.IZAR_FORK_EPOCH :=
          UInt64.toNat_inj.mp (by omega)
        have empty := processUpgrades_previousSet upgraded (Nat.lt_of_not_le uPq) pq
          (by rw [curEq]; exact read)
        rwa [curEq] at empty
      | block => exact absurd pq uPq

/-- From PQ, the test of the previous epoch fails when the set of that epoch reads as empty.

Its target balance is then one increment, the floor of `getTotalBalance`.

Its total is at least the stake of the current core, more than one and a half increments. -/
private theorem not_stepJustifies_previous {fork : Fork} {state : BeaconState preset fork}
    (pq : .pq ≤ fork)
    (empty : ∀ {set : AttestingSet preset},
      getAttestingSet state pq (getPreviousEpoch state) = .ok set →
        set = .empty (getPreviousEpoch state))
    (large : 3 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      2 * stake (fun index => balanceAt state index.toNat)
        (justificationVoters state (getCurrentEpoch state)).toFinset) :
    ¬ StepJustifies state false := by
  rintro ⟨-, indices, total, balance, indicesOk, totalOk, balanceOk, passes⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at indicesOk
  -- The filter by the empty core keeps no target index.
  unfold justificationTargetIndices at indicesOk
  simp only [pq, ↓reduceDIte, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at indicesOk
  obtain ⟨raw, -, attesters, attestersOk, rfl⟩ := indicesOk
  obtain rfl := empty attestersOk
  have kept : raw.filter ((AttestingSet.empty (getPreviousEpoch state) :
      AttestingSet preset).core.data.contains ·) = [] := by
    simp [AttestingSet.empty]
  rw [kept] at balanceOk
  obtain ⟨-, -, balanceEq⟩ := getTotalBalance_ok_iff_stake.mp balanceOk
  simp only [List.toFinset_nil, stake, Finset.sum_empty] at balanceEq
  -- The total counts the current core, at least.
  obtain ⟨-, -, totalEq⟩ := getTotalBalance_ok_iff_stake.mp (justificationBalance_ok totalOk)
  have atLeast := le_max_right preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    (stake (fun index => balanceAt state index.toNat)
      (justificationVoters state (getCurrentEpoch state)).toFinset)
  rw [← totalEq] at atLeast
  rw [balanceEq, Nat.max_eq_left (Nat.zero_le _)] at passes
  omega

/-- **PQ justification starts fresh at the PQ fork epoch.**

On a run from genesis, no step from a PQ state passes the test of the epoch before PQ.

At the end of the PQ fork epoch that epoch is the previous one, and its set reads as empty.

Its target balance is one increment, which the bound of `meets` on the current core rules out.

From the next epoch on, a step weighs only epochs from the PQ fork epoch on. -/
theorem not_stepJustifies_beforePq {block : Root → β} {fork : Fork}
    {state : BeaconState preset fork} {eth1BlockHash : Hash32} {eth1Timestamp : UInt64}
    {deposits : Array Deposit} {phase0 : fork = .phase0}
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state)
    (separated : config.ForkEpochsSeparated) {last : ForkedBeaconState preset}
    (tail : Run config checks ⟨fork, state⟩ last)
    (meets : ∀ {u v : ForkedBeaconState preset} (step : Step config checks u v),
      tail.Contains step → SlackStepBounds block u v)
    {u v : ForkedBeaconState preset} (step : Step config checks u v)
    (contained : tail.Contains step) (pq : .pq ≤ u.fork)
    (moved : v.state.slot ≠ u.state.slot) (ends : (u.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0)
    (current : Bool)
    (before : (if current then getCurrentEpoch u.state else getPreviousEpoch u.state).toNat + 1 =
      config.IZAR_FORK_EPOCH.toNat) :
    ¬ StepJustifies u.state current := by
  have zero : state.slot = 0 := (initializeBeaconStateFromEth1_checkpoints computed).1
  have on : OnForkSchedule config ⟨fork, state⟩ :=
    (onForkSchedule_iff_of_phase0 separated.1 (forked := ⟨fork, state⟩) phase0 zero).mpr
      separated.2.2
  have early : (⟨fork, state⟩ : ForkedBeaconState preset).fork < .pq := by
    show fork < .pq
    rw [phase0]
    decide
  obtain ⟨pre, -, -⟩ := tail.contains_split step contained
  -- A PQ state is at the PQ fork epoch or later.
  have atPq : config.IZAR_FORK_EPOCH.toNat ≤ (getCurrentEpoch u.state).toNat :=
    UInt64.le_iff_toNat_le.mp ((Config.forkAtEpoch_eq_pq_iff _).mp
      ((pre.onForkSchedule separated.1 on).symm.trans (fork_eq_pq pq)))
  have previous := getPreviousEpoch_toNat u.state
  cases current
  · -- The epoch before PQ is the previous one only at the end of the PQ fork epoch.
    simp only [Bool.false_eq_true, ↓reduceIte] at before
    have positive : 0 < config.IZAR_FORK_EPOCH.toNat := by omega
    have previousEq : getPreviousEpoch u.state = config.IZAR_FORK_EPOCH - 1 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
      simp only [UInt64.toNat_one]
      omega
    refine not_stepJustifies_previous pq (fun readOk => ?_)
      ((meets step contained).large moved ends)
    rw [previousEq] at readOk ⊢
    exact Run.previousSet_empty separated.1 on early pre pq (by omega) readOk
  · -- The current epoch of a PQ state is not before PQ.
    simp only [↓reduceIte] at before
    omega

/-- On a run from genesis, a justifying step whose test passes reads all its checkpoint's reads.

Away from the epoch before PQ the justifying steps read one set, by `of_ne_upgrade`.

At that epoch the Heze step reads every validator active there.

The PQ step at the end of the PQ fork epoch reads the empty set that the upgrade writes.

Its test does not pass (`not_stepJustifies_beforePq`), so it need not cover the Heze read. -/
theorem JustifyingSetsCoverOn.of_genesis {block : Root → β} {fork : Fork}
    {state : BeaconState preset fork} {eth1BlockHash : Hash32} {eth1Timestamp : UInt64}
    {deposits : Array Deposit} {phase0 : fork = .phase0}
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state)
    (separated : config.ForkEpochsSeparated) {last : ForkedBeaconState preset}
    (tail : Run config checks ⟨fork, state⟩ last)
    (meets : ∀ {u v : ForkedBeaconState preset} (step : Step config checks u v),
      tail.Contains step → SlackStepBounds block u v) :
    JustifyingSetsCoverOn block tail := by
  intro c one current₁ two current₂ atOne justifies atTwo
  have zero : state.slot = 0 := (initializeBeaconStateFromEth1_checkpoints computed).1
  have on : OnForkSchedule config ⟨fork, state⟩ :=
    (onForkSchedule_iff_of_phase0 separated.1 (forked := ⟨fork, state⟩) phase0 zero).mpr
      separated.2.2
  by_cases edge : c.epoch + 1 = config.IZAR_FORK_EPOCH.toNat
  swap
  · exact (JustifyingSetsAgreeOnAt.of_ne_upgrade separated.1 on tail edge c two current₂ one
      current₁ rfl atTwo atOne).subset
  obtain ⟨_, stepOne, _, memberOne, movedOne, endsOne, -, sameOne⟩ := id atOne
  obtain ⟨_, stepTwo, _, memberTwo, -, -, -, sameTwo⟩ := id atTwo
  have epochOne := congrArg Models.Ffg.Checkpoint.epoch sameOne
  have epochTwo := congrArg Models.Ffg.Checkpoint.epoch sameTwo
  simp only at epochOne epochTwo
  by_cases pqOne : .pq ≤ one.fork
  · -- A PQ step does not pass the test of the epoch before PQ.
    exact absurd (justifies pqOne) (not_stepJustifies_beforePq computed separated tail meets
      stepOne memberOne pqOne movedOne endsOne current₁ (by omega))
  have early : (⟨fork, state⟩ : ForkedBeaconState preset).fork < .pq := by
    show fork < .pq
    rw [phase0]
    decide
  by_cases pqTwo : .pq ≤ two.fork
  · -- The PQ step reads the empty set that the upgrade writes.
    obtain ⟨preTwo, -, -⟩ := tail.contains_split stepTwo memberTwo
    obtain ⟨-, highTwo⟩ := atTwo.epoch_bounds
    have positive : 0 < config.IZAR_FORK_EPOCH.toNat := by omega
    have recentEq : (if current₂ then getCurrentEpoch two.state else getPreviousEpoch two.state) =
        config.IZAR_FORK_EPOCH - 1 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
      simp only [UInt64.toNat_one]
      omega
    have voters : justificationVoters two.state (config.IZAR_FORK_EPOCH - 1) = [] := by
      unfold justificationVoters
      simp only [pqTwo, ↓reduceDIte]
      cases readOk : getAttestingSet two.state pqTwo (config.IZAR_FORK_EPOCH - 1) with
      | error => rfl
      | ok set =>
        rw [Run.previousSet_empty separated.1 on early preTwo pqTwo (by omega) readOk]
        rfl
    rw [recentEq, voters]
    exact Finset.empty_subset _
  · -- Two steps before PQ read one set.
    have below : ∀ f : Fork, ¬ .pq ≤ f → f < .pq := fun _ late => Nat.lt_of_not_le late
    -- A state of the run is at Izar or later exactly from the Izar fork epoch.
    have izarOf : ∀ {u v} (step : Step config checks u v), tail.Contains step →
        (.izar ≤ u.fork ↔ config.IZAR_FORK_EPOCH.toNat ≤ (getCurrentEpoch u.state).toNat) := by
      intro u v step member
      obtain ⟨pre, -, -⟩ := tail.contains_split step member
      have onU : u.fork = config.consensusForkAtEpoch (getCurrentEpoch u.state) :=
        pre.onForkSchedule separated.1 on
      rw [← UInt64.le_iff_toNat_le, ← Config.izar_le_forkAtEpoch_iff separated.1, ← onU]
    -- Below the Izar fork epoch the upgrade to Izar leaves the sets alone.
    --
    -- From it, both states are at Izar or later.
    have within : ∀ {x x' y : ForkedBeaconState preset} {sx : Step config checks x x'}
        {cx : Bool}, tail.Contains sx → JustifyingAtOn block tail c x cx →
        c.epoch < config.IZAR_FORK_EPOCH.toNat ∨ IzarUncrossed x.fork y.fork := by
      intro x x' y sx cx member at'
      by_cases low : c.epoch < config.IZAR_FORK_EPOCH.toNat
      · exact .inl low
      · exact .inr (.inr ((izarOf sx member).mpr (by have := at'.epoch_bounds.1; omega)))
    rcases Run.contains_ordered memberOne memberTwo with ordered | ordered
    · exact (justifyingAtOn_agree_of_beforePq atOne atTwo ordered (below _ pqTwo)
        (within memberOne atOne)).symm.subset
    · exact (justifyingAtOn_agree_of_beforePq atTwo atOne ordered (below _ pqOne)
        (within memberTwo atTwo)).subset

/-- Along one run from genesis, both justified checkpoints are slack-justified, at every fork.

The validator sets are those that the justifying steps of the run read.

A justifying step whose test passes reads what the other steps of its checkpoint read.

That is `JustifyingSetsCoverOn.of_genesis`.

At the epoch before PQ the Heze step reads the active validators and the PQ step the empty set.

The PQ step's test does not pass there (`not_stepJustifies_beforePq`), so no premise is needed.

The weights and the votes are those of `slackJustifiedCheckpoints_justifyingSet_of_chainSteps`. -/
theorem slackJustifiedCheckpoints_justifyingSet_on
    -- An epoch must have at least one slot, and the buffer of roots must cover two epochs.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (window : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ preset.SLOTS_PER_HISTORICAL_ROOT.toNat)
    -- The seed lookahead must leave room in the buffer of RANDAO mixes.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    {block : Root → β} {fork : Fork} {state : BeaconState preset fork} {eth1BlockHash : Hash32}
    {eth1Timestamp : UInt64} {deposits : Array Deposit} {phase0 : fork = .phase0}
    (computed :
      initializeBeaconStateFromEth1 config checks eth1BlockHash eth1Timestamp deposits phase0 =
        .ok state)
    (separated : config.ForkEpochsSeparated) {last : ForkedBeaconState preset}
    (tail : Run config checks ⟨fork, state⟩ last)
    -- Each step of the run must meet the bounds on the stake and the blocks.
    (meets : ∀ {u v : ForkedBeaconState preset} (step : Step config checks u v),
      tail.Contains step → SlackStepBounds block u v) :
    SlackJustifiedCheckpoints (justifyingSetOn block tail) (justifyingNextSetOn block tail)
      (justifyingBalances config checks block ⟨fork, state⟩ last) (block (Vector.replicate 32 0))
      (ffgVotes block (runVotes config checks ⟨fork, state⟩ last)) block last.state :=
  slackJustifiedCheckpoints_of_chain positive window apart computed
    (tail.slackSteps fun step contained =>
      .of_justifyingSetOn (JustifyingSetsCoverOn.of_genesis computed separated tail meets)
        step contained (meets step contained))

end EthLib.Consensus
