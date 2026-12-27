module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCallStep
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBalanceDrift
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustifiedPq
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinCarriesDrain
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ExitReserveBound
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HonestUnslashed
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ReceiverWindowsRead
import EthLib.Consensus.Proofs.ForkChoice.AnchorRegistryRoomRun
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CallerSourcesAdvance
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CallerWindows
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreExitEnvelope
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBranchDrift
import EthLib.Consensus.Proofs.ConfirmationSafety.CoreDriftBound
import EthLib.Consensus.Proofs.ConfirmationSafety.PinMoveDrift
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinCoreLedger
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.StakeCeilingPq
import EthLib.Consensus.Proofs.Transition.EpochPositive

/-!
# Proofs: the root of each call of the fast confirmation rule lies on later honest heads

The root that an honest call of the rule stores is an ancestor of later up-to-date honest heads.

This holds before Izar and from PQ, under the run premises and the obligations of each call.

From Gloas it also takes the head weights, the weak-head bound and room in the registry.

That room is at the anchor, or at genesis in a second form.

That root is on those heads from the start of the following slot through the inclusive time limit.

Otherwise two honest stores collide, or accountable-safety evidence holds.

From PQ the alternatives also include two keys of the run that derive one legacy key.
-/

@[expose] public section
namespace EthLib.Consensus.Models.Network
open Base Uint64 Models Serialization.Ssz SszType ConfirmedCalls

variable {preset : Preset} {fork : Fork} {config : Config}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config .bls sources anchorState anchorBlock assignment
    genesisTimeMs) J}
  {optimistic : ℕ → OptimisticStore preset fork}

section
set_option hygiene false
local notation "S" i:arg x:arg => ((e.world i).state x)
local notation "T" i:arg => ((e.world i).time)
local notation "Ready" i:arg x:arg =>
  UpToDate config .bls sources (T i) ((e.world i).view x) (S i x)

/-- A call at the start of its slot is no later than the start of the following slot. -/
theorem callTime_le_following {u : ValidatorIndex} {events : List ℕ} {firstSlot : Slot}
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      (S n u).getCurrentSlot config = .ok slot ∧ slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ T n = begin.toNat)
    {i n : ℕ} (event : events[i]? = some n) {slot next : Slot} {following : UInt64}
    (slotOk : (S n u).getCurrentSlot config = .ok slot) (nextOk : addChecked slot 1 = .ok next)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following) :
    T n ≤ following.toNat := by
  obtain ⟨atSlot, begin, atSlotOk, -, beginOk, timeEq⟩ := atSlots i n event
  rw [slotOk] at atSlotOk
  cases atSlotOk
  have nextEq := (addChecked_ok_iff.mp nextOk).2
  have le : slot ≤ next := UInt64.le_iff_toNat_le.mpr (by simp at nextEq; omega)
  obtain ⟨start, startOk, -, startLe⟩ := exists_timeAtSlotMs_of_le le followingOk
  rw [beginOk] at startOk
  cases startOk
  rw [timeEq]
  exact UInt64.le_iff_toNat_le.mp startLe

/-- Before Izar, an honest call's root is on later up-to-date honest heads, or evidence holds. -/
theorem Execution.confirmedWalk_end_on_honest_heads [DecidablePred (· ∈ J)]
    {Δ limit : ℕ} {horizon : Epoch} {anchor : Store preset fork} {g : ForkedBeaconState preset}
    -- Every fork before Izar, Phase 0 included.
    --
    -- From PQ, `confirmedWalk_end_on_honest_heads_pq` takes its place.
    (before : fork < .izar)
    -- The run starts from genesis, verifies signatures with BLS and reaches the anchor state.
    (pre : Run config .bls g ⟨fork, anchorState⟩)
    -- The first state of the run is a genesis state built from deposits.
    (genesis : Genesis config .bls g)
    -- The genesis time of the anchor state, in milliseconds, is the one of the execution.
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    -- The anchor store is the fork-choice store of the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block is at the start slot of an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Every honest store starts at the anchor store.
    (initial : ∀ x ∈ J, e.start x = anchor)
    -- The anchor's latest header has the anchor block's slot, proposer, parent root and body root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- The state root of the anchor's latest header is zero.
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- The execution is synchronous with the delay `Δ`.
    (sync : e.Synchronous Δ)
    -- The slot duration is positive.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Blocks delivered with the delay `Δ` pass the remaining block-handler checks by the limit.
    (admitted : BlocksAdmitted e 0 Δ limit)
    -- Honest duties due by the limit produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) limit)
    -- Honest receivers process messages just before and at each slot start up to the limit.
    (prompt : Prompt e limit)
    -- Honest assignment duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) limit)
    -- The parameter bounds of the configuration let every committee window read.
    (fit : config.CommitteeWindowsFit preset)
    -- `MIN_SEED_LOOKAHEAD` is at least one.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- `MAX_SEED_LOOKAHEAD` is at least three.
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    -- `MIN_SEED_LOOKAHEAD + 3` is less than `EPOCHS_PER_HISTORICAL_VECTOR`.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- From Gloas, an assumption on the anchor: its registry leaves room for the deposits.
    (room : .glamsterdam ≤ fork →
        -- The room covers a full deposit pass in each epoch through the one after the horizon.
        anchorState.validators.data.size +
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
            (horizon.toNat + 1 - (getCurrentEpoch anchorState).toNat) ≤
        -- The sum is at most the registry limit, which from Gloas the type alone does not enforce.
        preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    -- From Gloas the head weights of the configuration fit, as they do on mainnet and minimal.
    (weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    -- From Gloas, an assumption on the run: honest justified states bound each weak-head weight.
    (supply : .glamsterdam ≤ fork →
      -- The bound is 2·10^17 Gwei, over each set of validators active or known to equivocate.
      CheckpointHeadWeightCeiling (e := e) (2 * 10 ^ 17) limit)
    -- An epoch has more than one slot.
    (long : 1 < preset.SLOTS_PER_EPOCH)
    -- The preset meets the conditions of the direct safety proof on slots, roots and mixes.
    (parameters : DirectSafety.Parameters preset)
    -- The Byzantine threshold of the confirmation rule is at most 50 percent.
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    -- Each largest effective balance of the preset is a whole number of increments.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- The effective-balance increment is a multiple of 100.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- The increment is positive and at most the upward band of the hysteresis.
    (band : preset.IncrementWithinUpwardBand)
    -- The least inclusion delay of an attestation is at least one slot.
    (delay : preset.InclusionDelayPositive)
    -- `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` is at least one.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The activation balance is at most the largest effective balance before Electra.
    (activation : ActivationWithinMaxEffective preset)
    -- The horizon precedes the next scheduled fork.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- By the limit, the current epoch of each honest store is at most the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- By the limit, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) limit)
    -- By the limit, no honest store holds the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) limit)
    -- An assumption on the anchor: no honest validator is slashed in its state.
    (clean : ∀ v ∈ J, (slashedFlagAt anchorState v.toNat).getD false = false)
    -- An assumption on the run: no held block has a proposer slashing of an honest validator.
    (proposers : HonestProposersNotNamed (e := e) limit)
    -- Each honest checkpoint state read by the limit has active stake at most 2·10^17 Gwei.
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) limit)
    -- The proposer score fits in 64 bits for every active stake up to 2·10^17 Gwei.
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- Every run to a held state meets the stake floor of direct safety at the horizon.
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    -- Eligible held terminal states have more than three halves of one increment in stake.
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- An assumption on the run before Altair: the justification of each call's epoch is pinned.
    (pinned : fork < .altair → JustifiedPinned (e := e) anchor.justifiedCheckpoint.epoch 0 0 limit)
    -- An assumption on the run from Altair: the pin, or the guard and the preset facts.
    (pinOrGuard : .altair ≤ fork →
      JustifiedPinned (e := e) anchor.justifiedCheckpoint.epoch 0 0 limit ∨
        -- Or the guard holds; with the preset facts and other premises, the pin may follow from it.
        (PinGuarded (e := e) limit ∧
          -- The preset facts hold on mainnet and minimal.
          PinPresetFacts preset))
    -- An assumption on the run: Byzantine stake is under two thirds in each vote-counting state.
    (byzantine : ByzantineCountedStake (e := e) anchor.justifiedCheckpoint.epoch 0 limit)
    -- A target with an honest quorum at a call is included by the start of the epoch after next.
    (included : TargetIncluded (e := e) limit)
    -- For a head with an old block, a voter for the current target is in the read committees.
    (stale : StaleHeadVotersInWindow (e := e) limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ x ∈ J, ∃ m, ∃ ref finish : Slot, limit ≤ T m ∧ Ready m x ∧
      (S m x).getCurrentSlot config = .ok ref ∧ subChecked ref 1 = .ok finish)
    {u : ValidatorIndex}
    -- The caller `u` is honest.
    (caller : u ∈ J) {events : List ℕ} {firstSlot : Slot}
    -- An assumption on the run: the first slot's epoch is at least two.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot preset firstSlot)
    -- The first slot's epoch is after the epoch of the anchor state.
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    -- The caller's store is up to date at each call.
    (upToDate : ∀ n ∈ events, Ready n u)
    -- The calls are at the starts of consecutive slots from the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      (S n u).getCurrentSlot config = .ok slot ∧ slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ T n = begin.toNat)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- The call at index `i` of the list, at event `n`, takes the store `fcr` to `after`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- Each call assumes its obligations, which no theorem derives.
    (obligations : ∀ j m input out,
      -- The call at index `j`, at event `m`, takes `input` to `out`; the list may end at call `i`.
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) j m input out →
      CallObligations (e := e) 0 limit u optimistic m input out)
    {slot next : Slot} {following : UInt64}
    -- The caller's store is at the slot `slot` at the call.
    (slotOk : (S n u).getCurrentSlot config = .ok slot)
    -- That slot has a checked successor `next`.
    (nextOk : addChecked slot 1 = .ok next)
    -- The start time of `next`, in milliseconds, is representable as `following`.
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following) :
    -- Take an honest store, up to date at a time from `following` through the limit.
    (∀ w ∈ J, ∀ k hd, following.toNat ≤ T k → T k ≤ limit → Ready k w →
      -- Its head is `hd`.
      (S k w).getHead config = .ok hd →
      -- The confirmed root of the call is an ancestor of that head.
      (S k w).isAncestor ⟨hd.root, .pending⟩ ⟨after.confirmedRoot, .pending⟩ = .ok true) ∨
      -- Or two honest stores collide on one root by the limit.
      HonestCollision (e := e) limit ∨
      -- Or an honest store has two runs from the anchor that give direct-safety evidence.
      HistoricalDirectSafetyEvidence (e := e) pre limit ∨
      -- Or two honest stores have two runs from the anchor that give direct-safety evidence.
      CrossStoreDirectSafetyEvidence (e := e) pre limit ∨
      -- Or two honest stores hold different justified checkpoints of one epoch, with evidence.
      CrossStoreJustifiedEvidence (e := e) pre limit ∨
        -- Or an honest finality conflicts with a held state's justification, with evidence.
        HeldStateFinalityEvidence (e := e) pre limit := by
  -- No honest validator is slashed in a state that an honest store counts.
  have unslashed : HonestCountedStatesUnslashed (e := e) limit :=
    e.honestCountedStatesUnslashed slots anchored initial clean proposers
  -- A receiver after the limit is not asked about, so a late following slot is vacuous.
  by_cases late : limit < following.toNat
  · exact .inl fun _ _ _ _ low high _ _ => absurd (low.trans high) (Nat.not_le_of_lt late)
  -- Otherwise the following slot starts by the limit, and the call is no later than that slot.
  have bound : T n ≤ limit :=
    (callTime_le_following atSlots calls.1 slotOk nextOk followingOk).trans (Nat.le_of_not_lt late)
  -- Before Izar the assumptions from Izar and from PQ say nothing.
  have beforePq : fork < .pq := Nat.lt_trans before (by decide)
  have notIzar : ¬ .izar ≤ fork := Nat.not_le_of_lt before
  have notPq : ¬ .pq ≤ fork := Nat.not_le_of_lt beforePq
  -- The room through the epoch after the horizon covers the room up to the horizon.
  have roomAt : .glamsterdam ≤ fork → AnchorRegistryRoom preset anchorState horizon :=
    fun gloas => anchorRegistryRoom_of_next (room gloas)
  -- Before Izar the run derives no legacy key, which removes the collision alternative.
  rcases (e.callInvariant_of_run pre
      (pre.registrationsPossessed_of_uncrossed (.of_lt_izar before)) rfl anchorGenesis sync slots
      minLookahead exitWindow ring roomAt weights supply (fun pq => absurd pq notPq)
      -- The receivers' windows are asked for only from PQ.
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pq => absurd pq notPq)
      (callerEpochWindowsRead_of_lt beforePq) (fun pq => absurd pq notPq) admitted half long
      maxAligned (fun izar => absurd izar notIzar) votes fits prompt windows
      fit anchored anchorSlot anchorBoundary initial rfl increment bounded roots unslashed ceiling
      scoreFits parameters genesis enough terminal absent
      (fun window =>
        (pinned (Nat.lt_of_not_le fun altair => window ⟨altair, before⟩)).walk caller _ _)
      (fun altair _ => (pinOrGuard altair).imp_right fun held => ⟨held.1, held.2, room⟩)
      anchorHeader anchorZero delay byzantine (fun pq => absurd pq notPq)
      (fun pq => absurd pq notPq) (fun pq => absurd pq notPq) (fun izar => absurd izar notIzar)
      band withdrawDelay (fun izar => absurd izar notIzar)
      caps activation forkWindow included (fun _ => stale) reference
      caller confirmationEpoch anchorEpochBefore upToDate atSlots obligations calls
      bound).resolve_right
        (NoLegacyKeyCollision.of_lt_pq pre before) with
      holds | bad
  · -- The first clause of the call invariant covers the heads, whose ancestry reads their roots.
    refine .inl fun w member k hd low high ready headOk => ?_
    rw [← Store.isAncestor_getHead_root headOk]
    exact holds.1 slot next following slotOk nextOk followingOk (T k) low
      (Nat.lt_succ_of_le high) w member k hd rfl ready headOk
  · exact .inr bad

/-- The confirmed root lies on the heads, or evidence holds, with the room of genesis from Gloas.

The fork is before Izar, as in `confirmedWalk_end_on_honest_heads`. -/
theorem Execution.confirmedWalk_end_on_honest_heads_of_genesisRoom [DecidablePred (· ∈ J)]
    {Δ limit : ℕ} {horizon : Epoch} {anchor : Store preset fork} {g : ForkedBeaconState preset}
    -- Every fork before Izar, Phase 0 included.
    --
    -- From PQ, `confirmedWalk_end_on_honest_heads_pq` takes its place.
    (before : fork < .izar)
    -- The run starts from genesis, verifies signatures with BLS and reaches the anchor state.
    (pre : Run config .bls g ⟨fork, anchorState⟩)
    -- The first state of the run is a genesis state built from deposits.
    (genesis : Genesis config .bls g)
    -- The genesis time of the anchor state, in milliseconds, is the one of the execution.
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    -- The anchor store is the fork-choice store of the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The anchor block is at the start slot of an epoch.
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Every honest store starts at the anchor store.
    (initial : ∀ x ∈ J, e.start x = anchor)
    -- The anchor's latest header has the anchor block's slot, proposer, parent root and body root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- The state root of the anchor's latest header is zero.
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- The execution is synchronous with the delay `Δ`.
    (sync : e.Synchronous Δ)
    -- The slot duration is positive.
    (slots : 0 < config.SLOT_DURATION_MS)
    -- A vote sent at its deadline and delayed by `Δ` arrives before the next slot starts.
    (fits : DelayFits fork config genesisTimeMs Δ)
    -- Blocks delivered with the delay `Δ` pass the remaining block-handler checks by the limit.
    (admitted : BlocksAdmitted e 0 Δ limit)
    -- Honest duties due by the limit produce votes that pass their target-state committee check.
    (votes : ValidatedDutyVotes (e := e) limit)
    -- Honest receivers process messages just before and at each slot start up to the limit.
    (prompt : Prompt e limit)
    -- Honest assignment duties agree with the committee windows read from each eligible head.
    (windows : AssignmentWindowAgreement (e := e) limit)
    -- The parameter bounds of the configuration let every committee window read.
    (fit : config.CommitteeWindowsFit preset)
    -- `MIN_SEED_LOOKAHEAD` is at least one.
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    -- `MAX_SEED_LOOKAHEAD` is at least three.
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    -- `MIN_SEED_LOOKAHEAD + 3` is less than `EPOCHS_PER_HISTORICAL_VECTOR`.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- From Gloas, the anchor's epoch is at most the epoch after the horizon.
    (anchorInHorizon : .glamsterdam ≤ fork →
      (getCurrentEpoch anchorState).toNat ≤ horizon.toNat + 1)
    -- From Gloas, an assumption on genesis: its registry leaves room for the deposits.
    (genesisRoom : .glamsterdam ≤ fork →
      -- The room covers each epoch and slot through the epoch after the horizon.
      GenesisRegistryRoom preset g.state (horizon.toNat + 1))
    -- From Gloas the head weights of the configuration fit, as they do on mainnet and minimal.
    (weights : .glamsterdam ≤ fork → config.HeadWeightsFit preset (2 * 10 ^ 17))
    -- From Gloas, an assumption on the run: honest justified states bound each weak-head weight.
    (supply : .glamsterdam ≤ fork →
      -- The bound is 2·10^17 Gwei, over each set of validators active or known to equivocate.
      CheckpointHeadWeightCeiling (e := e) (2 * 10 ^ 17) limit)
    -- An epoch has more than one slot.
    (long : 1 < preset.SLOTS_PER_EPOCH)
    -- The preset meets the conditions of the direct safety proof on slots, roots and mixes.
    (parameters : DirectSafety.Parameters preset)
    -- The Byzantine threshold of the confirmation rule is at most 50 percent.
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    -- Each largest effective balance of the preset is a whole number of increments.
    (maxAligned : MaxEffectiveBalancesAligned preset)
    -- The effective-balance increment is a multiple of 100.
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    -- The increment is positive and at most the upward band of the hysteresis.
    (band : preset.IncrementWithinUpwardBand)
    -- The least inclusion delay of an attestation is at least one slot.
    (delay : preset.InclusionDelayPositive)
    -- `MIN_VALIDATOR_WITHDRAWABILITY_DELAY` is at least one.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The activation balance is at most the largest effective balance before Electra.
    (activation : ActivationWithinMaxEffective preset)
    -- The horizon precedes the next scheduled fork.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- By the limit, the current epoch of each honest store is at most the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- By the limit, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) limit)
    -- By the limit, no honest store holds the parent of the anchor block.
    (absent : AnchorParentAbsent (e := e) limit)
    -- An assumption on the anchor: no honest validator is slashed in its state.
    (clean : ∀ v ∈ J, (slashedFlagAt anchorState v.toNat).getD false = false)
    -- An assumption on the run: no held block has a proposer slashing of an honest validator.
    (proposers : HonestProposersNotNamed (e := e) limit)
    -- Each honest checkpoint state read by the limit has active stake at most 2·10^17 Gwei.
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) limit)
    -- The proposer score fits in 64 bits for every active stake up to 2·10^17 Gwei.
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    -- Every run to a held state meets the stake floor of direct safety at the horizon.
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    -- Eligible held terminal states have more than three halves of one increment in stake.
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- An assumption on the run before Altair: the justification of each call's epoch is pinned.
    (pinned : fork < .altair → JustifiedPinned (e := e) anchor.justifiedCheckpoint.epoch 0 0 limit)
    -- An assumption on the run from Altair: the pin, or the guard and the preset facts.
    (pinOrGuard : .altair ≤ fork →
      JustifiedPinned (e := e) anchor.justifiedCheckpoint.epoch 0 0 limit ∨
        -- Or the guard holds; with the preset facts and other premises, the pin may follow from it.
        (PinGuarded (e := e) limit ∧
          -- The preset facts hold on mainnet and minimal.
          PinPresetFacts preset))
    -- An assumption on the run: Byzantine stake is under two thirds in each vote-counting state.
    (byzantine : ByzantineCountedStake (e := e) anchor.justifiedCheckpoint.epoch 0 limit)
    -- A target with an honest quorum at a call is included by the start of the epoch after next.
    (included : TargetIncluded (e := e) limit)
    -- For a head with an old block, a voter for the current target is in the read committees.
    (stale : StaleHeadVotersInWindow (e := e) limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ x ∈ J, ∃ m, ∃ ref finish : Slot, limit ≤ T m ∧ Ready m x ∧
      (S m x).getCurrentSlot config = .ok ref ∧ subChecked ref 1 = .ok finish)
    {u : ValidatorIndex}
    -- The caller `u` is honest.
    (caller : u ∈ J) {events : List ℕ} {firstSlot : Slot}
    -- An assumption on the run: the first slot's epoch is at least two.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot preset firstSlot)
    -- The first slot's epoch is after the epoch of the anchor state.
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    -- The caller's store is up to date at each call.
    (upToDate : ∀ n ∈ events, Ready n u)
    -- The calls are at the starts of consecutive slots from the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      (S n u).getCurrentSlot config = .ok slot ∧ slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ T n = begin.toNat)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    -- The call at index `i` of the list, at event `n`, takes the store `fcr` to `after`.
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- Each call assumes its obligations, which no theorem derives.
    (obligations : ∀ j m input out,
      -- The call at index `j`, at event `m`, takes `input` to `out`; the list may end at call `i`.
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) j m input out →
      CallObligations (e := e) 0 limit u optimistic m input out)
    {slot next : Slot} {following : UInt64}
    -- The caller's store is at the slot `slot` at the call.
    (slotOk : (S n u).getCurrentSlot config = .ok slot)
    -- That slot has a checked successor `next`.
    (nextOk : addChecked slot 1 = .ok next)
    -- The start time of `next`, in milliseconds, is representable as `following`.
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following) :
    -- Take an honest store, up to date at a time from `following` through the limit.
    (∀ w ∈ J, ∀ k hd, following.toNat ≤ T k → T k ≤ limit → Ready k w →
      -- Its head is `hd`.
      (S k w).getHead config = .ok hd →
      -- The confirmed root of the call is an ancestor of that head.
      (S k w).isAncestor { root := hd.root } { root := after.confirmedRoot } = .ok true) ∨
      -- Or two honest stores collide on one root by the limit.
      HonestCollision (e := e) limit ∨
      -- Or an honest store has two runs from the anchor that give direct-safety evidence.
      HistoricalDirectSafetyEvidence (e := e) pre limit ∨
      -- Or two honest stores have two runs from the anchor that give direct-safety evidence.
      CrossStoreDirectSafetyEvidence (e := e) pre limit ∨
      -- Or two honest stores hold different justified checkpoints of one epoch, with evidence.
      CrossStoreJustifiedEvidence (e := e) pre limit ∨
        -- Or an honest finality conflicts with a held state's justification, with evidence.
        HeldStateFinalityEvidence (e := e) pre limit :=
  -- The run from genesis to the anchor carries the room of genesis to the anchor.
  e.confirmedWalk_end_on_honest_heads
    (room := fun gloas => anchorRegistryRoom_of_run pre
      (by have := UInt64.lt_iff_toNat_lt.mp long; simp only [UInt64.toNat_one] at this; omega)
      (anchorInHorizon gloas) (genesisRoom gloas))
    before pre genesis anchorGenesis anchored anchorSlot anchorBoundary initial anchorHeader
    anchorZero sync slots fits admitted votes prompt windows fit minLookahead exitWindow ring
    weights supply long parameters half maxAligned increment band delay withdrawDelay caps
    activation forkWindow bounded roots absent clean proposers ceiling scoreFits enough terminal
    pinned
    pinOrGuard byzantine included stale reference caller confirmationEpoch anchorEpochBefore
    upToDate atSlots calls obligations slotOk nextOk followingOk

/-- From PQ, the root stored by an honest call lies on each up-to-date honest head.

It covers heads from the start of the call's following slot through the inclusive time limit.

The alternatives are a collision of two honest stores and four kinds of accountable-safety evidence.

A further alternative is that new slashings near a call cost more than its margin.

The theorem also covers runs with slashed core members, if each call leaves `margin` for them.

On mainnet a member slashed after the branches split costs at most 152 ETH per branch.

So a margin of 304 ETH for each such member always covers it.

If the new slashings near a call cost more than `margin`, the theorem says nothing (`PinSlashOver`).

The reserve charges an older slashing for its exit and its correlation penalty, near those only.

It charges that penalty nine times at the member's stored maximum (`pinCorrelation`).

Without a slashed core member, margin `0` is enough.

The charges for slashed members are then zero (`slashCharge_of_unslashed`).

This form then still needs `vector`, on the length of the slashings vector.

They also include two keys of the run that derive one legacy key at the upgrade to PQ.

The reserve prices core entries at up to 8,192 ETH, so a very small core leaves a call little room.

On mainnet its core charge is at most 81,920 ETH (`pinCoreCharge_mainnet_four_carry`).

The anchor may be in the first Izar epoch, and the run gives the quorum drift bound.

The pin of each call's justification follows from the run within depth 4.

The call's reserve charges what balances can move after its finalized state (`pinMoveCharge`).

If the finalized state shows very high inactivity scores, that charge can be too large for a call.

The theorem covers a call whose finalized state is at most two epochs behind it, depth 4.

Past `pinDeepLimit` (4) the reserve is three times the core, so no call passes there.

The limit stays until the charge past depth 4 is checked again (`pinDeepGuard`).

The core ledger of each branch follows from the run.

A core member that exits on a branch is outside the call's next core.

If the call's current core still holds it, the call's turnover pays for it.

If not, it costs nothing.

Within depth 4 the drift of each branch follows from the run (`pinBalanceDriftWithin_of_pq`).

It assumes that each near honest receiver reads its committee window (`windowsRead`).
-/
theorem Execution.confirmedWalk_end_on_honest_heads_pq_of_windowsRead [DecidablePred (· ∈ J)]
    {Δ limit margin : ℕ} {horizon : Epoch} {anchor : Store preset fork}
    {g : ForkedBeaconState preset}
    -- PQ and every later fork.
    (pq : .pq ≤ fork)
    -- The withdrawability delays fit the upgrade to PQ, as on mainnet and minimal.
    (delays : config.UpgradeDelayFits)
    -- The run starts from genesis, verifies signatures and reaches the anchor state.
    --
    -- The signatures are BLS before PQ and leanXMSS from PQ.
    (pre : Run config .bls g ⟨fork, anchorState⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : pre.RegistrationsPossessed)
    (genesis : Genesis config .bls g)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Every honest store starts at the anchor store.
    (initial : ∀ x ∈ J, e.start x = anchor)
    -- The anchor's latest header is the anchor block's, and its state root is zero.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (sync : e.Synchronous Δ)
    (fits : DelayFits fork config genesisTimeMs Δ) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit) (fit : config.CommitteeWindowsFit preset)
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (long : 1 < preset.SLOTS_PER_EPOCH) (parameters : DirectSafety.Parameters preset)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (maxAligned : MaxEffectiveBalancesAligned preset)
    (params : IzarAlignment preset fork)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (band : preset.IncrementWithinUpwardBand) (delay : preset.InclusionDelayPositive)
    -- At depth 4 each consolidation source due by the call is inactive from fin's epoch on.
    (withdrawDelay : 3 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    -- The preset has the ring window, as mainnet and minimal do.
    (ringWindow : RingWindow preset)
    -- Four attesting sets at the PQ cap fit the window weight in a Gwei value.
    --
    -- This holds on mainnet and minimal.
    (pqFits :
      4 * preset.ATTESTING_SET_LIMIT.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat < 2 ^ 64)
    -- From Izar the cap of Izar is at least that of Electra.
    (izarCap : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- A new slashing's correlation penalty comes after the pin's window, as on both presets.
    (vector : 5 ≤ preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    -- The head weights of the configuration fit, as they do on mainnet and minimal.
    (weights : config.HeadWeightsFit preset (2 * 10 ^ 17))
    -- An assumption on the anchor: its registry leaves room up to the horizon.
    (room : AnchorRegistryRoom preset anchorState horizon)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    -- An assumption on the anchor: no honest validator is slashed in its state.
    (clean : ∀ v ∈ J, (slashedFlagAt anchorState v.toNat).getD false = false)
    -- An assumption on the run: no held block has a proposer slashing of an honest validator.
    (proposers : HonestProposersNotNamed (e := e) limit)
    -- The attesting sets at the PQ cap hold at most this stake, as on mainnet and minimal.
    --
    -- With the run it bounds the active stake of honest checkpoint states.
    --
    -- From PQ that stake also bounds each weight of the weak-head test.
    (stakeFits : (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
      preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat ≤ 2 * 10 ^ 17)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- An assumption on the run: Byzantine stake is under two thirds in each vote-counting state.
    --
    -- From PQ the total is the balance of the core.
    (byzantine : ByzantineCountedStake (e := e) anchor.justifiedCheckpoint.epoch 0 limit)
    (included : TargetIncluded (e := e) limit)
    -- An assumption on the run: each near honest receiver reads its committee window.
    --
    -- It is asked only for a parent at or after the slot of the anchor block.
    (windowsRead : ∀ parentRoot parent n, anchorBlock.slot ≤ parent.slot →
      ReceiverCommitteeWindowsRead (e := e) parentRoot parent n limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ x ∈ J, ∃ m, ∃ ref finish : Slot, limit ≤ T m ∧ Ready m x ∧
      (S m x).getCurrentSlot config = .ok ref ∧ subChecked ref 1 = .ok finish)
    {u : ValidatorIndex} (caller : u ∈ J)
    -- An assumption on the run: the caller's shuffling sources advance through each near window.
    --
    -- It is asked only for a parent at or after the slot of the anchor block.
    (counts : ∀ parentRoot parent n callerHead, anchorBlock.slot ≤ parent.slot →
      NearWindowCounts (e := e) parentRoot parent u n callerHead limit)
    {events : List ℕ} {firstSlot : Slot}
    -- An assumption on the run: the first slot's epoch is after the epoch of the anchor state.
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    (upToDate : ∀ n ∈ events, Ready n u)
    -- The calls are at the starts of consecutive slots from the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      (S n u).getCurrentSlot config = .ok slot ∧ slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ T n = begin.toNat)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- Each call assumes its obligations, which no theorem derives.
    --
    -- Only the calls up to this one are read, so the run may end at this call.
    (obligations : ∀ j m input out,
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) j m input out →
      CallObligations (e := e) margin limit u optimistic m input out)
    -- The call's slot has a checked successor, whose start time is representable.
    {slot next : Slot} {following : UInt64}
    (slotOk : (S n u).getCurrentSlot config = .ok slot) (nextOk : addChecked slot 1 = .ok next)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following) :
    ((∀ w ∈ J, ∀ k hd, following.toNat ≤ T k → T k ≤ limit → Ready k w →
      (S k w).getHead config = .ok hd →
      (S k w).isAncestor ⟨hd.root, .pending⟩ ⟨after.confirmedRoot, .pending⟩ = .ok true) ∨
      HonestCollision (e := e) limit ∨ HistoricalDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreJustifiedEvidence (e := e) pre limit ∨
        HeldStateFinalityEvidence (e := e) pre limit) ∨
    -- Otherwise the new slashings near a call cost more than the margin.
    PinSlashOver (e := e) g limit margin u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys := by
  -- The other premises give the slot duration, the seed lookahead, the fork and the epoch facts.
  have slots : 0 < config.SLOT_DURATION_MS := UInt64.lt_trans (by decide) weights.slots
  have minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat := by
    rw [ringWindow.lookahead]
    decide
  have forkWindow := Config.lt_nextConsensusFork_of_pq (config := config) pq (horizon := horizon)
  have confirmationEpoch : 2 ≤ computeEpochAtSlot preset firstSlot := by
    -- The run to the anchor has left Phase 0, so the anchor is past epoch 0.
    have anchorPositive := pre.epoch_pos_of_altair genesis (Nat.le_trans (by decide) pq)
    rw [UInt64.lt_iff_toNat_lt] at anchorEpochBefore
    rw [UInt64.le_iff_toNat_le]
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt anchorPositive anchorEpochBefore)
  -- From PQ the run gives the quorum drift bound.
  have drift : QuorumDriftWithin (e := e) horizon limit :=
    e.quorumDriftWithin_of_pq pq anchored initial anchorSlot slots fit.positive genesis pre room
      forkWindow bounded
      (by have : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := exitWindow; omega)
      band (by omega) caps activation ringWindow (UInt64.lt_iff_toNat_lt.mp long) izarCap
      (by have := pqFits; rw [Nat.mul_assoc] at this; omega) delays
  -- A later attesting set lacks at most what the source shows of its core.
  have coreOmits : CoreOmitsWithin config .bls J g fork := by
    obtain rfl : fork = .pq := PinBranchDrift.eq_pq_of_le pq
    exact fun source ⟨history⟩ => PinMove.runCoreOmittedWithin_coreOmitted history genesis
      caps activation (izarCap (by decide)) ringWindow band delays
      (UInt64.lt_iff_toNat_lt.mp long) (by omega) maxAligned params
  -- No honest validator is slashed in a state that an honest store counts.
  have unslashed : HonestCountedStatesUnslashed (e := e) limit :=
    e.honestCountedStatesUnslashed slots anchored initial clean proposers
  -- A receiver after the limit is not asked about, so a late following slot is vacuous.
  by_cases late : limit < following.toNat
  · exact .inl (.inl fun _ _ _ _ low high _ _ =>
      absurd (low.trans high) (Nat.not_le_of_lt late))
  -- Otherwise the following slot starts by the limit, and the call is no later than that slot.
  have bound : T n ≤ limit :=
    (callTime_le_following atSlots calls.1 slotOk nextOk followingOk).trans (Nat.le_of_not_lt late)
  -- Without a collision of legacy keys, honest finalized checkpoints are on justified chains.
  by_cases collision : LegacyKeyCollision pre.legacyKeys
  · exact .inr (.inr collision)
  have heldEarly := e.heldStatesBeforeUpgrade_of_bounded anchored initial anchorSlot slots
    fit.positive forkWindow bounded
  rcases (e.crossStoreFinality_or_evidence anchored initial anchorSlot anchorBoundary slots bounded
      roots absent parameters genesis pre possessed heldEarly enough terminal).resolve_right
      collision with
    finality | evidence
  swap
  · exact .inl (.inr (.inr (.inr (.inl evidence))))
  -- The pin follows from the core laws and the balance drift.
  --
  -- Otherwise new slashings cost more than the margin.
  rcases walkPinned_of_pq_setting (margin := margin) (first := 0) rfl pq ringWindow anchored
      initial anchorSlot rfl anchorHeader anchorZero parameters delay long genesis pre
      possessed roots absent bounded enough terminal unslashed
      (fun a ha b hb i j ti tj => finality a ha b hb i j ti tj _ (.inl rfl)) forkWindow
      (pinCoreLedgerLaw_of_genesis caps izarCap ringWindow (by
        have := UInt64.lt_iff_toNat_lt.mp long
        simp only [UInt64.toNat_one] at this
        omega) genesis)
      (pinExitTurnoverLaw_of_run genesis ringWindow exitWindow
        (by exact UInt64.lt_iff_toNat_lt.mp long))
      (PinMove.pinBalanceDriftWithin_of_pq pq genesis anchored initial room bounded long
        exitWindow ring band withdrawDelay caps activation ringWindow delays
        (izarCap (Nat.le_trans (by decide) pq)) vector)
      caller events i with
    (pinned | over) | collision
  rotate_left
  · exact .inr (.inl over)
  · exact .inr (.inr collision)
  -- From PQ the run caps the active stake of honest checkpoint states.
  have ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) limit :=
    .of_run_of_pq anchored initial genesis pre pq caps izarCap stakeFits
  -- From PQ each gated premise applies, and no fork is from Altair up to Izar.
  rcases e.callInvariant_of_run pre possessed rfl anchorGenesis sync slots minLookahead exitWindow
      ring
      (fun _ => room) (fun _ => weights) (fun _ => .of_stakeCeiling pq ceiling)
      (fun _ => ringWindow)
      (fun _ => windowsRead)
      -- From PQ each caller's window of an epoch reads, by its block of the epoch.
      (e.callerEpochWindowsRead_of_run pq ringWindow fit (by omega) slots pre genesis anchored
        anchorSlot initial absent bounded room)
      (fun _ => counts)
      admitted half long maxAligned params votes fits prompt windows
      fit anchored anchorSlot anchorBoundary initial rfl increment bounded roots unslashed ceiling
      scoreFits parameters genesis enough terminal absent (fun _ => pinned)
      (fun _ izar => absurd pq (Nat.not_le_of_lt (Nat.lt_trans izar (by decide))))
      anchorHeader anchorZero delay byzantine (fun _ => drift) (fun _ => coreOmits)
      (fun _ => pqFits) izarCap band (by omega) (fun _ => delays) caps activation forkWindow
      included
      -- From PQ the stale-head premise is not read.
      (fun early => absurd pq (Nat.not_le_of_lt early)) reference
      caller confirmationEpoch anchorEpochBefore upToDate atSlots obligations calls bound with
      (holds | bad) | collision
  · -- The first clause of the call invariant covers the heads, whose ancestry reads their roots.
    refine .inl (.inl fun w member k hd low high ready headOk => ?_)
    rw [← Store.isAncestor_getHead_root headOk]
    exact holds.1 slot next following slotOk nextOk followingOk (T k) low
      (Nat.lt_succ_of_le high) w member k hd rfl ready headOk
  · exact .inl (.inr bad)
  · exact .inr (.inr collision)

/-- This form derives the anchor's registry room from the run from genesis.

It replaces that premise of `confirmedWalk_end_on_honest_heads_pq_of_windowsRead`.

The genesis registry plus the run's growth up to the horizon must fit the limit. -/
theorem Execution.confirmedWalk_end_on_honest_heads_pq_of_windowsRead_of_genesisRoom
    [DecidablePred (· ∈ J)]
    {Δ limit margin : ℕ} {horizon : Epoch} {anchor : Store preset fork}
    {g : ForkedBeaconState preset}
    -- PQ and every later fork.
    (pq : .pq ≤ fork)
    -- The withdrawability delays fit the upgrade to PQ, as on mainnet and minimal.
    (delays : config.UpgradeDelayFits)
    -- The run starts from genesis, verifies signatures and reaches the anchor state.
    --
    -- The signatures are BLS before PQ and leanXMSS from PQ.
    (pre : Run config .bls g ⟨fork, anchorState⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : pre.RegistrationsPossessed)
    (genesis : Genesis config .bls g)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Every honest store starts at the anchor store.
    (initial : ∀ x ∈ J, e.start x = anchor)
    -- The anchor's latest header is the anchor block's, and its state root is zero.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (sync : e.Synchronous Δ)
    (fits : DelayFits fork config genesisTimeMs Δ) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit) (fit : config.CommitteeWindowsFit preset)
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (long : 1 < preset.SLOTS_PER_EPOCH) (parameters : DirectSafety.Parameters preset)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (maxAligned : MaxEffectiveBalancesAligned preset)
    (params : IzarAlignment preset fork)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (band : preset.IncrementWithinUpwardBand) (delay : preset.InclusionDelayPositive)
    -- At depth 4 each consolidation source due by the call is inactive from fin's epoch on.
    (withdrawDelay : 3 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    -- The preset has the ring window, as mainnet and minimal do.
    (ringWindow : RingWindow preset)
    -- Four attesting sets at the PQ cap fit the window weight in a Gwei value.
    --
    -- This holds on mainnet and minimal.
    (pqFits :
      4 * preset.ATTESTING_SET_LIMIT.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat < 2 ^ 64)
    -- From Izar the cap of Izar is at least that of Electra.
    (izarCap : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- A new slashing's correlation penalty comes after the pin's window, as on both presets.
    (vector : 5 ≤ preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    -- The head weights of the configuration fit, as they do on mainnet and minimal.
    (weights : config.HeadWeightsFit preset (2 * 10 ^ 17))
    -- The genesis registry plus the run's growth up to the horizon fits the limit.
    (genesisRoom : g.state.validators.data.size +
        preset.MAX_DEPOSITS.toNat *
          (((getCurrentEpoch anchorState).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat) +
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
          max horizon.toNat (getCurrentEpoch anchorState).toNat ≤
      preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    -- An assumption on the anchor: no honest validator is slashed in its state.
    (clean : ∀ v ∈ J, (slashedFlagAt anchorState v.toNat).getD false = false)
    -- An assumption on the run: no held block has a proposer slashing of an honest validator.
    (proposers : HonestProposersNotNamed (e := e) limit)
    -- The attesting sets at the PQ cap hold at most this stake, as on mainnet and minimal.
    --
    -- With the run it bounds the active stake of honest checkpoint states.
    --
    -- From PQ that stake also bounds each weight of the weak-head test.
    (stakeFits : (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
      preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat ≤ 2 * 10 ^ 17)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- An assumption on the run: Byzantine stake is under two thirds in each vote-counting state.
    --
    -- From PQ the total is the balance of the core.
    (byzantine : ByzantineCountedStake (e := e) anchor.justifiedCheckpoint.epoch 0 limit)
    (included : TargetIncluded (e := e) limit)
    -- An assumption on the run: each near honest receiver reads its committee window.
    --
    -- It is asked only for a parent at or after the slot of the anchor block.
    (windowsRead : ∀ parentRoot parent n, anchorBlock.slot ≤ parent.slot →
      ReceiverCommitteeWindowsRead (e := e) parentRoot parent n limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ x ∈ J, ∃ m, ∃ ref finish : Slot, limit ≤ T m ∧ Ready m x ∧
      (S m x).getCurrentSlot config = .ok ref ∧ subChecked ref 1 = .ok finish)
    {u : ValidatorIndex} (caller : u ∈ J)
    -- An assumption on the run: the caller's shuffling sources advance through each near window.
    --
    -- It is asked only for a parent at or after the slot of the anchor block.
    (counts : ∀ parentRoot parent n callerHead, anchorBlock.slot ≤ parent.slot →
      NearWindowCounts (e := e) parentRoot parent u n callerHead limit)
    {events : List ℕ} {firstSlot : Slot}
    -- An assumption on the run: the first slot's epoch is after the epoch of the anchor state.
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    (upToDate : ∀ n ∈ events, Ready n u)
    -- The calls are at the starts of consecutive slots from the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      (S n u).getCurrentSlot config = .ok slot ∧ slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ T n = begin.toNat)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- Each call assumes its obligations, which no theorem derives.
    --
    -- Only the calls up to this one are read, so the run may end at this call.
    (obligations : ∀ j m input out,
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) j m input out →
      CallObligations (e := e) margin limit u optimistic m input out)
    -- The call's slot has a checked successor, whose start time is representable.
    {slot next : Slot} {following : UInt64}
    (slotOk : (S n u).getCurrentSlot config = .ok slot) (nextOk : addChecked slot 1 = .ok next)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following) :
    ((∀ w ∈ J, ∀ k hd, following.toNat ≤ T k → T k ≤ limit → Ready k w →
      (S k w).getHead config = .ok hd →
      (S k w).isAncestor ⟨hd.root, .pending⟩ ⟨after.confirmedRoot, .pending⟩ = .ok true) ∨
      HonestCollision (e := e) limit ∨ HistoricalDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreJustifiedEvidence (e := e) pre limit ∨
        HeldStateFinalityEvidence (e := e) pre limit) ∨
    -- Otherwise the new slashings near a call cost more than the margin.
    PinSlashOver (e := e) g limit margin u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys :=
  Execution.confirmedWalk_end_on_honest_heads_pq_of_windowsRead
    (room := AnchorRegistryRoom.of_genesis genesis pre fit.positive genesisRoom)
    pq delays pre possessed genesis anchorGenesis anchored anchorSlot anchorBoundary
    initial anchorHeader anchorZero sync fits admitted votes prompt windows fit exitWindow ring
    long parameters half maxAligned params increment band delay withdrawDelay caps activation
    ringWindow pqFits izarCap vector weights bounded roots absent clean proposers stakeFits
    scoreFits
    enough terminal byzantine included windowsRead reference caller counts anchorEpochBefore
    upToDate atSlots calls obligations slotOk nextOk followingOk

/-- From PQ, the root stored by an honest call lies on each up-to-date honest head.

It covers heads from the start of the call's following slot through the inclusive time limit.

The alternatives are a collision of two honest stores and four kinds of accountable-safety evidence.

A further alternative is that new slashings near a call cost more than its margin.

The theorem also covers runs with slashed core members, if each call leaves `margin` for them.

On mainnet a member slashed after the branches split costs at most 152 ETH per branch.

So a margin of 304 ETH for each such member always covers it.

If the new slashings near a call cost more than `margin`, the theorem says nothing (`PinSlashOver`).

The reserve charges an older slashing for its exit and its correlation penalty, near those only.

It charges that penalty nine times at the member's stored maximum (`pinCorrelation`).

Without a slashed core member, margin `0` is enough.

The charges for slashed members are then zero (`slashCharge_of_unslashed`).

This form then still needs `vector`, on the length of the slashings vector.

They also include two keys of the run that derive one legacy key at the upgrade to PQ.

The reserve prices core entries at up to 8,192 ETH, so a very small core leaves a call little room.

On mainnet its core charge is at most 81,920 ETH (`pinCoreCharge_mainnet_four_carry`).

The anchor may be in the first Izar epoch, and the run gives the quorum drift bound.

The pin of each call's justification follows from the run within depth 4.

The call's reserve charges what balances can move after its finalized state (`pinMoveCharge`).

If the finalized state shows very high inactivity scores, that charge can be too large for a call.

The theorem covers a call whose finalized state is at most two epochs behind it, depth 4.

Past `pinDeepLimit` (4) the reserve is three times the core, so no call passes there.

The limit stays until the charge past depth 4 is checked again (`pinDeepGuard`).

The core ledger of each branch follows from the run.

A core member that exits on a branch is outside the call's next core.

If the call's current core still holds it, the call's turnover pays for it.

If not, it costs nothing.

Within depth 4 the drift of each branch follows from the run (`pinBalanceDriftWithin_of_pq`).

The held-head advance gives each near receiver's window read and the caller's advance through it.
-/
theorem Execution.confirmedWalk_end_on_honest_heads_pq [DecidablePred (· ∈ J)]
    {Δ limit margin : ℕ} {horizon : Epoch} {anchor : Store preset fork}
    {g : ForkedBeaconState preset}
    {start : RunStart} {step : BlockStep} {limits : BlockLimits} {budget epochs lastEpoch : ℕ}
    -- PQ and every later fork.
    (pq : .pq ≤ fork)
    -- The withdrawability delays fit the upgrade to PQ, as on mainnet and minimal.
    (delays : config.UpgradeDelayFits)
    -- The run starts from genesis, verifies signatures and reaches the anchor state.
    --
    -- The signatures are BLS before PQ and leanXMSS from PQ.
    (pre : Run config .bls g ⟨fork, anchorState⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : pre.RegistrationsPossessed)
    (genesis : Genesis config .bls g)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Every honest store starts at the anchor store.
    (initial : ∀ x ∈ J, e.start x = anchor)
    -- The anchor's latest header is the anchor block's, and its state root is zero.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (sync : e.Synchronous Δ)
    (fits : DelayFits fork config genesisTimeMs Δ) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit) (fit : config.CommitteeWindowsFit preset)
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (long : 1 < preset.SLOTS_PER_EPOCH) (parameters : DirectSafety.Parameters preset)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (maxAligned : MaxEffectiveBalancesAligned preset)
    (params : IzarAlignment preset fork)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (band : preset.IncrementWithinUpwardBand) (delay : preset.InclusionDelayPositive)
    -- At depth 4 each consolidation source due by the call is inactive from fin's epoch on.
    (withdrawDelay : 3 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    -- The preset has the ring window, as mainnet and minimal do.
    (ringWindow : RingWindow preset)
    -- Four attesting sets at the PQ cap fit the window weight in a Gwei value.
    --
    -- This holds on mainnet and minimal.
    (pqFits :
      4 * preset.ATTESTING_SET_LIMIT.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat < 2 ^ 64)
    -- From Izar the cap of Izar is at least that of Electra.
    (izarCap : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- A new slashing's correlation penalty comes after the pin's window, as on both presets.
    (vector : 5 ≤ preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    -- Every state has a lawful SSZ projection, as on mainnet and minimal.
    (projection : ∀ fork, LawfulSszProjection (BeaconState preset fork))
    -- The orbit is at least as large as the slots of an epoch, as on both presets.
    (orbit : preset.SLOTS_PER_EPOCH.toNat ≤ config.ORBIT_SIZE.toNat)
    -- The increment is at most the least balance to activate, as on both presets.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The head weights of the configuration fit, as they do on mainnet and minimal.
    (weights : config.HeadWeightsFit preset (2 * 10 ^ 17))
    -- An assumption on the anchor: its registry leaves room up to the horizon.
    (room : AnchorRegistryRoom preset anchorState horizon)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    -- An assumption on the anchor: no honest validator is slashed in its state.
    (clean : ∀ v ∈ J, (slashedFlagAt anchorState v.toNat).getD false = false)
    -- An assumption on the run: no held block has a proposer slashing of an honest validator.
    (proposers : HonestProposersNotNamed (e := e) limit)
    -- The attesting sets at the PQ cap hold at most this stake, as on mainnet and minimal.
    --
    -- With the run it bounds the active stake of honest checkpoint states.
    --
    -- From PQ that stake also bounds each weight of the weak-head test.
    (stakeFits : (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
      preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat ≤ 2 * 10 ^ 17)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- An assumption on the run: Byzantine stake is under two thirds in each vote-counting state.
    --
    -- From PQ the total is the balance of the core.
    (byzantine : ByzantineCountedStake (e := e) anchor.justifiedCheckpoint.epoch 0 limit)
    (included : TargetIncluded (e := e) limit)
    -- An assumption on the run: held honest states advance through the epochs up to the horizon.
    (heldAdvance : HeldHeadAdvanceInputs (e := e) start step limits budget epochs lastEpoch horizon
      limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ x ∈ J, ∃ m, ∃ ref finish : Slot, limit ≤ T m ∧ Ready m x ∧
      (S m x).getCurrentSlot config = .ok ref ∧ subChecked ref 1 = .ok finish)
    {u : ValidatorIndex} (caller : u ∈ J)
    {events : List ℕ} {firstSlot : Slot}
    -- An assumption on the run: the first slot's epoch is after the epoch of the anchor state.
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    (upToDate : ∀ n ∈ events, Ready n u)
    -- The calls are at the starts of consecutive slots from the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      (S n u).getCurrentSlot config = .ok slot ∧ slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ T n = begin.toNat)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- Each call assumes its obligations, which no theorem derives.
    --
    -- Only the calls up to this one are read, so the run may end at this call.
    (obligations : ∀ j m input out,
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) j m input out →
      CallObligations (e := e) margin limit u optimistic m input out)
    -- The call's slot has a checked successor, whose start time is representable.
    {slot next : Slot} {following : UInt64}
    (slotOk : (S n u).getCurrentSlot config = .ok slot) (nextOk : addChecked slot 1 = .ok next)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following) :
    ((∀ w ∈ J, ∀ k hd, following.toNat ≤ T k → T k ≤ limit → Ready k w →
      (S k w).getHead config = .ok hd →
      (S k w).isAncestor ⟨hd.root, .pending⟩ ⟨after.confirmedRoot, .pending⟩ = .ok true) ∨
      HonestCollision (e := e) limit ∨ HistoricalDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreJustifiedEvidence (e := e) pre limit ∨
        HeldStateFinalityEvidence (e := e) pre limit) ∨
    -- Otherwise the new slashings near a call cost more than the margin.
    PinSlashOver (e := e) g limit margin u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys := by
  have slots : 0 < config.SLOT_DURATION_MS := UInt64.lt_trans (by decide) weights.slots
  have forkWindow := Config.lt_nextConsensusFork_of_pq (config := config) pq (horizon := horizon)
  -- The premises give what an advance reads of the preset, the configuration and the anchor.
  have setting : HeldHeadAdvanceSetting (e := e) :=
    { projection := projection
      orbit := orbit
      activationIncrement := activationIncrement
      slashingsNonzero := ⟨by omega⟩
      delays := delays
      params := params
      checksBls := rfl
      inclusion := delay.delay
      consensus := Fork.consensus_eq_self_of_pq pq
      stores := fun w member => initial w member ▸ Store.ForwardReachableWith.anchor anchored
      fresh := anchorHeader.1.trans anchorSlot }
  exact Execution.confirmedWalk_end_on_honest_heads_pq_of_windowsRead pq delays pre
    possessed genesis anchorGenesis anchored anchorSlot anchorBoundary initial anchorHeader
    anchorZero sync fits admitted votes prompt windows fit exitWindow ring long parameters half
    maxAligned params increment band delay withdrawDelay caps activation ringWindow pqFits izarCap
    vector weights room bounded roots absent clean proposers stakeFits scoreFits enough terminal
    byzantine included
    (heldAdvance.receiverCommitteeWindowsRead setting forkWindow pq ringWindow fit
      slots pre genesis anchored initial anchorSlot bounded room absent)
    reference caller
    (fun parentRoot parent n callerHead _ =>
      heldAdvance.nearWindowCounts setting forkWindow bounded caller parentRoot parent n callerHead)
    anchorEpochBefore upToDate atSlots calls obligations slotOk nextOk followingOk

/-- This form derives the anchor's registry room from the run from genesis.

It replaces that premise of `confirmedWalk_end_on_honest_heads_pq`.

The genesis registry plus the run's growth up to the horizon must fit the limit. -/
theorem Execution.confirmedWalk_end_on_honest_heads_pq_of_genesisRoom [DecidablePred (· ∈ J)]
    {Δ limit margin : ℕ} {horizon : Epoch} {anchor : Store preset fork}
    {g : ForkedBeaconState preset}
    {start : RunStart} {step : BlockStep} {limits : BlockLimits} {budget epochs lastEpoch : ℕ}
    -- PQ and every later fork.
    (pq : .pq ≤ fork)
    -- The withdrawability delays fit the upgrade to PQ, as on mainnet and minimal.
    (delays : config.UpgradeDelayFits)
    -- The run starts from genesis, verifies signatures and reaches the anchor state.
    --
    -- The signatures are BLS before PQ and leanXMSS from PQ.
    (pre : Run config .bls g ⟨fork, anchorState⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : pre.RegistrationsPossessed)
    (genesis : Genesis config .bls g)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch preset anchorBlock.slot = .ok true)
    -- Every honest store starts at the anchor store.
    (initial : ∀ x ∈ J, e.start x = anchor)
    -- The anchor's latest header is the anchor block's, and its state root is zero.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    (sync : e.Synchronous Δ)
    (fits : DelayFits fork config genesisTimeMs Δ) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit) (fit : config.CommitteeWindowsFit preset)
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (long : 1 < preset.SLOTS_PER_EPOCH) (parameters : DirectSafety.Parameters preset)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (maxAligned : MaxEffectiveBalancesAligned preset)
    (params : IzarAlignment preset fork)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (band : preset.IncrementWithinUpwardBand) (delay : preset.InclusionDelayPositive)
    -- At depth 4 each consolidation source due by the call is inactive from fin's epoch on.
    (withdrawDelay : 3 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    -- The preset has the ring window, as mainnet and minimal do.
    (ringWindow : RingWindow preset)
    -- Four attesting sets at the PQ cap fit the window weight in a Gwei value.
    --
    -- This holds on mainnet and minimal.
    (pqFits :
      4 * preset.ATTESTING_SET_LIMIT.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat < 2 ^ 64)
    -- From Izar the cap of Izar is at least that of Electra.
    (izarCap : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- A new slashing's correlation penalty comes after the pin's window, as on both presets.
    (vector : 5 ≤ preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    -- Every state has a lawful SSZ projection, as on mainnet and minimal.
    (projection : ∀ fork, LawfulSszProjection (BeaconState preset fork))
    -- The orbit is at least as large as the slots of an epoch, as on both presets.
    (orbit : preset.SLOTS_PER_EPOCH.toNat ≤ config.ORBIT_SIZE.toNat)
    -- The increment is at most the least balance to activate, as on both presets.
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    -- The head weights of the configuration fit, as they do on mainnet and minimal.
    (weights : config.HeadWeightsFit preset (2 * 10 ^ 17))
    -- The genesis registry plus the run's growth up to the horizon fits the limit.
    (genesisRoom : g.state.validators.data.size +
        preset.MAX_DEPOSITS.toNat *
          (((getCurrentEpoch anchorState).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat) +
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
          max horizon.toNat (getCurrentEpoch anchorState).toNat ≤
      preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    -- An assumption on the anchor: no honest validator is slashed in its state.
    (clean : ∀ v ∈ J, (slashedFlagAt anchorState v.toNat).getD false = false)
    -- An assumption on the run: no held block has a proposer slashing of an honest validator.
    (proposers : HonestProposersNotNamed (e := e) limit)
    -- The attesting sets at the PQ cap hold at most this stake, as on mainnet and minimal.
    --
    -- With the run it bounds the active stake of honest checkpoint states.
    --
    -- From PQ that stake also bounds each weight of the weak-head test.
    (stakeFits : (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
      preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat ≤ 2 * 10 ^ 17)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- An assumption on the run: Byzantine stake is under two thirds in each vote-counting state.
    --
    -- From PQ the total is the balance of the core.
    (byzantine : ByzantineCountedStake (e := e) anchor.justifiedCheckpoint.epoch 0 limit)
    (included : TargetIncluded (e := e) limit)
    -- An assumption on the run: held honest states advance through the epochs up to the horizon.
    (heldAdvance : HeldHeadAdvanceInputs (e := e) start step limits budget epochs lastEpoch horizon
      limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ x ∈ J, ∃ m, ∃ ref finish : Slot, limit ≤ T m ∧ Ready m x ∧
      (S m x).getCurrentSlot config = .ok ref ∧ subChecked ref 1 = .ok finish)
    {u : ValidatorIndex} (caller : u ∈ J)
    {events : List ℕ} {firstSlot : Slot}
    -- An assumption on the run: the first slot's epoch is after the epoch of the anchor state.
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot preset firstSlot)
    (upToDate : ∀ n ∈ events, Ready n u)
    -- The calls are at the starts of consecutive slots from the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      (S n u).getCurrentSlot config = .ok slot ∧ slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ T n = begin.toNat)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- Each call assumes its obligations, which no theorem derives.
    --
    -- Only the calls up to this one are read, so the run may end at this call.
    (obligations : ∀ j m input out,
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) j m input out →
      CallObligations (e := e) margin limit u optimistic m input out)
    -- The call's slot has a checked successor, whose start time is representable.
    {slot next : Slot} {following : UInt64}
    (slotOk : (S n u).getCurrentSlot config = .ok slot) (nextOk : addChecked slot 1 = .ok next)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following) :
    ((∀ w ∈ J, ∀ k hd, following.toNat ≤ T k → T k ≤ limit → Ready k w →
      (S k w).getHead config = .ok hd →
      (S k w).isAncestor ⟨hd.root, .pending⟩ ⟨after.confirmedRoot, .pending⟩ = .ok true) ∨
      HonestCollision (e := e) limit ∨ HistoricalDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreJustifiedEvidence (e := e) pre limit ∨
        HeldStateFinalityEvidence (e := e) pre limit) ∨
    -- Otherwise the new slashings near a call cost more than the margin.
    PinSlashOver (e := e) g limit margin u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys :=
  Execution.confirmedWalk_end_on_honest_heads_pq
    (room := AnchorRegistryRoom.of_genesis genesis pre fit.positive genesisRoom)
    pq delays pre possessed genesis anchorGenesis anchored anchorSlot anchorBoundary
    initial anchorHeader anchorZero sync fits admitted votes prompt windows fit exitWindow ring
    long parameters half maxAligned params increment band delay withdrawDelay caps activation
    ringWindow pqFits izarCap vector projection orbit activationIncrement weights bounded roots
    absent clean proposers stakeFits scoreFits enough terminal byzantine included heldAdvance
    reference
    caller anchorEpochBefore upToDate atSlots calls obligations slotOk nextOk followingOk
end

/-! ## The delay bound on mainnet and minimal -/

/-- A delay fits if the attestation deadline plus the delay is below the slot duration. -/
theorem delayFits_of_lt {Δ : ℕ} {due : UInt64}
    -- The attestation deadline computes, as an offset into the slot.
    (dueOk : getAttestationDueMs config fork = .ok due)
    -- A vote sent at that deadline, delayed by `Δ`, arrives within the slot.
    (small : due.toNat + Δ < config.SLOT_DURATION_MS.toNat) :
    DelayFits fork config genesisTimeMs Δ := by
  refine ⟨⟨due, dueOk⟩, fun slot next start due' following nextOk startOk dueOk' followingOk => ?_⟩
  obtain rfl : due = due' := Except.ok.inj (dueOk.symm.trans dueOk')
  have nextEq := (addChecked_ok_iff.mp nextOk).2
  simp only [computeTimeAtSlotMs, bind_ok_iff, addChecked_ok_iff, mulChecked_ok_iff]
    at startOk followingOk
  obtain ⟨offset, ⟨-, offsetEq⟩, -, startEq⟩ := startOk
  obtain ⟨offset', ⟨-, offsetEq'⟩, -, followingEq⟩ := followingOk
  rw [nextEq, UInt64.toNat_one, Nat.add_mul, Nat.one_mul] at offsetEq'
  omega

/-- On a scheduled mainnet configuration, from Gloas, a delay below 9 seconds fits.

Attestations are due 3 seconds into a slot of 12 seconds. -/
theorem _root_.EthLib.Consensus.Config.ScheduledFrom.delayFits_mainnet {Δ : ℕ}
    (scheduled : config.ScheduledFrom Config.mainnet) (gloas : .glamsterdam ≤ fork)
    (small : Δ < 9000) : DelayFits fork config genesisTimeMs Δ := by
  obtain ⟨-, -, _, _, _, _, _, _, _, _, _, rfl⟩ := scheduled
  refine delayFits_of_lt (due := 3000) ?_ ?_
  · rw [getAttestationDueMs, ite_eq_left gloas]
    exact getSlotComponentDurationMs_ok_iff.mpr (by dsimp only [Config.withForkEpochs]; decide)
  · have slot : Config.mainnet.SLOT_DURATION_MS.toNat = 12000 := by decide
    have due : (3000 : UInt64).toNat = 3000 := rfl
    dsimp only [Config.withForkEpochs]
    omega

/-- On a scheduled minimal configuration, from Gloas, a delay below 4.5 seconds fits.

Attestations are due 1.5 seconds into a slot of 6 seconds. -/
theorem _root_.EthLib.Consensus.Config.ScheduledFrom.delayFits_minimal {Δ : ℕ}
    (scheduled : config.ScheduledFrom Config.minimal) (gloas : .glamsterdam ≤ fork)
    (small : Δ < 4500) : DelayFits fork config genesisTimeMs Δ := by
  obtain ⟨-, -, _, _, _, _, _, _, _, _, _, rfl⟩ := scheduled
  refine delayFits_of_lt (due := 1500) ?_ ?_
  · rw [getAttestationDueMs, ite_eq_left gloas]
    exact getSlotComponentDurationMs_ok_iff.mpr (by dsimp only [Config.withForkEpochs]; decide)
  · have slot : Config.minimal.SLOT_DURATION_MS.toNat = 6000 := by decide
    have due : (1500 : UInt64).toNat = 1500 := rfl
    dsimp only [Config.withForkEpochs]
    omega

section
variable {sources : BlockSources Preset.mainnet fork}
  {anchorState : BeaconState Preset.mainnet fork} {anchorBlock : BeaconBlock Preset.mainnet fork}
  {assignment : Assignment Preset.mainnet}
  {e : Execution (honestForkChoice config .bls sources anchorState anchorBlock assignment
    genesisTimeMs) J}
  {optimistic : ℕ → OptimisticStore Preset.mainnet fork}

set_option hygiene false
local notation "S" i:arg x:arg => ((e.world i).state x)
local notation "T" i:arg => ((e.world i).time)
local notation "Ready" i:arg x:arg =>
  UpToDate config .bls sources (T i) ((e.world i).view x) (S i x)

/-- On mainnet, from PQ the root stored by an honest call lies on each up-to-date honest head.

The preset and the configuration give every network setting that the form at every preset asks for.

The theorem also covers runs with slashed core members, if each call leaves `margin` for them.

On mainnet a member slashed after the branches split costs at most 152 ETH per branch.

So a margin of 304 ETH for each such member always covers it.

If the new slashings near a call cost more than `margin`, the theorem says nothing (`PinSlashOver`).

The reserve charges an older slashing for its exit and its correlation penalty, near those only.

It charges that penalty nine times at the member's stored maximum (`pinCorrelation`).

Without one, margin `0` gives the uncharged statement, with `PinCoreSlashed` as its alternative.

That is `confirmedWalk_mainnet_windowsRead_uncharged`.

The other premises are those of the `windowsRead` form at every preset that are about the run.

The alternatives are the same. -/
theorem Execution.confirmedWalk_end_on_honest_heads_pq_mainnet_of_windowsRead
    [DecidablePred (· ∈ J)]
    {Δ limit margin : ℕ} {horizon : Epoch} {anchor : Store Preset.mainnet fork}
    {g : ForkedBeaconState Preset.mainnet}
    -- A configuration that is mainnet with a finite, ordered fork schedule.
    (scheduled : config.ScheduledFrom Config.mainnet)
    -- PQ and every later fork.
    (pq : .pq ≤ fork)
    -- The run starts from genesis, verifies signatures and reaches the anchor state.
    --
    -- The signatures are BLS before PQ and leanXMSS from PQ.
    (pre : Run config .bls g ⟨fork, anchorState⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : pre.RegistrationsPossessed)
    (genesis : Genesis config .bls g)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true)
    -- Every honest store starts at the anchor store.
    (initial : ∀ x ∈ J, e.start x = anchor)
    -- The anchor's latest header is the anchor block's, and its state root is zero.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- Messages arrive within `Δ` milliseconds.
    --
    -- So a vote sent when attestations are due arrives before the next slot starts.
    (sync : e.Synchronous Δ) (delaySmall : Δ < 9000) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit)
    -- An assumption on the anchor: its registry leaves room up to the horizon.
    (room : AnchorRegistryRoom Preset.mainnet anchorState horizon)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    -- An assumption on the anchor: no honest validator is slashed in its state.
    (clean : ∀ v ∈ J, (slashedFlagAt anchorState v.toNat).getD false = false)
    -- An assumption on the run: no held block has a proposer slashing of an honest validator.
    (proposers : HonestProposersNotNamed (e := e) limit)
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- An assumption on the run: Byzantine stake is under two thirds in each vote-counting state.
    --
    -- From PQ the total is the balance of the core.
    (byzantine : ByzantineCountedStake (e := e) anchor.justifiedCheckpoint.epoch 0 limit)
    (included : TargetIncluded (e := e) limit)
    -- An assumption on the run: each near honest receiver reads its committee window.
    --
    -- It is asked only for a parent at or after the slot of the anchor block.
    (windowsRead : ∀ parentRoot parent n, anchorBlock.slot ≤ parent.slot →
      ReceiverCommitteeWindowsRead (e := e) parentRoot parent n limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ x ∈ J, ∃ m, ∃ ref finish : Slot, limit ≤ T m ∧ Ready m x ∧
      (S m x).getCurrentSlot config = .ok ref ∧ subChecked ref 1 = .ok finish)
    {u : ValidatorIndex} (caller : u ∈ J)
    -- An assumption on the run: the caller's shuffling sources advance through each near window.
    --
    -- It is asked only for a parent at or after the slot of the anchor block.
    (counts : ∀ parentRoot parent n callerHead, anchorBlock.slot ≤ parent.slot →
      NearWindowCounts (e := e) parentRoot parent u n callerHead limit)
    {events : List ℕ} {firstSlot : Slot}
    -- An assumption on the run: the first slot's epoch is after the epoch of the anchor state.
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot Preset.mainnet firstSlot)
    (upToDate : ∀ n ∈ events, Ready n u)
    -- The calls are at the starts of consecutive slots from the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      (S n u).getCurrentSlot config = .ok slot ∧ slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ T n = begin.toNat)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- Each call assumes its obligations, which no theorem derives.
    --
    -- Only the calls up to this one are read, so the run may end at this call.
    (obligations : ∀ j m input out,
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) j m input out →
      CallObligations (e := e) margin limit u optimistic m input out)
    -- The call's slot has a checked successor, whose start time is representable.
    {slot next : Slot} {following : UInt64}
    (slotOk : (S n u).getCurrentSlot config = .ok slot)
    (nextOk : addChecked slot 1 = .ok next)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following) :
    ((∀ w ∈ J, ∀ k hd, following.toNat ≤ T k → T k ≤ limit → Ready k w →
      (S k w).getHead config = .ok hd →
      (S k w).isAncestor ⟨hd.root, .pending⟩ ⟨after.confirmedRoot, .pending⟩ = .ok true) ∨
      HonestCollision (e := e) limit ∨ HistoricalDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreJustifiedEvidence (e := e) pre limit ∨
        HeldStateFinalityEvidence (e := e) pre limit) ∨
    -- Otherwise the new slashings near a call cost more than the margin.
    PinSlashOver (e := e) g limit margin u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys := by
  have fits := scheduled.delayFits_mainnet (genesisTimeMs := genesisTimeMs)
    (Nat.le_trans (by decide) pq) delaySmall
  have half := scheduled.byzantineThreshold_le_half_mainnet
  have withdrawDelay := scheduled.withdrawabilityDelay_ge_three_mainnet
  -- Every fact read about the configuration reads no fork epoch, so it holds for the member.
  obtain ⟨-, -, _, _, _, _, _, _, _, _, _, rfl⟩ := scheduled
  have fit := Config.committeeWindowsFit_mainnet
  exact Execution.confirmedWalk_end_on_honest_heads_pq_of_windowsRead pq
    (by exact ⟨Config.upgradeDelayFits_mainnet.1, Config.upgradeDelayFits_mainnet.2⟩)
    pre possessed genesis anchorGenesis anchored anchorSlot anchorBoundary initial anchorHeader
    anchorZero sync fits admitted votes prompt windows
    ⟨fit.1, fit.2, fit.3, fit.4, fit.5, fit.6⟩
    Preset.seedLookaheadAtLeastThree_mainnet minSeedLookahead_add_three_lt_mainnet
    Preset.one_lt_slotsPerEpoch_mainnet DirectSafety.Parameters.mainnet half
    maxEffectiveBalancesAligned_mainnet (fun _ => ⟨by decide, by decide⟩)
    Preset.increment_mod_hundred_mainnet Preset.incrementWithinUpwardBand_mainnet
    Preset.inclusionDelayPositive_mainnet withdrawDelay CapOrder.mainnet
    ActivationWithinMaxEffective.mainnet RingWindow.mainnet windowVoterStakeFits_mainnet (fun _ =>
    Preset.electraCap_le_izarCap_mainnet) Preset.slashingsVector_ge_five_mainnet
    ⟨Config.headWeightsFit_mainnet.1, Config.headWeightsFit_mainnet.2⟩ room bounded roots absent
    clean proposers checkpointStakeFits_mainnet ⟨Config.proposerScoreFits_mainnet.1,
    Config.proposerScoreFits_mainnet.2⟩ enough terminal byzantine included windowsRead reference
    caller counts anchorEpochBefore upToDate atSlots calls obligations slotOk nextOk followingOk

/-- This form derives the anchor's registry room from the run from genesis.

It replaces that premise of `confirmedWalk_end_on_honest_heads_pq_mainnet_of_windowsRead`.

The genesis registry has at most `2^20` validators.

The anchor's epoch is at most the horizon, which is below `2^30` epochs. -/
theorem Execution.confirmedWalk_end_on_honest_heads_pq_mainnet_of_windowsRead_of_genesisRoom
    [DecidablePred (· ∈ J)]
    {Δ limit margin : ℕ} {horizon : Epoch} {anchor : Store Preset.mainnet fork}
    {g : ForkedBeaconState Preset.mainnet}
    -- A configuration that is mainnet with a finite, ordered fork schedule.
    (scheduled : config.ScheduledFrom Config.mainnet)
    -- PQ and every later fork.
    (pq : .pq ≤ fork)
    -- The run starts from genesis, verifies signatures and reaches the anchor state.
    --
    -- The signatures are BLS before PQ and leanXMSS from PQ.
    (pre : Run config .bls g ⟨fork, anchorState⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : pre.RegistrationsPossessed)
    (genesis : Genesis config .bls g)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true)
    -- Every honest store starts at the anchor store.
    (initial : ∀ x ∈ J, e.start x = anchor)
    -- The anchor's latest header is the anchor block's, and its state root is zero.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- Messages arrive within `Δ` milliseconds.
    --
    -- So a vote sent when attestations are due arrives before the next slot starts.
    (sync : e.Synchronous Δ) (delaySmall : Δ < 9000) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit)
    -- The genesis registry has at most `2^20` validators.
    (genesisSize : g.state.validators.data.size ≤ 2 ^ 20)
    -- The anchor is within the horizon, which is below `2^30` epochs.
    (anchorWithin : getCurrentEpoch anchorState ≤ horizon) (small : horizon.toNat < 2 ^ 30)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    -- An assumption on the anchor: no honest validator is slashed in its state.
    (clean : ∀ v ∈ J, (slashedFlagAt anchorState v.toNat).getD false = false)
    -- An assumption on the run: no held block has a proposer slashing of an honest validator.
    (proposers : HonestProposersNotNamed (e := e) limit)
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- An assumption on the run: Byzantine stake is under two thirds in each vote-counting state.
    --
    -- From PQ the total is the balance of the core.
    (byzantine : ByzantineCountedStake (e := e) anchor.justifiedCheckpoint.epoch 0 limit)
    (included : TargetIncluded (e := e) limit)
    -- An assumption on the run: each near honest receiver reads its committee window.
    --
    -- It is asked only for a parent at or after the slot of the anchor block.
    (windowsRead : ∀ parentRoot parent n, anchorBlock.slot ≤ parent.slot →
      ReceiverCommitteeWindowsRead (e := e) parentRoot parent n limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ x ∈ J, ∃ m, ∃ ref finish : Slot, limit ≤ T m ∧ Ready m x ∧
      (S m x).getCurrentSlot config = .ok ref ∧ subChecked ref 1 = .ok finish)
    {u : ValidatorIndex} (caller : u ∈ J)
    -- An assumption on the run: the caller's shuffling sources advance through each near window.
    --
    -- It is asked only for a parent at or after the slot of the anchor block.
    (counts : ∀ parentRoot parent n callerHead, anchorBlock.slot ≤ parent.slot →
      NearWindowCounts (e := e) parentRoot parent u n callerHead limit)
    {events : List ℕ} {firstSlot : Slot}
    -- An assumption on the run: the first slot's epoch is after the epoch of the anchor state.
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot Preset.mainnet firstSlot)
    (upToDate : ∀ n ∈ events, Ready n u)
    -- The calls are at the starts of consecutive slots from the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      (S n u).getCurrentSlot config = .ok slot ∧ slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ T n = begin.toNat)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- Each call assumes its obligations, which no theorem derives.
    --
    -- Only the calls up to this one are read, so the run may end at this call.
    (obligations : ∀ j m input out,
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) j m input out →
      CallObligations (e := e) margin limit u optimistic m input out)
    -- The call's slot has a checked successor, whose start time is representable.
    {slot next : Slot} {following : UInt64}
    (slotOk : (S n u).getCurrentSlot config = .ok slot)
    (nextOk : addChecked slot 1 = .ok next)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following) :
    ((∀ w ∈ J, ∀ k hd, following.toNat ≤ T k → T k ≤ limit → Ready k w →
      (S k w).getHead config = .ok hd →
      (S k w).isAncestor ⟨hd.root, .pending⟩ ⟨after.confirmedRoot, .pending⟩ = .ok true) ∨
      HonestCollision (e := e) limit ∨ HistoricalDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreJustifiedEvidence (e := e) pre limit ∨
        HeldStateFinalityEvidence (e := e) pre limit) ∨
    -- Otherwise the new slashings near a call cost more than the margin.
    PinSlashOver (e := e) g limit margin u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys :=
  Execution.confirmedWalk_end_on_honest_heads_pq_mainnet_of_windowsRead
    (room := AnchorRegistryRoom.of_genesis_mainnet genesis pre genesisSize anchorWithin small)
    scheduled pq pre possessed genesis anchorGenesis anchored anchorSlot anchorBoundary
    initial anchorHeader anchorZero sync delaySmall admitted votes prompt windows bounded roots
    absent clean proposers enough terminal byzantine included windowsRead reference caller counts
    anchorEpochBefore upToDate atSlots calls obligations slotOk nextOk followingOk

/-- On mainnet, from PQ the root stored by an honest call lies on each up-to-date honest head.

The preset and the configuration give every network setting that the form at every preset asks for.

Each near honest receiver reads its committee window, by the held-head advance.

The theorem also covers runs with slashed core members, if each call leaves `margin` for them.

On mainnet a member slashed after the branches split costs at most 152 ETH per branch.

So a margin of 304 ETH for each such member always covers it.

If the new slashings near a call cost more than `margin`, the theorem says nothing (`PinSlashOver`).

The reserve charges an older slashing for its exit and its correlation penalty, near those only.

It charges that penalty nine times at the member's stored maximum (`pinCorrelation`).

Without one, margin `0` gives the uncharged statement, with `PinCoreSlashed` as its alternative.

That is `confirmedWalk_mainnet_uncharged`.

The other premises are those of the theorem at every preset that are about the run.

The alternatives are the same. -/
theorem Execution.confirmedWalk_end_on_honest_heads_pq_mainnet [DecidablePred (· ∈ J)]
    {Δ limit margin : ℕ} {horizon : Epoch} {anchor : Store Preset.mainnet fork}
    {g : ForkedBeaconState Preset.mainnet}
    {start : RunStart} {step : BlockStep} {limits : BlockLimits} {budget epochs lastEpoch : ℕ}
    -- A configuration that is mainnet with a finite, ordered fork schedule.
    (scheduled : config.ScheduledFrom Config.mainnet)
    -- PQ and every later fork.
    (pq : .pq ≤ fork)
    -- The run starts from genesis, verifies signatures and reaches the anchor state.
    --
    -- The signatures are BLS before PQ and leanXMSS from PQ.
    (pre : Run config .bls g ⟨fork, anchorState⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : pre.RegistrationsPossessed)
    (genesis : Genesis config .bls g)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true)
    -- Every honest store starts at the anchor store.
    (initial : ∀ x ∈ J, e.start x = anchor)
    -- The anchor's latest header is the anchor block's, and its state root is zero.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- Messages arrive within `Δ` milliseconds.
    --
    -- So a vote sent when attestations are due arrives before the next slot starts.
    (sync : e.Synchronous Δ) (delaySmall : Δ < 9000) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit)
    -- An assumption on the anchor: its registry leaves room up to the horizon.
    (room : AnchorRegistryRoom Preset.mainnet anchorState horizon)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    -- An assumption on the anchor: no honest validator is slashed in its state.
    (clean : ∀ v ∈ J, (slashedFlagAt anchorState v.toNat).getD false = false)
    -- An assumption on the run: no held block has a proposer slashing of an honest validator.
    (proposers : HonestProposersNotNamed (e := e) limit)
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- An assumption on the run: Byzantine stake is under two thirds in each vote-counting state.
    --
    -- From PQ the total is the balance of the core.
    (byzantine : ByzantineCountedStake (e := e) anchor.justifiedCheckpoint.epoch 0 limit)
    (included : TargetIncluded (e := e) limit)
    -- An assumption on the run: held honest states advance through the epochs up to the horizon.
    (heldAdvance : HeldHeadAdvanceInputs (e := e) start step limits budget epochs lastEpoch horizon
      limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ x ∈ J, ∃ m, ∃ ref finish : Slot, limit ≤ T m ∧ Ready m x ∧
      (S m x).getCurrentSlot config = .ok ref ∧ subChecked ref 1 = .ok finish)
    {u : ValidatorIndex} (caller : u ∈ J)
    {events : List ℕ} {firstSlot : Slot}
    -- An assumption on the run: the first slot's epoch is after the epoch of the anchor state.
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot Preset.mainnet firstSlot)
    (upToDate : ∀ n ∈ events, Ready n u)
    -- The calls are at the starts of consecutive slots from the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      (S n u).getCurrentSlot config = .ok slot ∧ slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ T n = begin.toNat)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- Each call assumes its obligations, which no theorem derives.
    --
    -- Only the calls up to this one are read, so the run may end at this call.
    (obligations : ∀ j m input out,
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) j m input out →
      CallObligations (e := e) margin limit u optimistic m input out)
    -- The call's slot has a checked successor, whose start time is representable.
    {slot next : Slot} {following : UInt64}
    (slotOk : (S n u).getCurrentSlot config = .ok slot)
    (nextOk : addChecked slot 1 = .ok next)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following) :
    ((∀ w ∈ J, ∀ k hd, following.toNat ≤ T k → T k ≤ limit → Ready k w →
      (S k w).getHead config = .ok hd →
      (S k w).isAncestor ⟨hd.root, .pending⟩ ⟨after.confirmedRoot, .pending⟩ = .ok true) ∨
      HonestCollision (e := e) limit ∨ HistoricalDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreJustifiedEvidence (e := e) pre limit ∨
        HeldStateFinalityEvidence (e := e) pre limit) ∨
    -- Otherwise the new slashings near a call cost more than the margin.
    PinSlashOver (e := e) g limit margin u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys := by
  have slots : 0 < config.SLOT_DURATION_MS := scheduled.slotDuration_pos_mainnet
  have forkWindow := Config.lt_nextConsensusFork_of_pq (config := config) pq (horizon := horizon)
  obtain ⟨delays, fit, orbit⟩ : config.UpgradeDelayFits ∧
      config.CommitteeWindowsFit Preset.mainnet ∧
      Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ config.ORBIT_SIZE.toNat := by
    obtain ⟨-, -, _, _, _, _, _, _, _, _, _, rfl⟩ := scheduled
    have fit := Config.committeeWindowsFit_mainnet
    exact ⟨⟨Config.upgradeDelayFits_mainnet.1, Config.upgradeDelayFits_mainnet.2⟩,
      ⟨fit.1, fit.2, fit.3, fit.4, fit.5, fit.6⟩, orbitFillsSlots_mainnet⟩
  -- The premises give what an advance reads of the preset, the configuration and the anchor.
  have setting : HeldHeadAdvanceSetting (e := e) :=
    { projection := fun _ => inferInstance
      orbit := orbit
      activationIncrement := Preset.increment_le_minActivationBalance_mainnet
      slashingsNonzero := inferInstance
      delays := delays
      params := fun _ => ⟨by decide, by decide⟩
      checksBls := rfl
      inclusion := Preset.inclusionDelayPositive_mainnet.delay
      consensus := Fork.consensus_eq_self_of_pq pq
      stores := fun w member => initial w member ▸ Store.ForwardReachableWith.anchor anchored
      fresh := anchorHeader.1.trans anchorSlot }
  exact Execution.confirmedWalk_end_on_honest_heads_pq_mainnet_of_windowsRead scheduled pq
    pre possessed genesis anchorGenesis anchored anchorSlot anchorBoundary initial anchorHeader
    anchorZero sync delaySmall admitted votes prompt windows room bounded roots absent clean
    proposers
    enough terminal byzantine included
    (heldAdvance.receiverCommitteeWindowsRead setting forkWindow pq RingWindow.mainnet fit
      slots pre genesis anchored initial anchorSlot bounded room absent)
    reference caller
    (fun parentRoot parent n callerHead _ =>
      heldAdvance.nearWindowCounts setting forkWindow bounded caller parentRoot parent n callerHead)
    anchorEpochBefore upToDate atSlots calls obligations slotOk nextOk followingOk

/-- **This form asks a number of each confirmed root in place of `RunDriftReserve`.**

Each walked member's excess has to be at least `driftBound`, which the source and `J` give.

It also derives the anchor's registry room from the run from genesis.

The rest is as in `confirmedWalk_end_on_honest_heads_pq_mainnet`.

`CallObligationsPriced.obligations` gives the same for every other form from PQ. -/
theorem Execution.confirmedWalk_end_on_honest_heads_pq_mainnet_of_driftBound
    [DecidablePred (· ∈ J)]
    {Δ limit margin : ℕ} {horizon : Epoch} {anchor : Store Preset.mainnet fork}
    {g : ForkedBeaconState Preset.mainnet}
    {start : RunStart} {step : BlockStep} {limits : BlockLimits} {budget epochs lastEpoch : ℕ}
    -- A configuration that is mainnet with a finite, ordered fork schedule.
    (scheduled : config.ScheduledFrom Config.mainnet)
    -- PQ and every later fork.
    (pq : .pq ≤ fork)
    -- The run starts from genesis, verifies signatures and reaches the anchor state.
    --
    -- The signatures are BLS before PQ and leanXMSS from PQ.
    (pre : Run config .bls g ⟨fork, anchorState⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : pre.RegistrationsPossessed)
    (genesis : Genesis config .bls g)
    -- The anchor state has the genesis time of the run.
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    -- The fork-choice store built from the anchor is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- That slot starts an epoch.
    (anchorBoundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true)
    -- Every honest store starts at the anchor store.
    (initial : ∀ x ∈ J, e.start x = anchor)
    -- The anchor's latest header is the anchor block's, and its state root is zero.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- Its state root is zero.
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- Messages arrive within `Δ` milliseconds.
    --
    -- So a vote sent when attestations are due arrives before the next slot starts.
    (sync : e.Synchronous Δ) (delaySmall : Δ < 9000) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit)
    -- The genesis registry has at most `2^20` validators, and the horizon is below `2^30` epochs.
    (genesisSize : g.state.validators.data.size ≤ 2 ^ 20) (small : horizon.toNat < 2 ^ 30)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    -- An assumption on the anchor: no honest validator is slashed in its state.
    (clean : ∀ v ∈ J, (slashedFlagAt anchorState v.toNat).getD false = false)
    -- An assumption on the run: no held block has a proposer slashing of an honest validator.
    (proposers : HonestProposersNotNamed (e := e) limit)
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- An assumption on the run: Byzantine stake is under two thirds in each vote-counting state.
    --
    -- From PQ the total is the balance of the core.
    (byzantine : ByzantineCountedStake (e := e) anchor.justifiedCheckpoint.epoch 0 limit)
    (included : TargetIncluded (e := e) limit)
    -- An assumption on the run: held honest states advance through the epochs up to the horizon.
    (heldAdvance : HeldHeadAdvanceInputs (e := e) start step limits budget epochs lastEpoch horizon
      limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ x ∈ J, ∃ m, ∃ ref finish : Slot, limit ≤ T m ∧ Ready m x ∧
      (S m x).getCurrentSlot config = .ok ref ∧ subChecked ref 1 = .ok finish)
    -- The caller is honest.
    {u : ValidatorIndex} (caller : u ∈ J)
    {events : List ℕ} {firstSlot : Slot}
    -- An assumption on the run: the first slot's epoch is after the epoch of the anchor state.
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot Preset.mainnet firstSlot)
    -- The caller is up to date at each call.
    (upToDate : ∀ n ∈ events, Ready n u)
    -- The calls are at the starts of consecutive slots from the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      (S n u).getCurrentSlot config = .ok slot ∧ slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ T n = begin.toNat)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- Each call assumes its obligations, with an excess of at least `driftBound` at each member.
    --
    -- Only the calls up to this one are read, so the run may end at this call.
    (obligations : ∀ j m input out,
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) j m input out →
      CallObligationsPriced (e := e) margin limit u optimistic m input out)
    -- The call's slot has a checked successor, whose start time is representable.
    {slot next : Slot} {following : UInt64}
    -- The caller's slot at the call is `slot`.
    (slotOk : (S n u).getCurrentSlot config = .ok slot)
    -- The slot after it is `next`.
    (nextOk : addChecked slot 1 = .ok next)
    -- That slot starts at `following`.
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following) :
    -- From then on each up-to-date honest head has the root, or there is evidence.
    ((∀ w ∈ J, ∀ k hd, following.toNat ≤ T k → T k ≤ limit → Ready k w →
      (S k w).getHead config = .ok hd →
      (S k w).isAncestor ⟨hd.root, .pending⟩ ⟨after.confirmedRoot, .pending⟩ = .ok true) ∨
      HonestCollision (e := e) limit ∨ HistoricalDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreJustifiedEvidence (e := e) pre limit ∨
        HeldStateFinalityEvidence (e := e) pre limit) ∨
    -- Otherwise the new slashings near a call cost more than the margin.
    PinSlashOver (e := e) g limit margin u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys := by
  -- A receiver after the limit is not asked about, so a late following slot is vacuous.
  by_cases late : limit < following.toNat
  · exact .inl (.inl fun _ _ _ _ low high _ _ =>
      absurd (low.trans high) (Nat.not_le_of_lt late))
  -- Otherwise the call is by the limit, so its epoch is within the horizon.
  have bound : T n ≤ limit :=
    (callTime_le_following atSlots calls.1 slotOk nextOk followingOk).trans (Nat.le_of_not_lt late)
  obtain ⟨called, -, calledOk, calledAt, -, -⟩ := atSlots i n calls.1
  -- The anchor is before the first call's epoch, so it is within the horizon too.
  have anchorWithin : getCurrentEpoch anchorState ≤ horizon := by
    have within := bounded u caller n (computeEpochAtSlot Preset.mainnet called) bound
      (by simp [Store.getCurrentStoreEpoch, calledOk, bind, Except.bind, pure, Except.pure])
    refine UInt64.le_trans (UInt64.le_of_lt anchorEpochBefore) (UInt64.le_trans ?_ within)
    rw [UInt64.le_iff_toNat_le]
    exact epoch_le_of_slot_le _ _ (by omega)
  have room : AnchorRegistryRoom Preset.mainnet anchorState horizon :=
    .of_genesis_mainnet genesis pre genesisSize anchorWithin small
  have delays : config.UpgradeDelayFits := by
    obtain ⟨-, -, _, _, _, _, _, _, _, _, _, rfl⟩ := scheduled
    exact ⟨Config.upgradeDelayFits_mainnet.1, Config.upgradeDelayFits_mainnet.2⟩
  have drifts : CoreDriftsWithin config .bls J g fork := by
    obtain rfl : fork = .pq := PinBranchDrift.eq_pq_of_le pq
    exact fun source ⟨history⟩ => PinMove.runDriftReserve_driftBound history genesis
      CapOrder.mainnet ActivationWithinMaxEffective.mainnet Preset.electraCap_le_izarCap_mainnet
      RingWindow.mainnet Preset.incrementWithinUpwardBand_mainnet delays
      (UInt64.lt_iff_toNat_lt.mp Preset.one_lt_slotsPerEpoch_mainnet)
      (by have := minSeedLookahead_add_three_lt_mainnet; omega)
      maxEffectiveBalancesAligned_mainnet (fun _ => ⟨by decide, by decide⟩)
  exact Execution.confirmedWalk_end_on_honest_heads_pq_mainnet scheduled pq pre possessed genesis
    anchorGenesis anchored anchorSlot anchorBoundary initial anchorHeader anchorZero sync
    delaySmall admitted votes prompt windows room bounded roots absent clean proposers enough
    terminal
    byzantine included heldAdvance reference caller anchorEpochBefore upToDate atSlots calls
    (fun j m input out at' => (obligations j m input out at').obligations pq anchored initial pre
      drifts caller)
    slotOk nextOk followingOk

/-- This form derives the anchor's registry room from the run from genesis.

It replaces that premise of `confirmedWalk_end_on_honest_heads_pq_mainnet`.

The genesis registry has at most `2^20` validators.

The anchor's epoch is at most the horizon, which is below `2^30` epochs. -/
theorem Execution.confirmedWalk_end_on_honest_heads_pq_mainnet_of_genesisRoom
    [DecidablePred (· ∈ J)]
    {Δ limit margin : ℕ} {horizon : Epoch} {anchor : Store Preset.mainnet fork}
    {g : ForkedBeaconState Preset.mainnet}
    {start : RunStart} {step : BlockStep} {limits : BlockLimits} {budget epochs lastEpoch : ℕ}
    -- A configuration that is mainnet with a finite, ordered fork schedule.
    (scheduled : config.ScheduledFrom Config.mainnet)
    -- PQ and every later fork.
    (pq : .pq ≤ fork)
    -- The run starts from genesis, verifies signatures and reaches the anchor state.
    --
    -- The signatures are BLS before PQ and leanXMSS from PQ.
    (pre : Run config .bls g ⟨fork, anchorState⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : pre.RegistrationsPossessed)
    (genesis : Genesis config .bls g)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch Preset.mainnet anchorBlock.slot = .ok true)
    -- Every honest store starts at the anchor store.
    (initial : ∀ x ∈ J, e.start x = anchor)
    -- The anchor's latest header is the anchor block's, and its state root is zero.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- Messages arrive within `Δ` milliseconds.
    --
    -- So a vote sent when attestations are due arrives before the next slot starts.
    (sync : e.Synchronous Δ) (delaySmall : Δ < 9000) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit)
    -- The genesis registry has at most `2^20` validators.
    (genesisSize : g.state.validators.data.size ≤ 2 ^ 20)
    -- The anchor is within the horizon, which is below `2^30` epochs.
    (anchorWithin : getCurrentEpoch anchorState ≤ horizon) (small : horizon.toNat < 2 ^ 30)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    -- An assumption on the anchor: no honest validator is slashed in its state.
    (clean : ∀ v ∈ J, (slashedFlagAt anchorState v.toNat).getD false = false)
    -- An assumption on the run: no held block has a proposer slashing of an honest validator.
    (proposers : HonestProposersNotNamed (e := e) limit)
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- An assumption on the run: Byzantine stake is under two thirds in each vote-counting state.
    --
    -- From PQ the total is the balance of the core.
    (byzantine : ByzantineCountedStake (e := e) anchor.justifiedCheckpoint.epoch 0 limit)
    (included : TargetIncluded (e := e) limit)
    -- An assumption on the run: held honest states advance through the epochs up to the horizon.
    (heldAdvance : HeldHeadAdvanceInputs (e := e) start step limits budget epochs lastEpoch horizon
      limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ x ∈ J, ∃ m, ∃ ref finish : Slot, limit ≤ T m ∧ Ready m x ∧
      (S m x).getCurrentSlot config = .ok ref ∧ subChecked ref 1 = .ok finish)
    {u : ValidatorIndex} (caller : u ∈ J)
    {events : List ℕ} {firstSlot : Slot}
    -- An assumption on the run: the first slot's epoch is after the epoch of the anchor state.
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot Preset.mainnet firstSlot)
    (upToDate : ∀ n ∈ events, Ready n u)
    -- The calls are at the starts of consecutive slots from the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      (S n u).getCurrentSlot config = .ok slot ∧ slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ T n = begin.toNat)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- Each call assumes its obligations, which no theorem derives.
    --
    -- Only the calls up to this one are read, so the run may end at this call.
    (obligations : ∀ j m input out,
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) j m input out →
      CallObligations (e := e) margin limit u optimistic m input out)
    -- The call's slot has a checked successor, whose start time is representable.
    {slot next : Slot} {following : UInt64}
    (slotOk : (S n u).getCurrentSlot config = .ok slot)
    (nextOk : addChecked slot 1 = .ok next)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following) :
    ((∀ w ∈ J, ∀ k hd, following.toNat ≤ T k → T k ≤ limit → Ready k w →
      (S k w).getHead config = .ok hd →
      (S k w).isAncestor ⟨hd.root, .pending⟩ ⟨after.confirmedRoot, .pending⟩ = .ok true) ∨
      HonestCollision (e := e) limit ∨ HistoricalDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreJustifiedEvidence (e := e) pre limit ∨
        HeldStateFinalityEvidence (e := e) pre limit) ∨
    -- Otherwise the new slashings near a call cost more than the margin.
    PinSlashOver (e := e) g limit margin u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys :=
  Execution.confirmedWalk_end_on_honest_heads_pq_mainnet
    (room := AnchorRegistryRoom.of_genesis_mainnet genesis pre genesisSize anchorWithin small)
    scheduled pq pre possessed genesis anchorGenesis anchored anchorSlot anchorBoundary
    initial anchorHeader anchorZero sync delaySmall admitted votes prompt windows bounded roots
    absent clean proposers enough terminal byzantine included heldAdvance reference caller
    anchorEpochBefore upToDate atSlots calls obligations slotOk nextOk followingOk
end

section
variable {sources : BlockSources Preset.minimal fork}
  {anchorState : BeaconState Preset.minimal fork} {anchorBlock : BeaconBlock Preset.minimal fork}
  {assignment : Assignment Preset.minimal}
  {e : Execution (honestForkChoice config .bls sources anchorState anchorBlock assignment
    genesisTimeMs) J}
  {optimistic : ℕ → OptimisticStore Preset.minimal fork}

set_option hygiene false
local notation "S" i:arg x:arg => ((e.world i).state x)
local notation "T" i:arg => ((e.world i).time)
local notation "Ready" i:arg x:arg =>
  UpToDate config .bls sources (T i) ((e.world i).view x) (S i x)

/-- On minimal, from PQ the root stored by an honest call lies on each up-to-date honest head.

The preset and the configuration give every network setting that the form at every preset asks for.

The theorem also covers runs with slashed core members, if each call leaves `margin` for them.

On mainnet a member slashed after the branches split costs at most 152 ETH per branch.

So a margin of 304 ETH for each such member always covers it.

If the new slashings near a call cost more than `margin`, the theorem says nothing (`PinSlashOver`).

The reserve charges an older slashing for its exit and its correlation penalty, near those only.

It charges that penalty nine times at the member's stored maximum (`pinCorrelation`).

Without one, margin `0` gives the uncharged statement, with `PinCoreSlashed` as its alternative.

That is `confirmedWalk_minimal_windowsRead_uncharged`.

The other premises are those of the `windowsRead` form at every preset that are about the run.

The alternatives are the same.

No ordinary minimal run is shown to meet every premise.

In the example of PQ-FORK.md the count bounds of `CallObligations` fail.

Its drift reserve can fail there too. -/
theorem Execution.confirmedWalk_end_on_honest_heads_pq_minimal_of_windowsRead
    [DecidablePred (· ∈ J)]
    {Δ limit margin : ℕ} {horizon : Epoch} {anchor : Store Preset.minimal fork}
    {g : ForkedBeaconState Preset.minimal}
    -- A configuration that is minimal with a finite, ordered fork schedule.
    (scheduled : config.ScheduledFrom Config.minimal)
    -- PQ and every later fork.
    (pq : .pq ≤ fork)
    -- The run starts from genesis, verifies signatures and reaches the anchor state.
    --
    -- The signatures are BLS before PQ and leanXMSS from PQ.
    (pre : Run config .bls g ⟨fork, anchorState⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : pre.RegistrationsPossessed)
    (genesis : Genesis config .bls g)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch Preset.minimal anchorBlock.slot = .ok true)
    -- Every honest store starts at the anchor store.
    (initial : ∀ x ∈ J, e.start x = anchor)
    -- The anchor's latest header is the anchor block's, and its state root is zero.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- Messages arrive within `Δ` milliseconds.
    --
    -- So a vote sent when attestations are due arrives before the next slot starts.
    (sync : e.Synchronous Δ) (delaySmall : Δ < 4500) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit)
    -- An assumption on the anchor: its registry leaves room up to the horizon.
    (room : AnchorRegistryRoom Preset.minimal anchorState horizon)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    -- An assumption on the anchor: no honest validator is slashed in its state.
    (clean : ∀ v ∈ J, (slashedFlagAt anchorState v.toNat).getD false = false)
    -- An assumption on the run: no held block has a proposer slashing of an honest validator.
    (proposers : HonestProposersNotNamed (e := e) limit)
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- An assumption on the run: Byzantine stake is under two thirds in each vote-counting state.
    --
    -- From PQ the total is the balance of the core.
    (byzantine : ByzantineCountedStake (e := e) anchor.justifiedCheckpoint.epoch 0 limit)
    (included : TargetIncluded (e := e) limit)
    -- An assumption on the run: each near honest receiver reads its committee window.
    --
    -- It is asked only for a parent at or after the slot of the anchor block.
    (windowsRead : ∀ parentRoot parent n, anchorBlock.slot ≤ parent.slot →
      ReceiverCommitteeWindowsRead (e := e) parentRoot parent n limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ x ∈ J, ∃ m, ∃ ref finish : Slot, limit ≤ T m ∧ Ready m x ∧
      (S m x).getCurrentSlot config = .ok ref ∧ subChecked ref 1 = .ok finish)
    {u : ValidatorIndex} (caller : u ∈ J)
    -- An assumption on the run: the caller's shuffling sources advance through each near window.
    --
    -- It is asked only for a parent at or after the slot of the anchor block.
    (counts : ∀ parentRoot parent n callerHead, anchorBlock.slot ≤ parent.slot →
      NearWindowCounts (e := e) parentRoot parent u n callerHead limit)
    {events : List ℕ} {firstSlot : Slot}
    -- An assumption on the run: the first slot's epoch is after the epoch of the anchor state.
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot Preset.minimal firstSlot)
    (upToDate : ∀ n ∈ events, Ready n u)
    -- The calls are at the starts of consecutive slots from the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      (S n u).getCurrentSlot config = .ok slot ∧ slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ T n = begin.toNat)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- Each call assumes its obligations, which no theorem derives.
    --
    -- Only the calls up to this one are read, so the run may end at this call.
    (obligations : ∀ j m input out,
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) j m input out →
      CallObligations (e := e) margin limit u optimistic m input out)
    -- The call's slot has a checked successor, whose start time is representable.
    {slot next : Slot} {following : UInt64}
    (slotOk : (S n u).getCurrentSlot config = .ok slot)
    (nextOk : addChecked slot 1 = .ok next)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following) :
    ((∀ w ∈ J, ∀ k hd, following.toNat ≤ T k → T k ≤ limit → Ready k w →
      (S k w).getHead config = .ok hd →
      (S k w).isAncestor ⟨hd.root, .pending⟩ ⟨after.confirmedRoot, .pending⟩ = .ok true) ∨
      HonestCollision (e := e) limit ∨ HistoricalDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreJustifiedEvidence (e := e) pre limit ∨
        HeldStateFinalityEvidence (e := e) pre limit) ∨
    -- Otherwise the new slashings near a call cost more than the margin.
    PinSlashOver (e := e) g limit margin u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys := by
  have fits := scheduled.delayFits_minimal (genesisTimeMs := genesisTimeMs)
    (Nat.le_trans (by decide) pq) delaySmall
  have half := scheduled.byzantineThreshold_le_half_minimal
  have withdrawDelay := scheduled.withdrawabilityDelay_ge_three_minimal
  -- Every fact read about the configuration reads no fork epoch, so it holds for the member.
  obtain ⟨-, -, _, _, _, _, _, _, _, _, _, rfl⟩ := scheduled
  have fit := Config.committeeWindowsFit_minimal
  exact Execution.confirmedWalk_end_on_honest_heads_pq_of_windowsRead pq
    (by exact ⟨Config.upgradeDelayFits_minimal.1, Config.upgradeDelayFits_minimal.2⟩)
    pre possessed genesis anchorGenesis anchored anchorSlot anchorBoundary initial anchorHeader
    anchorZero sync fits admitted votes prompt windows
    ⟨fit.1, fit.2, fit.3, fit.4, fit.5, fit.6⟩
    Preset.seedLookaheadAtLeastThree_minimal minSeedLookahead_add_three_lt_minimal
    Preset.one_lt_slotsPerEpoch_minimal DirectSafety.Parameters.minimal half
    maxEffectiveBalancesAligned_minimal (fun _ => ⟨by decide, by decide⟩)
    Preset.increment_mod_hundred_minimal Preset.incrementWithinUpwardBand_minimal
    Preset.inclusionDelayPositive_minimal withdrawDelay CapOrder.minimal
    ActivationWithinMaxEffective.minimal RingWindow.minimal windowVoterStakeFits_minimal (fun _ =>
    Preset.electraCap_le_izarCap_minimal) Preset.slashingsVector_ge_five_minimal
    ⟨Config.headWeightsFit_minimal.1, Config.headWeightsFit_minimal.2⟩ room bounded roots absent
    clean proposers checkpointStakeFits_minimal ⟨Config.proposerScoreFits_minimal.1,
    Config.proposerScoreFits_minimal.2⟩ enough terminal byzantine included windowsRead reference
    caller counts anchorEpochBefore upToDate atSlots calls obligations slotOk nextOk followingOk

/-- This form derives the anchor's registry room from the run from genesis.

It replaces that premise of `confirmedWalk_end_on_honest_heads_pq_minimal_of_windowsRead`.

The genesis registry has at most `2^20` validators.

The anchor's epoch is at most the horizon, which is below `2^30` epochs. -/
theorem Execution.confirmedWalk_end_on_honest_heads_pq_minimal_of_windowsRead_of_genesisRoom
    [DecidablePred (· ∈ J)]
    {Δ limit margin : ℕ} {horizon : Epoch} {anchor : Store Preset.minimal fork}
    {g : ForkedBeaconState Preset.minimal}
    -- A configuration that is minimal with a finite, ordered fork schedule.
    (scheduled : config.ScheduledFrom Config.minimal)
    -- PQ and every later fork.
    (pq : .pq ≤ fork)
    -- The run starts from genesis, verifies signatures and reaches the anchor state.
    --
    -- The signatures are BLS before PQ and leanXMSS from PQ.
    (pre : Run config .bls g ⟨fork, anchorState⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : pre.RegistrationsPossessed)
    (genesis : Genesis config .bls g)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch Preset.minimal anchorBlock.slot = .ok true)
    -- Every honest store starts at the anchor store.
    (initial : ∀ x ∈ J, e.start x = anchor)
    -- The anchor's latest header is the anchor block's, and its state root is zero.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- Messages arrive within `Δ` milliseconds.
    --
    -- So a vote sent when attestations are due arrives before the next slot starts.
    (sync : e.Synchronous Δ) (delaySmall : Δ < 4500) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit)
    -- The genesis registry has at most `2^20` validators.
    (genesisSize : g.state.validators.data.size ≤ 2 ^ 20)
    -- The anchor is within the horizon, which is below `2^30` epochs.
    (anchorWithin : getCurrentEpoch anchorState ≤ horizon) (small : horizon.toNat < 2 ^ 30)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    -- An assumption on the anchor: no honest validator is slashed in its state.
    (clean : ∀ v ∈ J, (slashedFlagAt anchorState v.toNat).getD false = false)
    -- An assumption on the run: no held block has a proposer slashing of an honest validator.
    (proposers : HonestProposersNotNamed (e := e) limit)
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- An assumption on the run: Byzantine stake is under two thirds in each vote-counting state.
    --
    -- From PQ the total is the balance of the core.
    (byzantine : ByzantineCountedStake (e := e) anchor.justifiedCheckpoint.epoch 0 limit)
    (included : TargetIncluded (e := e) limit)
    -- An assumption on the run: each near honest receiver reads its committee window.
    --
    -- It is asked only for a parent at or after the slot of the anchor block.
    (windowsRead : ∀ parentRoot parent n, anchorBlock.slot ≤ parent.slot →
      ReceiverCommitteeWindowsRead (e := e) parentRoot parent n limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ x ∈ J, ∃ m, ∃ ref finish : Slot, limit ≤ T m ∧ Ready m x ∧
      (S m x).getCurrentSlot config = .ok ref ∧ subChecked ref 1 = .ok finish)
    {u : ValidatorIndex} (caller : u ∈ J)
    -- An assumption on the run: the caller's shuffling sources advance through each near window.
    --
    -- It is asked only for a parent at or after the slot of the anchor block.
    (counts : ∀ parentRoot parent n callerHead, anchorBlock.slot ≤ parent.slot →
      NearWindowCounts (e := e) parentRoot parent u n callerHead limit)
    {events : List ℕ} {firstSlot : Slot}
    -- An assumption on the run: the first slot's epoch is after the epoch of the anchor state.
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot Preset.minimal firstSlot)
    (upToDate : ∀ n ∈ events, Ready n u)
    -- The calls are at the starts of consecutive slots from the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      (S n u).getCurrentSlot config = .ok slot ∧ slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ T n = begin.toNat)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- Each call assumes its obligations, which no theorem derives.
    --
    -- Only the calls up to this one are read, so the run may end at this call.
    (obligations : ∀ j m input out,
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) j m input out →
      CallObligations (e := e) margin limit u optimistic m input out)
    -- The call's slot has a checked successor, whose start time is representable.
    {slot next : Slot} {following : UInt64}
    (slotOk : (S n u).getCurrentSlot config = .ok slot)
    (nextOk : addChecked slot 1 = .ok next)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following) :
    ((∀ w ∈ J, ∀ k hd, following.toNat ≤ T k → T k ≤ limit → Ready k w →
      (S k w).getHead config = .ok hd →
      (S k w).isAncestor ⟨hd.root, .pending⟩ ⟨after.confirmedRoot, .pending⟩ = .ok true) ∨
      HonestCollision (e := e) limit ∨ HistoricalDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreJustifiedEvidence (e := e) pre limit ∨
        HeldStateFinalityEvidence (e := e) pre limit) ∨
    -- Otherwise the new slashings near a call cost more than the margin.
    PinSlashOver (e := e) g limit margin u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys :=
  Execution.confirmedWalk_end_on_honest_heads_pq_minimal_of_windowsRead
    (room := AnchorRegistryRoom.of_genesis_minimal genesis pre genesisSize anchorWithin small)
    scheduled pq pre possessed genesis anchorGenesis anchored anchorSlot anchorBoundary
    initial anchorHeader anchorZero sync delaySmall admitted votes prompt windows bounded roots
    absent clean proposers enough terminal byzantine included windowsRead reference caller counts
    anchorEpochBefore upToDate atSlots calls obligations slotOk nextOk followingOk

/-- On minimal, from PQ the root stored by an honest call lies on each up-to-date honest head.

The preset and the configuration give every network setting that the form at every preset asks for.

Each near honest receiver reads its committee window, by the held-head advance.

The theorem also covers runs with slashed core members, if each call leaves `margin` for them.

On mainnet a member slashed after the branches split costs at most 152 ETH per branch.

So a margin of 304 ETH for each such member always covers it.

If the new slashings near a call cost more than `margin`, the theorem says nothing (`PinSlashOver`).

The reserve charges an older slashing for its exit and its correlation penalty, near those only.

It charges that penalty nine times at the member's stored maximum (`pinCorrelation`).

Without one, margin `0` gives the uncharged statement, with `PinCoreSlashed` as its alternative.

That is `confirmedWalk_minimal_uncharged`.

The other premises are those of the theorem at every preset that are about the run.

The alternatives are the same.

No ordinary minimal run is shown to meet every premise.

In the example of PQ-FORK.md the count bounds of `CallObligations` fail.

Its drift reserve can fail there too. -/
theorem Execution.confirmedWalk_end_on_honest_heads_pq_minimal [DecidablePred (· ∈ J)]
    {Δ limit margin : ℕ} {horizon : Epoch} {anchor : Store Preset.minimal fork}
    {g : ForkedBeaconState Preset.minimal}
    {start : RunStart} {step : BlockStep} {limits : BlockLimits} {budget epochs lastEpoch : ℕ}
    -- A configuration that is minimal with a finite, ordered fork schedule.
    (scheduled : config.ScheduledFrom Config.minimal)
    -- PQ and every later fork.
    (pq : .pq ≤ fork)
    -- The run starts from genesis, verifies signatures and reaches the anchor state.
    --
    -- The signatures are BLS before PQ and leanXMSS from PQ.
    (pre : Run config .bls g ⟨fork, anchorState⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : pre.RegistrationsPossessed)
    (genesis : Genesis config .bls g)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch Preset.minimal anchorBlock.slot = .ok true)
    -- Every honest store starts at the anchor store.
    (initial : ∀ x ∈ J, e.start x = anchor)
    -- The anchor's latest header is the anchor block's, and its state root is zero.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- Messages arrive within `Δ` milliseconds.
    --
    -- So a vote sent when attestations are due arrives before the next slot starts.
    (sync : e.Synchronous Δ) (delaySmall : Δ < 4500) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit)
    -- An assumption on the anchor: its registry leaves room up to the horizon.
    (room : AnchorRegistryRoom Preset.minimal anchorState horizon)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    -- An assumption on the anchor: no honest validator is slashed in its state.
    (clean : ∀ v ∈ J, (slashedFlagAt anchorState v.toNat).getD false = false)
    -- An assumption on the run: no held block has a proposer slashing of an honest validator.
    (proposers : HonestProposersNotNamed (e := e) limit)
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- An assumption on the run: Byzantine stake is under two thirds in each vote-counting state.
    --
    -- From PQ the total is the balance of the core.
    (byzantine : ByzantineCountedStake (e := e) anchor.justifiedCheckpoint.epoch 0 limit)
    (included : TargetIncluded (e := e) limit)
    -- An assumption on the run: held honest states advance through the epochs up to the horizon.
    (heldAdvance : HeldHeadAdvanceInputs (e := e) start step limits budget epochs lastEpoch horizon
      limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ x ∈ J, ∃ m, ∃ ref finish : Slot, limit ≤ T m ∧ Ready m x ∧
      (S m x).getCurrentSlot config = .ok ref ∧ subChecked ref 1 = .ok finish)
    {u : ValidatorIndex} (caller : u ∈ J)
    {events : List ℕ} {firstSlot : Slot}
    -- An assumption on the run: the first slot's epoch is after the epoch of the anchor state.
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot Preset.minimal firstSlot)
    (upToDate : ∀ n ∈ events, Ready n u)
    -- The calls are at the starts of consecutive slots from the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      (S n u).getCurrentSlot config = .ok slot ∧ slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ T n = begin.toNat)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- Each call assumes its obligations, which no theorem derives.
    --
    -- Only the calls up to this one are read, so the run may end at this call.
    (obligations : ∀ j m input out,
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) j m input out →
      CallObligations (e := e) margin limit u optimistic m input out)
    -- The call's slot has a checked successor, whose start time is representable.
    {slot next : Slot} {following : UInt64}
    (slotOk : (S n u).getCurrentSlot config = .ok slot)
    (nextOk : addChecked slot 1 = .ok next)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following) :
    ((∀ w ∈ J, ∀ k hd, following.toNat ≤ T k → T k ≤ limit → Ready k w →
      (S k w).getHead config = .ok hd →
      (S k w).isAncestor ⟨hd.root, .pending⟩ ⟨after.confirmedRoot, .pending⟩ = .ok true) ∨
      HonestCollision (e := e) limit ∨ HistoricalDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreJustifiedEvidence (e := e) pre limit ∨
        HeldStateFinalityEvidence (e := e) pre limit) ∨
    -- Otherwise the new slashings near a call cost more than the margin.
    PinSlashOver (e := e) g limit margin u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys := by
  have slots : 0 < config.SLOT_DURATION_MS := scheduled.slotDuration_pos_minimal
  have forkWindow := Config.lt_nextConsensusFork_of_pq (config := config) pq (horizon := horizon)
  obtain ⟨delays, fit, orbit⟩ : config.UpgradeDelayFits ∧
      config.CommitteeWindowsFit Preset.minimal ∧
      Preset.minimal.SLOTS_PER_EPOCH.toNat ≤ config.ORBIT_SIZE.toNat := by
    obtain ⟨-, -, _, _, _, _, _, _, _, _, _, rfl⟩ := scheduled
    have fit := Config.committeeWindowsFit_minimal
    exact ⟨⟨Config.upgradeDelayFits_minimal.1, Config.upgradeDelayFits_minimal.2⟩,
      ⟨fit.1, fit.2, fit.3, fit.4, fit.5, fit.6⟩, orbitFillsSlots_minimal⟩
  -- The premises give what an advance reads of the preset, the configuration and the anchor.
  have setting : HeldHeadAdvanceSetting (e := e) :=
    { projection := fun _ => inferInstance
      orbit := orbit
      activationIncrement := Preset.increment_le_minActivationBalance_minimal
      slashingsNonzero := inferInstance
      delays := delays
      params := fun _ => ⟨by decide, by decide⟩
      checksBls := rfl
      inclusion := Preset.inclusionDelayPositive_minimal.delay
      consensus := Fork.consensus_eq_self_of_pq pq
      stores := fun w member => initial w member ▸ Store.ForwardReachableWith.anchor anchored
      fresh := anchorHeader.1.trans anchorSlot }
  exact Execution.confirmedWalk_end_on_honest_heads_pq_minimal_of_windowsRead scheduled pq
    pre possessed genesis anchorGenesis anchored anchorSlot anchorBoundary initial anchorHeader
    anchorZero sync delaySmall admitted votes prompt windows room bounded roots absent clean
    proposers
    enough terminal byzantine included
    (heldAdvance.receiverCommitteeWindowsRead setting forkWindow pq RingWindow.minimal fit
      slots pre genesis anchored initial anchorSlot bounded room absent)
    reference caller
    (fun parentRoot parent n callerHead _ =>
      heldAdvance.nearWindowCounts setting forkWindow bounded caller parentRoot parent n callerHead)
    anchorEpochBefore upToDate atSlots calls obligations slotOk nextOk followingOk

/-- This form derives the anchor's registry room from the run from genesis.

It replaces that premise of `confirmedWalk_end_on_honest_heads_pq_minimal`.

The genesis registry has at most `2^20` validators.

The anchor's epoch is at most the horizon, which is below `2^30` epochs. -/
theorem Execution.confirmedWalk_end_on_honest_heads_pq_minimal_of_genesisRoom
    [DecidablePred (· ∈ J)]
    {Δ limit margin : ℕ} {horizon : Epoch} {anchor : Store Preset.minimal fork}
    {g : ForkedBeaconState Preset.minimal}
    {start : RunStart} {step : BlockStep} {limits : BlockLimits} {budget epochs lastEpoch : ℕ}
    -- A configuration that is minimal with a finite, ordered fork schedule.
    (scheduled : config.ScheduledFrom Config.minimal)
    -- PQ and every later fork.
    (pq : .pq ≤ fork)
    -- The run starts from genesis, verifies signatures and reaches the anchor state.
    --
    -- The signatures are BLS before PQ and leanXMSS from PQ.
    (pre : Run config .bls g ⟨fork, anchorState⟩)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : pre.RegistrationsPossessed)
    (genesis : Genesis config .bls g)
    (anchorGenesis : secondsToMilliseconds anchorState.genesisTime = genesisTimeMs)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    (anchorBoundary : isStartSlotAtEpoch Preset.minimal anchorBlock.slot = .ok true)
    -- Every honest store starts at the anchor store.
    (initial : ∀ x ∈ J, e.start x = anchor)
    -- The anchor's latest header is the anchor block's, and its state root is zero.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- Messages arrive within `Δ` milliseconds.
    --
    -- So a vote sent when attestations are due arrives before the next slot starts.
    (sync : e.Synchronous Δ) (delaySmall : Δ < 4500) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit)
    -- The genesis registry has at most `2^20` validators.
    (genesisSize : g.state.validators.data.size ≤ 2 ^ 20)
    -- The anchor is within the horizon, which is below `2^30` epochs.
    (anchorWithin : getCurrentEpoch anchorState ≤ horizon) (small : horizon.toNat < 2 ^ 30)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    -- An assumption on the anchor: no honest validator is slashed in its state.
    (clean : ∀ v ∈ J, (slashedFlagAt anchorState v.toNat).getD false = false)
    -- An assumption on the run: no held block has a proposer slashing of an honest validator.
    (proposers : HonestProposersNotNamed (e := e) limit)
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- An assumption on the run: Byzantine stake is under two thirds in each vote-counting state.
    --
    -- From PQ the total is the balance of the core.
    (byzantine : ByzantineCountedStake (e := e) anchor.justifiedCheckpoint.epoch 0 limit)
    (included : TargetIncluded (e := e) limit)
    -- An assumption on the run: held honest states advance through the epochs up to the horizon.
    (heldAdvance : HeldHeadAdvanceInputs (e := e) start step limits budget epochs lastEpoch horizon
      limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ x ∈ J, ∃ m, ∃ ref finish : Slot, limit ≤ T m ∧ Ready m x ∧
      (S m x).getCurrentSlot config = .ok ref ∧ subChecked ref 1 = .ok finish)
    {u : ValidatorIndex} (caller : u ∈ J)
    {events : List ℕ} {firstSlot : Slot}
    -- An assumption on the run: the first slot's epoch is after the epoch of the anchor state.
    (anchorEpochBefore : getCurrentEpoch anchorState < computeEpochAtSlot Preset.minimal firstSlot)
    (upToDate : ∀ n ∈ events, Ready n u)
    -- The calls are at the starts of consecutive slots from the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      (S n u).getCurrentSlot config = .ok slot ∧ slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧ T n = begin.toNat)
    {i n : ℕ} {fcr after : FastConfirmationStore}
    (calls : CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) i n fcr after)
    -- Each call assumes its obligations, which no theorem derives.
    --
    -- Only the calls up to this one are read, so the run may end at this call.
    (obligations : ∀ j m input out,
      CallAt (e := e) u optimistic events (getFastConfirmationStore anchor) j m input out →
      CallObligations (e := e) margin limit u optimistic m input out)
    -- The call's slot has a checked successor, whose start time is representable.
    {slot next : Slot} {following : UInt64}
    (slotOk : (S n u).getCurrentSlot config = .ok slot)
    (nextOk : addChecked slot 1 = .ok next)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following) :
    ((∀ w ∈ J, ∀ k hd, following.toNat ≤ T k → T k ≤ limit → Ready k w →
      (S k w).getHead config = .ok hd →
      (S k w).isAncestor ⟨hd.root, .pending⟩ ⟨after.confirmedRoot, .pending⟩ = .ok true) ∨
      HonestCollision (e := e) limit ∨ HistoricalDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreJustifiedEvidence (e := e) pre limit ∨
        HeldStateFinalityEvidence (e := e) pre limit) ∨
    -- Otherwise the new slashings near a call cost more than the margin.
    PinSlashOver (e := e) g limit margin u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys :=
  Execution.confirmedWalk_end_on_honest_heads_pq_minimal
    (room := AnchorRegistryRoom.of_genesis_minimal genesis pre genesisSize anchorWithin small)
    scheduled pq pre possessed genesis anchorGenesis anchored anchorSlot anchorBoundary
    initial anchorHeader anchorZero sync delaySmall admitted votes prompt windows bounded roots
    absent clean proposers enough terminal byzantine included heldAdvance reference caller
    anchorEpochBefore upToDate atSlots calls obligations slotOk nextOk followingOk
end

end EthLib.Consensus.Models.Network
