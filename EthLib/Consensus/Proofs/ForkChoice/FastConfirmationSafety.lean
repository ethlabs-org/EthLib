module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ConfirmedCallStep
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBalanceDrift
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustifiedPq
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinCarriesDrain
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ExitReserveBound
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ReceiverWindowsRead
import EthLib.Consensus.Proofs.ForkChoice.AnchorRegistryRoomRun
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CallerSourcesAdvance
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CallerWindows
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreExitEnvelope
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBranchDrift
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinMoveDrift
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinCoreLedger
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.StakeCeilingPq

/-!
# Proofs: the root of each call of the fast confirmation rule lies on later honest heads

The root that an honest call of the rule stores is an ancestor of later up-to-date honest heads.

This holds before Gloas and from PQ, under the run premises and the obligations of each call.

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

/-- Before Gloas, the root stored by an honest call lies on each up-to-date honest head.

It covers heads from the start of the call's following slot through the inclusive time limit.

The alternatives are a collision of two honest stores and four kinds of accountable-safety evidence.

Before Altair it assumes the quorum drift bound, which also accepts a collision of honest stores.
-/
theorem Execution.confirmedWalk_end_on_honest_heads [DecidablePred (· ∈ J)]
    {Δ limit : ℕ} {horizon : Epoch} {anchor : Store preset fork} {g : ForkedBeaconState preset}
    -- Every fork before Gloas, Phase 0 included.
    (before : fork < .glamsterdam)
    -- An assumption on the run: before Altair its quorum drift is within each call's reserve.
    --
    -- No theorem derives it before Altair.
    (drift : fork < .altair → QuorumDriftWithin (e := e) horizon limit)
    -- The run starts from genesis, verifies signatures with BLS and reaches the anchor state.
    (pre : Run config .bls g ⟨fork, anchorState⟩) (genesis : Genesis config .bls g)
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
    (sync : e.Synchronous Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit) (fit : config.CommitteeWindowsFit preset)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (long : 1 < preset.SLOTS_PER_EPOCH) (parameters : DirectSafety.Parameters preset)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (maxAligned : MaxEffectiveBalancesAligned preset)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (band : preset.IncrementWithinUpwardBand) (delay : preset.InclusionDelayPositive)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    -- The horizon precedes the next scheduled fork.
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    (unslashed : HonestCountedStatesUnslashed (e := e) limit)
    (ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) limit)
    (scoreFits : config.ProposerScoreFits preset (2 * 10 ^ 17))
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- An assumption on the run before Electra: the justification of each call's epoch is pinned.
    --
    -- From Electra the pin may instead follow from the guard, the preset facts and other premises.
    (pinned : fork < .pectra → JustifiedPinned (e := e) anchor.justifiedCheckpoint.epoch 0 0 limit)
    -- An assumption on the run from Electra: the pin, or the guard and the preset facts.
    --
    -- The preset facts hold on mainnet and minimal.
    (pinOrGuard : .pectra ≤ fork →
      JustifiedPinned (e := e) anchor.justifiedCheckpoint.epoch 0 0 limit ∨
        (PinGuarded (e := e) limit ∧ PinPresetFacts preset))
    -- An assumption on the run: Byzantine stake is under two thirds in each vote-counting state.
    (byzantine : ByzantineCountedStake (e := e) anchor.justifiedCheckpoint.epoch 0 limit)
    (included : TargetIncluded (e := e) limit) (stale : StaleHeadVotersInWindow (e := e) limit)
    -- An honest store is up to date at or after the limit, and its slot has a checked predecessor.
    (reference : ∃ x ∈ J, ∃ m, ∃ ref finish : Slot, limit ≤ T m ∧ Ready m x ∧
      (S m x).getCurrentSlot config = .ok ref ∧ subChecked ref 1 = .ok finish)
    {u : ValidatorIndex} (caller : u ∈ J) {events : List ℕ} {firstSlot : Slot}
    -- An assumption on the run: the first slot's epoch is at least two.
    --
    -- It is also after the epoch of the anchor state.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot preset firstSlot)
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
      CallObligations (e := e) 0 limit u optimistic m input out)
    -- The call's slot has a checked successor, whose start time is representable.
    {slot next : Slot} {following : UInt64}
    (slotOk : (S n u).getCurrentSlot config = .ok slot) (nextOk : addChecked slot 1 = .ok next)
    (followingOk : computeTimeAtSlotMs config genesisTimeMs next = .ok following) :
    (∀ w ∈ J, ∀ k hd, following.toNat ≤ T k → T k ≤ limit → Ready k w →
      (S k w).getHead config = .ok hd →
      (S k w).isAncestor ⟨hd.root, .pending⟩ ⟨after.confirmedRoot, .pending⟩ = .ok true) ∨
      HonestCollision (e := e) limit ∨ HistoricalDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreDirectSafetyEvidence (e := e) pre limit ∨
      CrossStoreJustifiedEvidence (e := e) pre limit ∨
        HeldStateFinalityEvidence (e := e) pre limit := by
  -- A receiver after the limit is not asked about, so a late following slot is vacuous.
  by_cases late : limit < following.toNat
  · exact .inl fun _ _ _ _ low high _ _ => absurd (low.trans high) (Nat.not_le_of_lt late)
  -- Otherwise the following slot starts by the limit, and the call is no later than that slot.
  have bound : T n ≤ limit :=
    (callTime_le_following atSlots calls.1 slotOk nextOk followingOk).trans (Nat.le_of_not_lt late)
  -- Before Gloas the assumptions from Gloas say nothing.
  have early : ¬ .glamsterdam ≤ fork := Nat.not_le_of_lt before
  -- Before PQ the run derives no legacy key, which removes the collision alternative.
  rcases (e.callInvariant_of_run pre (pre.registrationsPossessed_of_uncrossed
      (.of_lt_izar (Nat.lt_trans before (by decide)))) rfl anchorGenesis sync slots minLookahead
      exitWindow ring
      (fun gloas => absurd gloas early) (fun gloas => absurd gloas early)
      (fun gloas => absurd gloas early) (fun pq => absurd (Nat.le_trans (by decide) pq) early)
      (fun gloas => absurd gloas early)
      (callerEpochWindowsRead_of_lt (Nat.lt_of_lt_of_le before (by decide)))
      (fun pq => absurd (Nat.le_trans (by decide) pq) early) admitted half long
      maxAligned (fun izar => absurd (Nat.le_trans (by decide) izar) early) votes fits
      prompt windows
      fit anchored anchorSlot anchorBoundary initial rfl increment bounded roots unslashed ceiling
      scoreFits parameters genesis enough terminal absent
      (fun window =>
        (pinned (Nat.lt_of_not_le fun electra => window ⟨electra, before⟩)).walk caller _ _)
      (fun electra _ => pinOrGuard electra)
      anchorHeader anchorZero delay byzantine drift
      (fun pq => absurd (Nat.le_trans (by decide) pq) early)
      (fun pq => absurd (Nat.le_trans (by decide) pq) early)
      (fun izar => absurd (Nat.le_trans (by decide) izar) early)
      band withdrawDelay
      (fun izar => absurd izar (Nat.not_le_of_lt (Nat.lt_trans before (by decide))))
      caps activation forkWindow included (fun _ => stale) reference
      caller confirmationEpoch anchorEpochBefore upToDate atSlots obligations calls
      bound).resolve_right
        (NoLegacyKeyCollision.of_lt_pq pre (Nat.lt_trans before (by decide))) with
      holds | bad
  · -- The first clause of the call invariant covers the heads, whose ancestry reads their roots.
    refine .inl fun w member k hd low high ready headOk => ?_
    rw [← Store.isAncestor_getHead_root headOk]
    exact holds.1 slot next following slotOk nextOk followingOk (T k) low
      (Nat.lt_succ_of_le high) w member k hd rfl ready headOk
  · exact .inr bad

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

The anchor is past the Izar fork epoch, and the run gives the quorum drift bound.

The pin of each call's justification follows from the run within depth 4.

The call's reserve charges what balances can move after its finalized state (`pinMoveCharge`).

If the finalized state shows very high inactivity scores, that charge can be too large for a call.

The theorem covers a call whose finalized state is at most two epochs behind it, depth 4.

Past `pinDeepLimit` (4) the reserve is three times the core, so no call passes there.

The limit stays until the charge past depth 4 is checked again (`pinDeepGuard`).

So the deep balance drift and the deep slashing alternative are empty: they ask for depth over 4.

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
    -- An assumption on the anchor: its epoch is after the Izar fork epoch.
    --
    -- So no call's boundary state is the upgrade slot, where a stored cap can rise.
    (upgraded : config.IZAR_FORK_EPOCH < getCurrentEpoch anchorState)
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
    (sync : e.Synchronous Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit) (fit : config.CommitteeWindowsFit preset)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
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
    -- The horizon precedes the next scheduled fork.
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    -- An assumption on the anchor: its registry leaves room up to the horizon.
    (room : AnchorRegistryRoom preset anchorState horizon)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    (unslashed : HonestCountedStatesUnslashed (e := e) limit)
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
    -- The deep balance drift, past depth 4 and up to `pinDeepLimit`.
    --
    -- The limit is 4, so it holds of every run.
    (deepBalance : PinDeepBalanceDriftWithin (e := e) g limit)
    (order : ExitChurnOrder config)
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
    -- An assumption on the run: the first slot's epoch is at least two.
    --
    -- It is also after the epoch of the anchor state.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot preset firstSlot)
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
    -- Otherwise core stake on a run past depth 4 was slashed near such a state.
    --
    -- It asks for a call past depth 4 and up to `pinDeepLimit`, which is 4, so it never holds.
    PinDeepCoreSlashed (e := e) g limit u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys := by
  -- From PQ the run gives the quorum drift bound, since the anchor is past the Izar fork epoch.
  have drift : QuorumDriftWithin (e := e) horizon limit :=
    e.quorumDriftWithin_of_pq pq anchored initial anchorSlot slots fit.positive genesis pre room
      upgraded forkWindow bounded
      (by have : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := exitWindow; omega)
      band (by omega) caps activation ringWindow (UInt64.lt_iff_toNat_lt.mp long) izarCap
      (by have := pqFits; rw [Nat.mul_assoc] at this; omega) delays
  -- A receiver after the limit is not asked about, so a late following slot is vacuous.
  by_cases late : limit < following.toNat
  · exact .inl (.inl fun _ _ _ _ low high _ _ =>
      absurd (low.trans high) (Nat.not_le_of_lt late))
  -- Otherwise the following slot starts by the limit, and the call is no later than that slot.
  have bound : T n ≤ limit :=
    (callTime_le_following atSlots calls.1 slotOk nextOk followingOk).trans (Nat.le_of_not_lt late)
  -- Without a collision of legacy keys, honest finalized checkpoints are on justified chains.
  by_cases collision : LegacyKeyCollision pre.legacyKeys
  · exact .inr (.inr (.inr collision))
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
      (PinMove.pinBalanceDriftWithin_of_pq pq genesis anchored initial upgraded
        room bounded long exitWindow ring band withdrawDelay caps activation ringWindow delays
        (izarCap (Nat.le_trans (by decide) pq)) vector)
      (pinRunLedgerLaw_of_genesis caps izarCap ringWindow (by
        have := UInt64.lt_iff_toNat_lt.mp long
        simp only [UInt64.toNat_one] at this
        omega) genesis)
      (pinRunExitLaw_of_run genesis caps order izarCap stakeFits ringWindow.seedRoom
        exitWindow (by exact UInt64.lt_iff_toNat_lt.mp long)) deepBalance caller
        events i with
    (pinned | over | deepSlashed) | collision
  rotate_left
  · exact .inr (.inl over)
  · exact .inr (.inr (.inl deepSlashed))
  · exact .inr (.inr (.inr collision))
  -- From PQ the run caps the active stake of honest checkpoint states.
  have ceiling : CheckpointStakeCeiling (e := e) (2 * 10 ^ 17) limit :=
    .of_run_of_pq anchored initial genesis pre pq caps izarCap stakeFits
  -- From PQ each gated premise applies, and no fork is from Electra up to Gloas.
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
      (fun _ gloas => absurd pq (Nat.not_le_of_lt (Nat.lt_trans gloas (by decide))))
      anchorHeader anchorZero delay byzantine (fun _ => drift) (fun _ => drift) (fun _ => pqFits)
      izarCap band (by omega) (fun _ => delays) caps activation forkWindow included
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
  · exact .inr (.inr (.inr collision))

/-- This form derives the anchor's registry room from the run from genesis.

It replaces that premise of `confirmedWalk_end_on_honest_heads_pq_of_windowsRead`.

The genesis registry plus the run's growth up to the horizon must fit the limit. -/
theorem Execution.confirmedWalk_end_on_honest_heads_pq_of_windowsRead_of_genesisRoom
    [DecidablePred (· ∈ J)]
    {Δ limit margin : ℕ} {horizon : Epoch} {anchor : Store preset fork}
    {g : ForkedBeaconState preset}
    -- PQ and every later fork.
    (pq : .pq ≤ fork)
    -- An assumption on the anchor: its epoch is after the Izar fork epoch.
    --
    -- So no call's boundary state is the upgrade slot, where a stored cap can rise.
    (upgraded : config.IZAR_FORK_EPOCH < getCurrentEpoch anchorState)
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
    (sync : e.Synchronous Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit) (fit : config.CommitteeWindowsFit preset)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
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
    -- The horizon precedes the next scheduled fork.
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    -- The genesis registry plus the run's growth up to the horizon fits the limit.
    (genesisRoom : g.state.validators.data.size +
        preset.MAX_DEPOSITS.toNat *
          (((getCurrentEpoch anchorState).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat) +
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
          max horizon.toNat (getCurrentEpoch anchorState).toNat ≤
      preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    (unslashed : HonestCountedStatesUnslashed (e := e) limit)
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
    -- The deep balance drift, past depth 4 and up to `pinDeepLimit`.
    --
    -- The limit is 4, so it holds of every run.
    (deepBalance : PinDeepBalanceDriftWithin (e := e) g limit)
    (order : ExitChurnOrder config)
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
    -- An assumption on the run: the first slot's epoch is at least two.
    --
    -- It is also after the epoch of the anchor state.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot preset firstSlot)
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
    -- Otherwise core stake on a run past depth 4 was slashed near such a state.
    --
    -- It asks for a call past depth 4 and up to `pinDeepLimit`, which is 4, so it never holds.
    PinDeepCoreSlashed (e := e) g limit u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys :=
  Execution.confirmedWalk_end_on_honest_heads_pq_of_windowsRead
    (room := AnchorRegistryRoom.of_genesis genesis pre fit.positive genesisRoom)
    pq upgraded delays pre possessed genesis anchorGenesis anchored anchorSlot anchorBoundary
    initial anchorHeader anchorZero sync slots fits admitted votes prompt windows fit minLookahead
    exitWindow ring long parameters half maxAligned params increment band delay withdrawDelay caps
    activation ringWindow pqFits izarCap vector weights forkWindow bounded roots absent unslashed
    stakeFits scoreFits enough terminal deepBalance order byzantine included windowsRead reference
    caller counts confirmationEpoch anchorEpochBefore upToDate atSlots calls obligations slotOk
    nextOk followingOk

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

The anchor is past the Izar fork epoch, and the run gives the quorum drift bound.

The pin of each call's justification follows from the run within depth 4.

The call's reserve charges what balances can move after its finalized state (`pinMoveCharge`).

If the finalized state shows very high inactivity scores, that charge can be too large for a call.

The theorem covers a call whose finalized state is at most two epochs behind it, depth 4.

Past `pinDeepLimit` (4) the reserve is three times the core, so no call passes there.

The limit stays until the charge past depth 4 is checked again (`pinDeepGuard`).

So the deep balance drift and the deep slashing alternative are empty: they ask for depth over 4.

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
    -- An assumption on the anchor: its epoch is after the Izar fork epoch.
    --
    -- So no call's boundary state is the upgrade slot, where a stored cap can rise.
    (upgraded : config.IZAR_FORK_EPOCH < getCurrentEpoch anchorState)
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
    (sync : e.Synchronous Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit) (fit : config.CommitteeWindowsFit preset)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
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
    -- The horizon precedes the next scheduled fork.
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    -- An assumption on the anchor: its registry leaves room up to the horizon.
    (room : AnchorRegistryRoom preset anchorState horizon)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    (unslashed : HonestCountedStatesUnslashed (e := e) limit)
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
    -- The deep balance drift, past depth 4 and up to `pinDeepLimit`.
    --
    -- The limit is 4, so it holds of every run.
    (deepBalance : PinDeepBalanceDriftWithin (e := e) g limit)
    (order : ExitChurnOrder config)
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
    -- An assumption on the run: the first slot's epoch is at least two.
    --
    -- It is also after the epoch of the anchor state.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot preset firstSlot)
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
    -- Otherwise core stake on a run past depth 4 was slashed near such a state.
    --
    -- It asks for a call past depth 4 and up to `pinDeepLimit`, which is 4, so it never holds.
    PinDeepCoreSlashed (e := e) g limit u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys :=
  Execution.confirmedWalk_end_on_honest_heads_pq_of_windowsRead pq upgraded delays pre possessed
  genesis
    anchorGenesis anchored anchorSlot anchorBoundary initial anchorHeader anchorZero sync slots fits
    admitted
    votes prompt windows fit minLookahead exitWindow ring long parameters
    half maxAligned params increment
    band delay withdrawDelay caps activation ringWindow pqFits izarCap vector weights forkWindow
    room bounded roots absent unslashed stakeFits scoreFits enough terminal deepBalance
    order
    byzantine included
    (heldAdvance.receiverCommitteeWindowsRead forkWindow pq ringWindow fit slots pre genesis
      anchored initial anchorSlot bounded room absent)
    reference caller
    (fun parentRoot parent n callerHead _ =>
      heldAdvance.nearWindowCounts forkWindow bounded caller parentRoot parent n callerHead)
    confirmationEpoch anchorEpochBefore upToDate atSlots calls
    obligations slotOk nextOk followingOk

/-- This form derives the anchor's registry room from the run from genesis.

It replaces that premise of `confirmedWalk_end_on_honest_heads_pq`.

The genesis registry plus the run's growth up to the horizon must fit the limit. -/
theorem Execution.confirmedWalk_end_on_honest_heads_pq_of_genesisRoom [DecidablePred (· ∈ J)]
    {Δ limit margin : ℕ} {horizon : Epoch} {anchor : Store preset fork}
    {g : ForkedBeaconState preset}
    {start : RunStart} {step : BlockStep} {limits : BlockLimits} {budget epochs lastEpoch : ℕ}
    -- PQ and every later fork.
    (pq : .pq ≤ fork)
    -- An assumption on the anchor: its epoch is after the Izar fork epoch.
    --
    -- So no call's boundary state is the upgrade slot, where a stored cap can rise.
    (upgraded : config.IZAR_FORK_EPOCH < getCurrentEpoch anchorState)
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
    (sync : e.Synchronous Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit) (fit : config.CommitteeWindowsFit preset)
    (minLookahead : 1 ≤ preset.MIN_SEED_LOOKAHEAD.toNat)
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
    -- The horizon precedes the next scheduled fork.
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    -- The genesis registry plus the run's growth up to the horizon fits the limit.
    (genesisRoom : g.state.validators.data.size +
        preset.MAX_DEPOSITS.toNat *
          (((getCurrentEpoch anchorState).toNat + 1) * preset.SLOTS_PER_EPOCH.toNat) +
        preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
          max horizon.toNat (getCurrentEpoch anchorState).toNat ≤
      preset.VALIDATOR_REGISTRY_LIMIT.toNat)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    (unslashed : HonestCountedStatesUnslashed (e := e) limit)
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
    -- The deep balance drift, past depth 4 and up to `pinDeepLimit`.
    --
    -- The limit is 4, so it holds of every run.
    (deepBalance : PinDeepBalanceDriftWithin (e := e) g limit)
    (order : ExitChurnOrder config)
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
    -- An assumption on the run: the first slot's epoch is at least two.
    --
    -- It is also after the epoch of the anchor state.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot preset firstSlot)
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
    -- Otherwise core stake on a run past depth 4 was slashed near such a state.
    --
    -- It asks for a call past depth 4 and up to `pinDeepLimit`, which is 4, so it never holds.
    PinDeepCoreSlashed (e := e) g limit u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys :=
  Execution.confirmedWalk_end_on_honest_heads_pq
    (room := AnchorRegistryRoom.of_genesis genesis pre fit.positive genesisRoom)
    pq upgraded delays pre possessed genesis anchorGenesis anchored anchorSlot anchorBoundary
    initial anchorHeader anchorZero sync slots fits admitted votes prompt windows fit minLookahead
    exitWindow ring long parameters half maxAligned params increment band delay withdrawDelay caps
    activation ringWindow pqFits izarCap vector weights forkWindow bounded roots absent unslashed
    stakeFits scoreFits enough terminal deepBalance order byzantine included heldAdvance reference
    caller confirmationEpoch anchorEpochBefore upToDate atSlots calls obligations slotOk nextOk
    followingOk
end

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

The preset gives the ring window and the fit of four attesting sets at the PQ cap.

The configuration gives the fit of the head weights.

The theorem also covers runs with slashed core members, if each call leaves `margin` for them.

On mainnet a member slashed after the branches split costs at most 152 ETH per branch.

So a margin of 304 ETH for each such member always covers it.

If the new slashings near a call cost more than `margin`, the theorem says nothing (`PinSlashOver`).

The reserve charges an older slashing for its exit and its correlation penalty, near those only.

It charges that penalty nine times at the member's stored maximum (`pinCorrelation`).

Without one, margin `0` gives the uncharged statement, with `PinCoreSlashed` as its alternative.

That is `confirmedWalk_mainnet_windowsRead_uncharged`.

The other premises and the alternatives are those of the `windowsRead` form at every preset. -/
theorem Execution.confirmedWalk_end_on_honest_heads_pq_mainnet_of_windowsRead
    [DecidablePred (· ∈ J)]
    {Δ limit margin : ℕ} {horizon : Epoch} {anchor : Store Preset.mainnet fork}
    {g : ForkedBeaconState Preset.mainnet}
    -- A configuration that is mainnet with a finite, ordered fork schedule.
    (scheduled : config.ScheduledFrom Config.mainnet)
    -- PQ and every later fork.
    (pq : .pq ≤ fork)
    -- An assumption on the anchor: its epoch is after the Izar fork epoch.
    (upgraded : config.IZAR_FORK_EPOCH < getCurrentEpoch anchorState)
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
    (sync : e.Synchronous Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit)
    (fit : config.CommitteeWindowsFit Preset.mainnet)
    (minLookahead : 1 ≤ Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat)
    (exitWindow : Preset.mainnet.SeedLookaheadAtLeastThree)
    (ring : Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat + 3 <
      Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (long : 1 < Preset.mainnet.SLOTS_PER_EPOCH)
    (parameters : DirectSafety.Parameters Preset.mainnet)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (maxAligned : MaxEffectiveBalancesAligned Preset.mainnet)
    (increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (band : Preset.mainnet.IncrementWithinUpwardBand)
    (delay : Preset.mainnet.InclusionDelayPositive)
    (caps : CapOrder Preset.mainnet) (activation : ActivationWithinMaxEffective Preset.mainnet)
    -- The horizon precedes the next scheduled fork.
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    -- An assumption on the anchor: its registry leaves room up to the horizon.
    (room : AnchorRegistryRoom Preset.mainnet anchorState horizon)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    (unslashed : HonestCountedStatesUnslashed (e := e) limit)
    (scoreFits : config.ProposerScoreFits Preset.mainnet (2 * 10 ^ 17))
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- The deep balance drift, past depth 4 and up to `pinDeepLimit`.
    --
    -- The limit is 4, so it holds of every run.
    (deepBalance : PinDeepBalanceDriftWithin (e := e) g limit)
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
    -- An assumption on the run: the first slot's epoch is at least two.
    --
    -- It is also after the epoch of the anchor state.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot Preset.mainnet firstSlot)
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
    -- Otherwise core stake on a run past depth 4 was slashed near such a state.
    --
    -- It asks for a call past depth 4 and up to `pinDeepLimit`, which is 4, so it never holds.
    PinDeepCoreSlashed (e := e) g limit u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys := by
  -- Every fact read about the configuration reads no fork epoch, so it holds for the member.
  obtain ⟨-, -, _, _, _, _, _, _, _, _, _, rfl⟩ := scheduled
  exact Execution.confirmedWalk_end_on_honest_heads_pq_of_windowsRead pq upgraded
    ⟨Config.upgradeDelayFits_mainnet.1, Config.upgradeDelayFits_mainnet.2⟩ pre possessed genesis
    anchorGenesis
    anchored anchorSlot anchorBoundary initial anchorHeader anchorZero sync slots fits admitted
    votes prompt windows fit minLookahead exitWindow ring long parameters
    half maxAligned (fun _ => ⟨by decide, by decide⟩) increment
    band delay (by dsimp only [Config.withForkEpochs]; decide)
    caps activation RingWindow.mainnet windowVoterStakeFits_mainnet (fun _ => by decide)
    (by decide)
    ⟨Config.headWeightsFit_mainnet.1, Config.headWeightsFit_mainnet.2⟩ forkWindow room bounded roots
    absent unslashed
    checkpointStakeFits_mainnet
    scoreFits enough terminal deepBalance
    ⟨ExitChurnOrder.mainnet.1, ExitChurnOrder.mainnet.2, ExitChurnOrder.mainnet.3,
      ExitChurnOrder.mainnet.4, ExitChurnOrder.mainnet.5⟩ byzantine
    included windowsRead
    reference caller counts confirmationEpoch anchorEpochBefore upToDate atSlots calls obligations
    slotOk nextOk followingOk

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
    -- An assumption on the anchor: its epoch is after the Izar fork epoch.
    (upgraded : config.IZAR_FORK_EPOCH < getCurrentEpoch anchorState)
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
    (sync : e.Synchronous Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit)
    (fit : config.CommitteeWindowsFit Preset.mainnet)
    (minLookahead : 1 ≤ Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat)
    (exitWindow : Preset.mainnet.SeedLookaheadAtLeastThree)
    (ring : Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat + 3 <
      Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (long : 1 < Preset.mainnet.SLOTS_PER_EPOCH)
    (parameters : DirectSafety.Parameters Preset.mainnet)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (maxAligned : MaxEffectiveBalancesAligned Preset.mainnet)
    (increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (band : Preset.mainnet.IncrementWithinUpwardBand)
    (delay : Preset.mainnet.InclusionDelayPositive)
    (caps : CapOrder Preset.mainnet) (activation : ActivationWithinMaxEffective Preset.mainnet)
    -- The horizon precedes the next scheduled fork.
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    -- The genesis registry has at most `2^20` validators.
    (genesisSize : g.state.validators.data.size ≤ 2 ^ 20)
    -- The anchor is within the horizon, which is below `2^30` epochs.
    (anchorWithin : getCurrentEpoch anchorState ≤ horizon) (small : horizon.toNat < 2 ^ 30)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    (unslashed : HonestCountedStatesUnslashed (e := e) limit)
    (scoreFits : config.ProposerScoreFits Preset.mainnet (2 * 10 ^ 17))
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- The deep balance drift, past depth 4 and up to `pinDeepLimit`.
    --
    -- The limit is 4, so it holds of every run.
    (deepBalance : PinDeepBalanceDriftWithin (e := e) g limit)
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
    -- An assumption on the run: the first slot's epoch is at least two.
    --
    -- It is also after the epoch of the anchor state.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot Preset.mainnet firstSlot)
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
    -- Otherwise core stake on a run past depth 4 was slashed near such a state.
    --
    -- It asks for a call past depth 4 and up to `pinDeepLimit`, which is 4, so it never holds.
    PinDeepCoreSlashed (e := e) g limit u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys :=
  Execution.confirmedWalk_end_on_honest_heads_pq_mainnet_of_windowsRead
    (room := AnchorRegistryRoom.of_genesis_mainnet genesis pre genesisSize anchorWithin small)
    scheduled pq upgraded pre possessed genesis anchorGenesis anchored anchorSlot anchorBoundary
    initial anchorHeader anchorZero sync slots fits admitted votes prompt windows fit minLookahead
    exitWindow ring long parameters half maxAligned increment band delay caps activation forkWindow
    bounded roots absent unslashed scoreFits enough terminal deepBalance byzantine included
    windowsRead reference caller counts confirmationEpoch anchorEpochBefore upToDate atSlots calls
    obligations slotOk nextOk followingOk

/-- On mainnet, from PQ the root stored by an honest call lies on each up-to-date honest head.

The preset gives the ring window and the fit of four attesting sets at the PQ cap.

The configuration gives the fit of the head weights.

Each near honest receiver reads its committee window, by the held-head advance.

The theorem also covers runs with slashed core members, if each call leaves `margin` for them.

On mainnet a member slashed after the branches split costs at most 152 ETH per branch.

So a margin of 304 ETH for each such member always covers it.

If the new slashings near a call cost more than `margin`, the theorem says nothing (`PinSlashOver`).

The reserve charges an older slashing for its exit and its correlation penalty, near those only.

It charges that penalty nine times at the member's stored maximum (`pinCorrelation`).

Without one, margin `0` gives the uncharged statement, with `PinCoreSlashed` as its alternative.

That is `confirmedWalk_mainnet_uncharged`.

The other premises and the alternatives are those of the theorem at every preset. -/
theorem Execution.confirmedWalk_end_on_honest_heads_pq_mainnet [DecidablePred (· ∈ J)]
    {Δ limit margin : ℕ} {horizon : Epoch} {anchor : Store Preset.mainnet fork}
    {g : ForkedBeaconState Preset.mainnet}
    {start : RunStart} {step : BlockStep} {limits : BlockLimits} {budget epochs lastEpoch : ℕ}
    -- A configuration that is mainnet with a finite, ordered fork schedule.
    (scheduled : config.ScheduledFrom Config.mainnet)
    -- PQ and every later fork.
    (pq : .pq ≤ fork)
    -- An assumption on the anchor: its epoch is after the Izar fork epoch.
    (upgraded : config.IZAR_FORK_EPOCH < getCurrentEpoch anchorState)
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
    (sync : e.Synchronous Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit)
    (fit : config.CommitteeWindowsFit Preset.mainnet)
    (minLookahead : 1 ≤ Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat)
    (exitWindow : Preset.mainnet.SeedLookaheadAtLeastThree)
    (ring : Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat + 3 <
      Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (long : 1 < Preset.mainnet.SLOTS_PER_EPOCH)
    (parameters : DirectSafety.Parameters Preset.mainnet)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (maxAligned : MaxEffectiveBalancesAligned Preset.mainnet)
    (increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (band : Preset.mainnet.IncrementWithinUpwardBand)
    (delay : Preset.mainnet.InclusionDelayPositive)
    (caps : CapOrder Preset.mainnet) (activation : ActivationWithinMaxEffective Preset.mainnet)
    -- The horizon precedes the next scheduled fork.
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    -- An assumption on the anchor: its registry leaves room up to the horizon.
    (room : AnchorRegistryRoom Preset.mainnet anchorState horizon)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    (unslashed : HonestCountedStatesUnslashed (e := e) limit)
    (scoreFits : config.ProposerScoreFits Preset.mainnet (2 * 10 ^ 17))
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- The deep balance drift, past depth 4 and up to `pinDeepLimit`.
    --
    -- The limit is 4, so it holds of every run.
    (deepBalance : PinDeepBalanceDriftWithin (e := e) g limit)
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
    -- An assumption on the run: the first slot's epoch is at least two.
    --
    -- It is also after the epoch of the anchor state.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot Preset.mainnet firstSlot)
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
    -- Otherwise core stake on a run past depth 4 was slashed near such a state.
    --
    -- It asks for a call past depth 4 and up to `pinDeepLimit`, which is 4, so it never holds.
    PinDeepCoreSlashed (e := e) g limit u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys :=
  Execution.confirmedWalk_end_on_honest_heads_pq_mainnet_of_windowsRead scheduled pq upgraded pre
  possessed
    genesis anchorGenesis anchored anchorSlot anchorBoundary initial anchorHeader anchorZero sync
    slots fits
    admitted votes prompt windows fit minLookahead exitWindow ring long parameters
    half maxAligned
    increment band delay caps activation forkWindow room bounded roots absent
    unslashed scoreFits enough terminal deepBalance byzantine included
    (heldAdvance.receiverCommitteeWindowsRead forkWindow pq RingWindow.mainnet fit slots pre
      genesis anchored initial anchorSlot bounded room absent)
    reference caller
    (fun parentRoot parent n callerHead _ =>
      heldAdvance.nearWindowCounts forkWindow bounded caller parentRoot parent n callerHead)
    confirmationEpoch anchorEpochBefore upToDate atSlots calls
    obligations slotOk nextOk followingOk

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
    -- An assumption on the anchor: its epoch is after the Izar fork epoch.
    (upgraded : config.IZAR_FORK_EPOCH < getCurrentEpoch anchorState)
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
    (sync : e.Synchronous Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit)
    (fit : config.CommitteeWindowsFit Preset.mainnet)
    (minLookahead : 1 ≤ Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat)
    (exitWindow : Preset.mainnet.SeedLookaheadAtLeastThree)
    (ring : Preset.mainnet.MIN_SEED_LOOKAHEAD.toNat + 3 <
      Preset.mainnet.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (long : 1 < Preset.mainnet.SLOTS_PER_EPOCH)
    (parameters : DirectSafety.Parameters Preset.mainnet)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (maxAligned : MaxEffectiveBalancesAligned Preset.mainnet)
    (increment : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (band : Preset.mainnet.IncrementWithinUpwardBand)
    (delay : Preset.mainnet.InclusionDelayPositive)
    (caps : CapOrder Preset.mainnet) (activation : ActivationWithinMaxEffective Preset.mainnet)
    -- The horizon precedes the next scheduled fork.
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    -- The genesis registry has at most `2^20` validators.
    (genesisSize : g.state.validators.data.size ≤ 2 ^ 20)
    -- The anchor is within the horizon, which is below `2^30` epochs.
    (anchorWithin : getCurrentEpoch anchorState ≤ horizon) (small : horizon.toNat < 2 ^ 30)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    (unslashed : HonestCountedStatesUnslashed (e := e) limit)
    (scoreFits : config.ProposerScoreFits Preset.mainnet (2 * 10 ^ 17))
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- The deep balance drift, past depth 4 and up to `pinDeepLimit`.
    --
    -- The limit is 4, so it holds of every run.
    (deepBalance : PinDeepBalanceDriftWithin (e := e) g limit)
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
    -- An assumption on the run: the first slot's epoch is at least two.
    --
    -- It is also after the epoch of the anchor state.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot Preset.mainnet firstSlot)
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
    -- Otherwise core stake on a run past depth 4 was slashed near such a state.
    --
    -- It asks for a call past depth 4 and up to `pinDeepLimit`, which is 4, so it never holds.
    PinDeepCoreSlashed (e := e) g limit u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys :=
  Execution.confirmedWalk_end_on_honest_heads_pq_mainnet
    (room := AnchorRegistryRoom.of_genesis_mainnet genesis pre genesisSize anchorWithin small)
    scheduled pq upgraded pre possessed genesis anchorGenesis anchored anchorSlot anchorBoundary
    initial anchorHeader anchorZero sync slots fits admitted votes prompt windows fit minLookahead
    exitWindow ring long parameters half maxAligned increment band delay caps activation forkWindow
    bounded roots absent unslashed scoreFits enough terminal deepBalance byzantine included
    heldAdvance reference caller confirmationEpoch anchorEpochBefore upToDate atSlots calls
    obligations slotOk nextOk followingOk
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

The preset gives the ring window and the fit of four attesting sets at the PQ cap.

The configuration gives the fit of the head weights.

The theorem also covers runs with slashed core members, if each call leaves `margin` for them.

On mainnet a member slashed after the branches split costs at most 152 ETH per branch.

So a margin of 304 ETH for each such member always covers it.

If the new slashings near a call cost more than `margin`, the theorem says nothing (`PinSlashOver`).

The reserve charges an older slashing for its exit and its correlation penalty, near those only.

It charges that penalty nine times at the member's stored maximum (`pinCorrelation`).

Without one, margin `0` gives the uncharged statement, with `PinCoreSlashed` as its alternative.

That is `confirmedWalk_minimal_windowsRead_uncharged`.

The other premises and the alternatives are those of the `windowsRead` form at every preset. -/
theorem Execution.confirmedWalk_end_on_honest_heads_pq_minimal_of_windowsRead
    [DecidablePred (· ∈ J)]
    {Δ limit margin : ℕ} {horizon : Epoch} {anchor : Store Preset.minimal fork}
    {g : ForkedBeaconState Preset.minimal}
    -- A configuration that is minimal with a finite, ordered fork schedule.
    (scheduled : config.ScheduledFrom Config.minimal)
    -- PQ and every later fork.
    (pq : .pq ≤ fork)
    -- An assumption on the anchor: its epoch is after the Izar fork epoch.
    (upgraded : config.IZAR_FORK_EPOCH < getCurrentEpoch anchorState)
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
    (sync : e.Synchronous Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit)
    (fit : config.CommitteeWindowsFit Preset.minimal)
    (minLookahead : 1 ≤ Preset.minimal.MIN_SEED_LOOKAHEAD.toNat)
    (exitWindow : Preset.minimal.SeedLookaheadAtLeastThree)
    (ring : Preset.minimal.MIN_SEED_LOOKAHEAD.toNat + 3 <
      Preset.minimal.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (long : 1 < Preset.minimal.SLOTS_PER_EPOCH)
    (parameters : DirectSafety.Parameters Preset.minimal)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (maxAligned : MaxEffectiveBalancesAligned Preset.minimal)
    (increment : Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (band : Preset.minimal.IncrementWithinUpwardBand)
    (delay : Preset.minimal.InclusionDelayPositive)
    (caps : CapOrder Preset.minimal) (activation : ActivationWithinMaxEffective Preset.minimal)
    -- The horizon precedes the next scheduled fork.
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    -- An assumption on the anchor: its registry leaves room up to the horizon.
    (room : AnchorRegistryRoom Preset.minimal anchorState horizon)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    (unslashed : HonestCountedStatesUnslashed (e := e) limit)
    (scoreFits : config.ProposerScoreFits Preset.minimal (2 * 10 ^ 17))
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- The deep balance drift, past depth 4 and up to `pinDeepLimit`.
    --
    -- The limit is 4, so it holds of every run.
    (deepBalance : PinDeepBalanceDriftWithin (e := e) g limit)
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
    -- An assumption on the run: the first slot's epoch is at least two.
    --
    -- It is also after the epoch of the anchor state.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot Preset.minimal firstSlot)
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
    -- Otherwise core stake on a run past depth 4 was slashed near such a state.
    --
    -- It asks for a call past depth 4 and up to `pinDeepLimit`, which is 4, so it never holds.
    PinDeepCoreSlashed (e := e) g limit u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys := by
  -- Every fact read about the configuration reads no fork epoch, so it holds for the member.
  obtain ⟨-, -, _, _, _, _, _, _, _, _, _, rfl⟩ := scheduled
  exact Execution.confirmedWalk_end_on_honest_heads_pq_of_windowsRead pq upgraded
    ⟨Config.upgradeDelayFits_minimal.1, Config.upgradeDelayFits_minimal.2⟩ pre possessed genesis
    anchorGenesis
    anchored anchorSlot anchorBoundary initial anchorHeader anchorZero sync slots fits admitted
    votes prompt windows fit minLookahead exitWindow ring long parameters
    half maxAligned (fun _ => ⟨by decide, by decide⟩) increment
    band delay (by dsimp only [Config.withForkEpochs]; decide)
    caps activation RingWindow.minimal windowVoterStakeFits_minimal (fun _ => by decide)
    (by decide)
    ⟨Config.headWeightsFit_minimal.1, Config.headWeightsFit_minimal.2⟩ forkWindow room bounded roots
    absent unslashed
    checkpointStakeFits_minimal
    scoreFits enough terminal deepBalance
    ⟨ExitChurnOrder.minimal.1, ExitChurnOrder.minimal.2, ExitChurnOrder.minimal.3,
      ExitChurnOrder.minimal.4, ExitChurnOrder.minimal.5⟩ byzantine
    included windowsRead
    reference caller counts confirmationEpoch anchorEpochBefore upToDate atSlots calls obligations
    slotOk nextOk followingOk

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
    -- An assumption on the anchor: its epoch is after the Izar fork epoch.
    (upgraded : config.IZAR_FORK_EPOCH < getCurrentEpoch anchorState)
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
    (sync : e.Synchronous Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit)
    (fit : config.CommitteeWindowsFit Preset.minimal)
    (minLookahead : 1 ≤ Preset.minimal.MIN_SEED_LOOKAHEAD.toNat)
    (exitWindow : Preset.minimal.SeedLookaheadAtLeastThree)
    (ring : Preset.minimal.MIN_SEED_LOOKAHEAD.toNat + 3 <
      Preset.minimal.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (long : 1 < Preset.minimal.SLOTS_PER_EPOCH)
    (parameters : DirectSafety.Parameters Preset.minimal)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (maxAligned : MaxEffectiveBalancesAligned Preset.minimal)
    (increment : Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (band : Preset.minimal.IncrementWithinUpwardBand)
    (delay : Preset.minimal.InclusionDelayPositive)
    (caps : CapOrder Preset.minimal) (activation : ActivationWithinMaxEffective Preset.minimal)
    -- The horizon precedes the next scheduled fork.
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    -- The genesis registry has at most `2^20` validators.
    (genesisSize : g.state.validators.data.size ≤ 2 ^ 20)
    -- The anchor is within the horizon, which is below `2^30` epochs.
    (anchorWithin : getCurrentEpoch anchorState ≤ horizon) (small : horizon.toNat < 2 ^ 30)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    (unslashed : HonestCountedStatesUnslashed (e := e) limit)
    (scoreFits : config.ProposerScoreFits Preset.minimal (2 * 10 ^ 17))
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- The deep balance drift, past depth 4 and up to `pinDeepLimit`.
    --
    -- The limit is 4, so it holds of every run.
    (deepBalance : PinDeepBalanceDriftWithin (e := e) g limit)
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
    -- An assumption on the run: the first slot's epoch is at least two.
    --
    -- It is also after the epoch of the anchor state.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot Preset.minimal firstSlot)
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
    -- Otherwise core stake on a run past depth 4 was slashed near such a state.
    --
    -- It asks for a call past depth 4 and up to `pinDeepLimit`, which is 4, so it never holds.
    PinDeepCoreSlashed (e := e) g limit u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys :=
  Execution.confirmedWalk_end_on_honest_heads_pq_minimal_of_windowsRead
    (room := AnchorRegistryRoom.of_genesis_minimal genesis pre genesisSize anchorWithin small)
    scheduled pq upgraded pre possessed genesis anchorGenesis anchored anchorSlot anchorBoundary
    initial anchorHeader anchorZero sync slots fits admitted votes prompt windows fit minLookahead
    exitWindow ring long parameters half maxAligned increment band delay caps activation forkWindow
    bounded roots absent unslashed scoreFits enough terminal deepBalance byzantine included
    windowsRead reference caller counts confirmationEpoch anchorEpochBefore upToDate atSlots calls
    obligations slotOk nextOk followingOk

/-- On minimal, from PQ the root stored by an honest call lies on each up-to-date honest head.

The preset gives the ring window and the fit of four attesting sets at the PQ cap.

The configuration gives the fit of the head weights.

Each near honest receiver reads its committee window, by the held-head advance.

The theorem also covers runs with slashed core members, if each call leaves `margin` for them.

On mainnet a member slashed after the branches split costs at most 152 ETH per branch.

So a margin of 304 ETH for each such member always covers it.

If the new slashings near a call cost more than `margin`, the theorem says nothing (`PinSlashOver`).

The reserve charges an older slashing for its exit and its correlation penalty, near those only.

It charges that penalty nine times at the member's stored maximum (`pinCorrelation`).

Without one, margin `0` gives the uncharged statement, with `PinCoreSlashed` as its alternative.

That is `confirmedWalk_minimal_uncharged`.

The other premises and the alternatives are those of the theorem at every preset. -/
theorem Execution.confirmedWalk_end_on_honest_heads_pq_minimal [DecidablePred (· ∈ J)]
    {Δ limit margin : ℕ} {horizon : Epoch} {anchor : Store Preset.minimal fork}
    {g : ForkedBeaconState Preset.minimal}
    {start : RunStart} {step : BlockStep} {limits : BlockLimits} {budget epochs lastEpoch : ℕ}
    -- A configuration that is minimal with a finite, ordered fork schedule.
    (scheduled : config.ScheduledFrom Config.minimal)
    -- PQ and every later fork.
    (pq : .pq ≤ fork)
    -- An assumption on the anchor: its epoch is after the Izar fork epoch.
    (upgraded : config.IZAR_FORK_EPOCH < getCurrentEpoch anchorState)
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
    (sync : e.Synchronous Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit)
    (fit : config.CommitteeWindowsFit Preset.minimal)
    (minLookahead : 1 ≤ Preset.minimal.MIN_SEED_LOOKAHEAD.toNat)
    (exitWindow : Preset.minimal.SeedLookaheadAtLeastThree)
    (ring : Preset.minimal.MIN_SEED_LOOKAHEAD.toNat + 3 <
      Preset.minimal.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (long : 1 < Preset.minimal.SLOTS_PER_EPOCH)
    (parameters : DirectSafety.Parameters Preset.minimal)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (maxAligned : MaxEffectiveBalancesAligned Preset.minimal)
    (increment : Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (band : Preset.minimal.IncrementWithinUpwardBand)
    (delay : Preset.minimal.InclusionDelayPositive)
    (caps : CapOrder Preset.minimal) (activation : ActivationWithinMaxEffective Preset.minimal)
    -- The horizon precedes the next scheduled fork.
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    -- An assumption on the anchor: its registry leaves room up to the horizon.
    (room : AnchorRegistryRoom Preset.minimal anchorState horizon)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    (unslashed : HonestCountedStatesUnslashed (e := e) limit)
    (scoreFits : config.ProposerScoreFits Preset.minimal (2 * 10 ^ 17))
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- The deep balance drift, past depth 4 and up to `pinDeepLimit`.
    --
    -- The limit is 4, so it holds of every run.
    (deepBalance : PinDeepBalanceDriftWithin (e := e) g limit)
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
    -- An assumption on the run: the first slot's epoch is at least two.
    --
    -- It is also after the epoch of the anchor state.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot Preset.minimal firstSlot)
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
    -- Otherwise core stake on a run past depth 4 was slashed near such a state.
    --
    -- It asks for a call past depth 4 and up to `pinDeepLimit`, which is 4, so it never holds.
    PinDeepCoreSlashed (e := e) g limit u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys :=
  Execution.confirmedWalk_end_on_honest_heads_pq_minimal_of_windowsRead scheduled pq upgraded pre
  possessed
    genesis anchorGenesis anchored anchorSlot anchorBoundary initial anchorHeader anchorZero sync
    slots fits
    admitted votes prompt windows fit minLookahead exitWindow ring long parameters
    half maxAligned
    increment band delay caps activation forkWindow room bounded roots absent
    unslashed scoreFits enough terminal deepBalance byzantine included
    (heldAdvance.receiverCommitteeWindowsRead forkWindow pq RingWindow.minimal fit slots pre
      genesis anchored initial anchorSlot bounded room absent)
    reference caller
    (fun parentRoot parent n callerHead _ =>
      heldAdvance.nearWindowCounts forkWindow bounded caller parentRoot parent n callerHead)
    confirmationEpoch anchorEpochBefore upToDate atSlots calls
    obligations slotOk nextOk followingOk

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
    -- An assumption on the anchor: its epoch is after the Izar fork epoch.
    (upgraded : config.IZAR_FORK_EPOCH < getCurrentEpoch anchorState)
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
    (sync : e.Synchronous Δ) (slots : 0 < config.SLOT_DURATION_MS)
    (fits : DelayFits fork config genesisTimeMs Δ) (admitted : BlocksAdmitted e 0 Δ limit)
    (votes : ValidatedDutyVotes (e := e) limit) (prompt : Prompt e limit)
    (windows : AssignmentWindowAgreement (e := e) limit)
    (fit : config.CommitteeWindowsFit Preset.minimal)
    (minLookahead : 1 ≤ Preset.minimal.MIN_SEED_LOOKAHEAD.toNat)
    (exitWindow : Preset.minimal.SeedLookaheadAtLeastThree)
    (ring : Preset.minimal.MIN_SEED_LOOKAHEAD.toNat + 3 <
      Preset.minimal.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (long : 1 < Preset.minimal.SLOTS_PER_EPOCH)
    (parameters : DirectSafety.Parameters Preset.minimal)
    (half : 2 * config.CONFIRMATION_BYZANTINE_THRESHOLD.toNat ≤ 100)
    (maxAligned : MaxEffectiveBalancesAligned Preset.minimal)
    (increment : Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat % 100 = 0)
    (band : Preset.minimal.IncrementWithinUpwardBand)
    (delay : Preset.minimal.InclusionDelayPositive)
    (caps : CapOrder Preset.minimal) (activation : ActivationWithinMaxEffective Preset.minimal)
    -- The horizon precedes the next scheduled fork.
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    -- The genesis registry has at most `2^20` validators.
    (genesisSize : g.state.validators.data.size ≤ 2 ^ 20)
    -- The anchor is within the horizon, which is below `2^30` epochs.
    (anchorWithin : getCurrentEpoch anchorState ≤ horizon) (small : horizon.toNat < 2 ^ 30)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    (roots : HeldBlockStateRootsNonzero (e := e) limit) (absent : AnchorParentAbsent (e := e) limit)
    (unslashed : HonestCountedStatesUnslashed (e := e) limit)
    (scoreFits : config.ProposerScoreFits Preset.minimal (2 * 10 ^ 17))
    (enough : HeldRunStakeFloor (e := e) pre horizon limit)
    (terminal : HeldTerminalStakeFloor (e := e) horizon limit)
    -- The deep balance drift, past depth 4 and up to `pinDeepLimit`.
    --
    -- The limit is 4, so it holds of every run.
    (deepBalance : PinDeepBalanceDriftWithin (e := e) g limit)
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
    -- An assumption on the run: the first slot's epoch is at least two.
    --
    -- It is also after the epoch of the anchor state.
    (confirmationEpoch : 2 ≤ computeEpochAtSlot Preset.minimal firstSlot)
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
    -- Otherwise core stake on a run past depth 4 was slashed near such a state.
    --
    -- It asks for a call past depth 4 and up to `pinDeepLimit`, which is 4, so it never holds.
    PinDeepCoreSlashed (e := e) g limit u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys :=
  Execution.confirmedWalk_end_on_honest_heads_pq_minimal
    (room := AnchorRegistryRoom.of_genesis_minimal genesis pre genesisSize anchorWithin small)
    scheduled pq upgraded pre possessed genesis anchorGenesis anchored anchorSlot anchorBoundary
    initial anchorHeader anchorZero sync slots fits admitted votes prompt windows fit minLookahead
    exitWindow ring long parameters half maxAligned increment band delay caps activation forkWindow
    bounded roots absent unslashed scoreFits enough terminal deepBalance byzantine included
    heldAdvance reference caller confirmationEpoch anchorEpochBefore upToDate atSlots calls
    obligations slotOk nextOk followingOk
end

end EthLib.Consensus.Models.Network
