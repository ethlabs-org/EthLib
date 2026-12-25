module

public import EthLib.Consensus.Proofs.ConfirmationSafety.FastConfirmationSafety
import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CheckpointConsistency
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinSlashCharge
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDrift
import EthLib.Consensus.Proofs.Time

/-!
# Proofs: fast confirmation without a charge for slashed core members

The headlines charge each call for slashed core members, through its reserve and its margin.

This file gives the statements without that charge, on mainnet and on minimal.

Their calls leave no margin, and their reserve drops the correlation penalties.

It still prices the rewards and debits that possible slashings can cause.

The statements say nothing once a core member is slashed.

They follow from the headlines at margin `0`.

So on both presets those two charges cost nothing in a run without a slashed core member.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models Serialization.Ssz SszType

variable {preset : Preset} {fork : Fork} {config : Config}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config .bls sources anchorState anchorBlock assignment
    genesisTimeMs) J}
  {optimistic : ℕ → OptimisticStore preset fork}

/-! ## The obligations of a call without the charge -/

/-- The pin reserve of a call without its charge for slashing penalties, `pinCorrelation`. -/
def pinReserveUncharged (config : Config)
    (state ancestor finalizedState : BeaconState preset fork) : ℕ :=
  pinReserve config state ancestor finalizedState -
    if pinDepth state finalizedState ≤ 4 then 9 * pinCorrelation state finalizedState else 0

/-- From PQ within depth 4 the reserve is the uncharged one plus the charge.

So the subtraction in `pinReserveUncharged` loses nothing there. -/
theorem pinReserveUncharged_add (pq : .pq ≤ fork) (config : Config)
    {state finalizedState : BeaconState preset fork} (shallow : pinDepth state finalizedState ≤ 4)
    (ancestor : BeaconState preset fork) :
    pinReserveUncharged config state ancestor finalizedState +
        9 * pinCorrelation state finalizedState =
      pinReserve config state ancestor finalizedState := by
  have whole := pinReserve_of_pq pq config shallow ancestor
  unfold pinCallAllowance at whole
  unfold pinReserveUncharged
  rw [ite_eq_left shallow]
  omega

/-- `CallObligations` at margin `0` without the reserve's charge for slashing penalties. -/
def CallObligationsUncharged [DecidablePred (· ∈ J)] (limit : ℕ) (u : ValidatorIndex)
    (optimistic : ℕ → OptimisticStore preset fork) (n : ℕ) (fcr after : FastConfirmationStore) :
    Prop :=
  ∀ (head : ForkChoiceNode) (slot : Slot) (start : Root) (source : BeaconState preset fork)
    (chain later : List Root),
    ((e.world n).state u).getHead config = .ok head →
    ((e.world n).state u).getCurrentSlot config = .ok slot →
    ((e.world n).state u).SelectsStart config (optimistic n) after fcr.confirmedRoot head.root slot
      start →
    ((e.world n).state u).checkpointState after.currentEpochObservedJustifiedCheckpoint =
      .ok source →
    ((e.world n).state u).getAncestorRoots head.root start =
      .ok (chain ++ after.confirmedRoot :: later) →
    -- They are the count bounds, which carry the call's uncharged reserve.
    (∀ slot (pulled anc fin : BeaconState preset fork) (target : Checkpoint),
      ((e.world n).state u).getCurrentSlot config = .ok slot →
      isStartSlotAtEpoch preset slot = .ok false →
      ((e.world n).state u).getPulledUpHeadState config head.root = .ok pulled →
      ((e.world n).state u).getCurrentTarget config head.root = .ok target →
      ((e.world n).state u).blockStates[target.root]? = some anc →
      (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
        ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin) →
      (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
      TargetCountBounds (e := e) (pinReserveUncharged config pulled anc fin) u n head.root) ∧
    -- The other parts are those of `CallObligations`.
    AcceptedRealizedRecent ((e.world n).state u) (chain ++ [after.confirmedRoot]) ∧
    AcceptedRealizedHead ((e.world n).state u) config head.root (chain ++ [after.confirmedRoot]) ∧
    ∀ member ∈ chain ++ [after.confirmedRoot],
      MemberObligations (e := e) u n head.root after.currentEpochObservedJustifiedCheckpoint source
        slot member limit

/-- **The finalized state that a call reads is on the run from genesis to its pulled-up head.** -/
theorem Execution.finalized_runs_of_call {limit : ℕ} {horizon : Epoch} {anchor : Store preset fork}
    -- A run leads from `g` to the anchor state.
    {g : ForkedBeaconState preset} (pre : Run config .bls g ⟨fork, anchorState⟩)
    -- The state `g` is a genesis built from deposits.
    (genesis : Genesis config .bls g)
    -- The store `anchor` is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Every honest store starts at the anchor store, and a slot lasts a positive time.
    (initial : ∀ x ∈ J, e.start x = anchor) (slots : 0 < config.SLOT_DURATION_MS)
    -- An epoch has a slot, and the preset meets the conditions of the direct safety proof.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (parameters : DirectSafety.Parameters preset)
    -- The horizon is before the first epoch of the next consensus fork, if there is one.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- Up to the limit, honest stores read current epochs at most `horizon`.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- Up to the limit, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) limit)
    -- The caller `u` is honest, and event `n` happens by the time `limit`.
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ} (callTime : (e.world n).time ≤ limit)
    {head : Root} {pulled anc fin : BeaconState preset fork} {target : Checkpoint}
    -- The caller's pulled-up state of `head` is `pulled`.
    (pulledOk : ((e.world n).state u).getPulledUpHeadState config head = .ok pulled)
    -- The caller's current target in the chain of `head` is `target`.
    (targetOk : ((e.world n).state u).getCurrentTarget config head = .ok target)
    -- The caller's store holds the state `anc` of the target's block.
    (ancOk : ((e.world n).state u).blockStates[target.root]? = some anc)
    -- If the finalized epoch of `anc` is after the anchor's, the caller holds `fin` at its root.
    (finHeld : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin)
    -- If the finalized epoch of `anc` is at most the anchor's, `fin` is the anchor state.
    (finAnchor : anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) :
    -- A run leads from `g` to the finalized state `fin`.
    Nonempty (Run config .bls g ⟨fork, fin⟩) ∧
      -- A run leads from `fin` to the pulled-up state `pulled`.
      Nonempty (Run config .bls ⟨fork, fin⟩ ⟨fork, pulled⟩) := by
  obtain ⟨sound, -, -⟩ := DirectSafety.run_justified_separated pre genesis
  have reached := e.forwardReachableWith (anchorState := anchorState) (anchorBlock := anchorBlock)
    (fun a member => (initial a member) ▸ Store.ForwardReachableWith.anchor anchored) n u caller
  obtain ⟨epoch, checkpoint, epochOk, checkpointOk, rfl⟩ :=
    Store.getCurrentTarget_eq_ok_iff.mp targetOk
  dsimp only at ancOk
  -- The target block's state finalized an epoch up to the store's.
  have ancLe : anc.finalizedCheckpoint.epoch ≤ epoch :=
    UInt64.le_trans (((reached.reachable.ordered_finalized sound).2) ancOk)
      (UInt64.le_trans (reached.reachable.finalized_le_justified sound)
        (reached.forwardReachable.justified_epoch_le_current sound slots
          (UInt64.le_of_eq anchorSlot) epochOk).1)
  obtain ⟨-, -, -, ancReads⟩ :=
    Store.Reachable.finalizedState_of_blockState reached.reachable sound anchorSlot parameters
      (roots u caller n callTime) ancOk
  have pulledEpoch := reached.forwardReachable.pulledUpHeadState_epoch positive epochOk pulledOk
  -- The pulled-up state is the head's state, or that state processed to a later slot.
  obtain ⟨headState, headStored, reach⟩ : ∃ headState : BeaconState preset fork,
      ((e.world n).state u).blockStates[head]? = some headState ∧
        (pulled = headState ∨ ∃ slot, processSlots config .bls headState slot = .ok pulled) := by
    have parsed := pulledOk
    simp only [Store.getPulledUpHeadState, bind_ok_iff] at parsed
    obtain ⟨headState, headOk, current, -, parsed⟩ := parsed
    refine ⟨headState, Store.blockState_ok_iff.mp headOk, ?_⟩
    split at parsed
    · simp only [bind_ok_iff] at parsed
      obtain ⟨boundary, -, processed⟩ := parsed
      exact .inr ⟨boundary, mapError_ok_iff.mp processed⟩
    · simp only [pure, Except.pure, Except.ok.injEq] at parsed
      exact .inl parsed.symm
  -- Take the pulled-up state itself as the state that a store counts.
  obtain ⟨-, -, split, toFin, ⟨fromFin⟩, ⟨toPulled⟩, -, -, -⟩ :=
    setting_runs_of_call anchored initial anchorSlot positive genesis pre forkWindow bounded
      caller callTime pulledOk targetOk ancOk finHeld finAnchor ancReads caller callTime
      (fun _ _ _ left right => Option.some.inj (left.symm.trans right)) headStored reach
      (fun guard => by
        rw [Store.getCheckpointBlock_trans checkpointOk ancLe]
        exact ancReads guard)
      (UInt64.le_of_eq pulledEpoch.symm)
      (by rw [pulledEpoch]; exact bounded u caller n epoch callTime epochOk)
  exact ⟨toFin, ⟨fromFin.append toPulled⟩⟩

/-- **Without a slashed core member, the uncharged obligations of a call are the charged ones.** -/
theorem Execution.callObligations_of_uncharged [DecidablePred (· ∈ J)] {limit : ℕ}
    {horizon : Epoch} {anchor : Store preset fork} {g : ForkedBeaconState preset}
    -- The fork is PQ or later, and a run leads from `g` to the anchor state.
    (pq : .pq ≤ fork) (pre : Run config .bls g ⟨fork, anchorState⟩)
    -- The state `g` is a genesis built from deposits.
    (genesis : Genesis config .bls g)
    -- The store `anchor` is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Every honest store starts at the anchor store, and a slot lasts a positive time.
    (initial : ∀ x ∈ J, e.start x = anchor) (slots : 0 < config.SLOT_DURATION_MS)
    -- An epoch has a slot, and the preset meets the conditions of the direct safety proof.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (parameters : DirectSafety.Parameters preset)
    -- The horizon is before the first epoch of the next consensus fork, if there is one.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- Up to the limit, honest stores read current epochs at most `horizon`.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- Up to the limit, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) limit)
    -- Up to the limit, no core member near a state that an honest store reads is slashed.
    (none : ¬ PinCoreSlashed (e := e) g limit)
    -- The caller `u` is honest, and event `n` happens by the time `limit`.
    {u : ValidatorIndex} (caller : u ∈ J) {n : ℕ} (callTime : (e.world n).time ≤ limit)
    {fcr after : FastConfirmationStore}
    -- The call at event `n` has its obligations without the charge for slashing penalties.
    (obligations : CallObligationsUncharged (e := e) limit u optimistic n fcr after) :
    -- The call then has its charged obligations at margin `0`.
    CallObligations (e := e) 0 limit u optimistic n fcr after := by
  intro head slot start source chain later headOk slotOk selects sourceOk rootsOk
  obtain ⟨counts, rest⟩ :=
    obligations head slot start source chain later headOk slotOk selects sourceOk rootsOk
  refine ⟨fun slot' pulled anc fin target slotOk' inside pulledOk targetOk ancOk finHeld
    finAnchor => ?_, rest⟩
  have bounds := counts slot' pulled anc fin target slotOk' inside pulledOk targetOk ancOk finHeld
    finAnchor
  -- The charge is zero, since the finalized state is on the run to the call's head.
  have same : pinReserveUncharged config pulled anc fin = 0 + pinReserve config pulled anc fin := by
    unfold pinReserveUncharged
    by_cases shallow : pinDepth pulled fin ≤ 4
    · obtain ⟨toFin, toPulled⟩ := Execution.finalized_runs_of_call pre genesis anchored anchorSlot
        initial slots positive parameters forkWindow bounded roots caller callTime pulledOk
        targetOk ancOk finHeld finAnchor
      have zero := (slashCharge_of_unslashed none).2 pq u caller n head.root
        pulled fin callTime pulledOk toFin toPulled shallow
      rw [ite_eq_left shallow, zero]
      omega
    · rw [ite_eq_right shallow]
      omega
  rwa [same] at bounds

/-! ## The calls up to one call -/

/-- An entry of a prefix of a list is that entry of the list. -/
private theorem listed_of_take {events : List ℕ} {i j n : ℕ}
    (listed : (events.take (i + 1))[j]? = some n) : j ≤ i ∧ events[j]? = some n := by
  by_cases within : j < i + 1
  · rw [List.getElem?_take_of_lt within] at listed
    exact ⟨Nat.le_of_lt_succ within, listed⟩
  · rw [List.getElem?_take, ite_eq_right within] at listed
    exact absurd listed (by simp)

/-- Up to one call, the calls of a list are those of its prefix through that call. -/
private theorem callAt_take {u : ValidatorIndex} {events : List ℕ} {first : FastConfirmationStore}
    {i j n : ℕ} {fcr after : FastConfirmationStore} (within : j ≤ i) :
    CallAt (e := e) u optimistic (events.take (i + 1)) first j n fcr after ↔
      CallAt (e := e) u optimistic events first j n fcr after := by
  unfold CallAt
  rw [List.getElem?_take_of_lt (Nat.lt_succ_of_le within), List.take_take,
    Nat.min_eq_left (Nat.le_succ_of_le within)]

/-- Calls at the starts of consecutive slots are in the order of their times. -/
private theorem callTime_mono {u : ValidatorIndex} {events : List ℕ} {firstSlot : Slot}
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (e.world n).time = begin.toNat)
    {i j m n : ℕ} (early : events[j]? = some m) (event : events[i]? = some n) (within : j ≤ i) :
    (e.world m).time ≤ (e.world n).time := by
  obtain ⟨slotJ, beginJ, -, eqJ, beginOkJ, timeJ⟩ := atSlots j m early
  obtain ⟨slotI, beginI, -, eqI, beginOkI, timeI⟩ := atSlots i n event
  have le : slotJ ≤ slotI := UInt64.le_iff_toNat_le.mpr (by omega)
  obtain ⟨start, startOk, -, startLe⟩ := exists_timeAtSlotMs_of_le le beginOkI
  obtain rfl : start = beginJ := Except.ok.inj (startOk.symm.trans beginOkJ)
  rw [timeJ, timeI]
  exact UInt64.le_iff_toNat_le.mp startLe

/-- **Without a slashed core member, the uncharged premises give those of the headlines.**

The calls are cut after the one at `i`, since a later one can be past the limit. -/
theorem Execution.charged_of_uncharged [DecidablePred (· ∈ J)] {limit : ℕ} {horizon : Epoch}
    -- The fork is PQ or later.
    {anchor : Store preset fork} {g : ForkedBeaconState preset} (pq : .pq ≤ fork)
    -- A run leads from `g` to the anchor state, and `g` is a genesis built from deposits.
    (pre : Run config .bls g ⟨fork, anchorState⟩) (genesis : Genesis config .bls g)
    -- The store `anchor` is built from the anchor state and block.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- Every honest store starts at the anchor store, and a slot lasts a positive time.
    (initial : ∀ x ∈ J, e.start x = anchor) (slots : 0 < config.SLOT_DURATION_MS)
    -- An epoch has a slot, and the preset meets the conditions of the direct safety proof.
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) (parameters : DirectSafety.Parameters preset)
    -- The horizon is before the first epoch of the next consensus fork, if there is one.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- Up to the limit, honest stores read current epochs at most `horizon`.
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- Up to the limit, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) limit)
    -- Up to the limit, no core member near a state that an honest store reads is slashed.
    (none : ¬ PinCoreSlashed (e := e) g limit)
    -- The caller `u` is honest, with its call events and the slot of its first call.
    {u : ValidatorIndex} (caller : u ∈ J) {events : List ℕ} {firstSlot : Slot}
    -- The calls are at the starts of consecutive slots from the first slot.
    (atSlots : ∀ i n, events[i]? = some n → ∃ slot begin,
      ((e.world n).state u).getCurrentSlot config = .ok slot ∧
      slot.toNat = firstSlot.toNat + i ∧
      computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
      (e.world n).time = begin.toNat)
    {first : FastConfirmationStore} {i n : ℕ} {fcr after : FastConfirmationStore}
    -- The call at index `i` is at event `n`, and takes the store `fcr` to `after`.
    (calls : CallAt (e := e) u optimistic events first i n fcr after)
    -- That event happens by the time `limit`.
    (callTime : (e.world n).time ≤ limit)
    -- Each call has its obligations without the charge for slashing penalties.
    (obligations : ∀ j m input out, CallAt (e := e) u optimistic events first j m input out →
      CallObligationsUncharged (e := e) limit u optimistic m input out) :
    -- Up to the call at `i`, no new slashing costs more than the margin `0`.
    ¬ PinSlashOver (e := e) g limit 0 u (events.take (i + 1)) i ∧
      -- The call at `i` is also a call of the list cut after it.
      CallAt (e := e) u optimistic (events.take (i + 1)) first i n fcr after ∧
      -- The calls of the cut list are at the starts of consecutive slots from the first slot.
      (∀ j m, (events.take (i + 1))[j]? = some m → ∃ slot begin,
        ((e.world m).state u).getCurrentSlot config = .ok slot ∧
        slot.toNat = firstSlot.toNat + j ∧
        computeTimeAtSlotMs config genesisTimeMs slot = .ok begin ∧
        (e.world m).time = begin.toNat) ∧
      -- Each call of the cut list has its charged obligations at margin `0`.
      (∀ j m input out, CallAt (e := e) u optimistic (events.take (i + 1)) first j m input out →
        CallObligations (e := e) 0 limit u optimistic m input out) ∧
      -- The deep slashing alternative on the cut list gives the one on the whole list.
      (PinDeepCoreSlashed (e := e) g limit u (events.take (i + 1)) i →
        PinDeepCoreSlashed (e := e) g limit u events i) := by
  obtain ⟨never, -⟩ := slashCharge_of_unslashed none
  refine ⟨never u caller _ _, (callAt_take (Nat.le_refl i)).mpr calls,
    fun j m listed => atSlots j m (listed_of_take listed).2, fun j m input out call => ?_, ?_⟩
  · obtain ⟨within, early⟩ := listed_of_take call.1
    exact Execution.callObligations_of_uncharged pq pre genesis anchored anchorSlot initial slots
      positive parameters forkWindow bounded roots none caller
      ((callTime_mono atSlots early calls.1 within).trans callTime)
      (obligations j m input out ((callAt_take within).mp call))
  · rintro ⟨j, within, m, listed, slashed⟩
    exact ⟨j, within, m, (listed_of_take listed).2, slashed⟩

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

/-- On mainnet, the headline without a charge for slashed core members.

Its charged form is `confirmedWalk_end_on_honest_heads_pq_mainnet_of_windowsRead`.

Each call leaves no margin, and its reserve charges no correlation penalty.

The reserve still prices the rewards and debits that possible slashings can cause.

The theorem says nothing about a run once one core member is slashed (`PinCoreSlashed`).

It follows from the charged form at margin `0`. -/
theorem Execution.confirmedWalk_mainnet_windowsRead_uncharged
    [DecidablePred (· ∈ J)]
    {Δ limit : ℕ} {horizon : Epoch} {anchor : Store Preset.mainnet fork}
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
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- An assumption on the anchor: its registry leaves room up to the horizon.
    (room : AnchorRegistryRoom Preset.mainnet anchorState horizon)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- No registration on the chains of the calls names a Keccak digest as its key.
    (registered : HonestRegistrationsPossessed (e := e) g limit)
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
      CallObligationsUncharged (e := e) limit u optimistic m input out)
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
    -- Otherwise a core member was slashed near a state that an honest store reads.
    PinCoreSlashed (e := e) g limit ∨
    -- Otherwise core stake on a run past depth 4 was slashed near such a state.
    --
    -- It asks for a call past depth 4 and up to `pinDeepLimit`, which is 4, so it never holds.
    PinDeepCoreSlashed (e := e) g limit u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys := by
  by_cases slashed : PinCoreSlashed (e := e) g limit
  · exact .inr (.inl slashed)
  -- A receiver after the limit is not asked about, so a late following slot is vacuous.
  by_cases late : limit < following.toNat
  · exact .inl (.inl fun _ _ _ _ low high _ _ =>
      absurd (low.trans high) (Nat.not_le_of_lt late))
  have callTime : T n ≤ limit :=
    (callTime_le_following atSlots calls.1 slotOk nextOk followingOk).trans (Nat.le_of_not_lt late)
  obtain ⟨never, cut, cutSlots, charged, deeper⟩ :=
    Execution.charged_of_uncharged pq pre genesis anchored anchorSlot initial slots fit.positive
      parameters forkWindow bounded roots slashed caller atSlots calls callTime
      obligations
  rcases Execution.confirmedWalk_end_on_honest_heads_pq_mainnet_of_windowsRead (margin := 0)
      scheduled pq upgraded pre possessed genesis anchorGenesis anchored anchorSlot anchorBoundary
      initial anchorHeader anchorZero sync slots fits admitted votes prompt windows fit minLookahead
      exitWindow ring long parameters half maxAligned increment band delay caps activation
      forkWindow room bounded registered roots absent unslashed scoreFits enough terminal
      deepBalance byzantine included windowsRead reference caller counts confirmationEpoch
      anchorEpochBefore
      (fun m member => upToDate m (List.mem_of_mem_take member)) cutSlots cut charged slotOk nextOk
      followingOk with
    safe | over | deep | collision
  · exact .inl safe
  · exact absurd over never
  · exact .inr (.inr (.inl (deeper deep)))
  · exact .inr (.inr (.inr collision))

/-- On mainnet, the headline without a charge for slashed core members.

Its charged form is `confirmedWalk_end_on_honest_heads_pq_mainnet`.

Each call leaves no margin, and its reserve charges no correlation penalty.

The reserve still prices the rewards and debits that possible slashings can cause.

The theorem says nothing about a run once one core member is slashed (`PinCoreSlashed`).

It follows from the charged form at margin `0`. -/
theorem Execution.confirmedWalk_mainnet_uncharged [DecidablePred (· ∈ J)]
    {Δ limit : ℕ} {horizon : Epoch} {anchor : Store Preset.mainnet fork}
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
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- An assumption on the anchor: its registry leaves room up to the horizon.
    (room : AnchorRegistryRoom Preset.mainnet anchorState horizon)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- No registration on the chains of the calls names a Keccak digest as its key.
    (registered : HonestRegistrationsPossessed (e := e) g limit)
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
      CallObligationsUncharged (e := e) limit u optimistic m input out)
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
    -- Otherwise a core member was slashed near a state that an honest store reads.
    PinCoreSlashed (e := e) g limit ∨
    -- Otherwise core stake on a run past depth 4 was slashed near such a state.
    --
    -- It asks for a call past depth 4 and up to `pinDeepLimit`, which is 4, so it never holds.
    PinDeepCoreSlashed (e := e) g limit u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys := by
  by_cases slashed : PinCoreSlashed (e := e) g limit
  · exact .inr (.inl slashed)
  -- A receiver after the limit is not asked about, so a late following slot is vacuous.
  by_cases late : limit < following.toNat
  · exact .inl (.inl fun _ _ _ _ low high _ _ =>
      absurd (low.trans high) (Nat.not_le_of_lt late))
  have callTime : T n ≤ limit :=
    (callTime_le_following atSlots calls.1 slotOk nextOk followingOk).trans (Nat.le_of_not_lt late)
  obtain ⟨never, cut, cutSlots, charged, deeper⟩ :=
    Execution.charged_of_uncharged pq pre genesis anchored anchorSlot initial slots fit.positive
      parameters forkWindow bounded roots slashed caller atSlots calls callTime
      obligations
  rcases Execution.confirmedWalk_end_on_honest_heads_pq_mainnet (margin := 0)
      scheduled pq upgraded pre possessed genesis anchorGenesis anchored anchorSlot anchorBoundary
      initial anchorHeader anchorZero sync slots fits admitted votes prompt windows fit minLookahead
      exitWindow ring long parameters half maxAligned increment band delay caps activation
      forkWindow room bounded registered roots absent unslashed scoreFits enough terminal
      deepBalance byzantine included heldAdvance reference caller confirmationEpoch
      anchorEpochBefore
      (fun m member => upToDate m (List.mem_of_mem_take member)) cutSlots cut charged slotOk nextOk
      followingOk with
    safe | over | deep | collision
  · exact .inl safe
  · exact absurd over never
  · exact .inr (.inr (.inl (deeper deep)))
  · exact .inr (.inr (.inr collision))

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

/-- On minimal, the headline without a charge for slashed core members.

Its charged form is `confirmedWalk_end_on_honest_heads_pq_minimal_of_windowsRead`.

Each call leaves no margin, and its reserve charges no correlation penalty.

The reserve still prices the rewards and debits that possible slashings can cause.

The theorem says nothing about a run once one core member is slashed (`PinCoreSlashed`).

It follows from the charged form at margin `0`. -/
theorem Execution.confirmedWalk_minimal_windowsRead_uncharged
    [DecidablePred (· ∈ J)]
    {Δ limit : ℕ} {horizon : Epoch} {anchor : Store Preset.minimal fork}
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
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- An assumption on the anchor: its registry leaves room up to the horizon.
    (room : AnchorRegistryRoom Preset.minimal anchorState horizon)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- No registration on the chains of the calls names a Keccak digest as its key.
    (registered : HonestRegistrationsPossessed (e := e) g limit)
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
      CallObligationsUncharged (e := e) limit u optimistic m input out)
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
    -- Otherwise a core member was slashed near a state that an honest store reads.
    PinCoreSlashed (e := e) g limit ∨
    -- Otherwise core stake on a run past depth 4 was slashed near such a state.
    --
    -- It asks for a call past depth 4 and up to `pinDeepLimit`, which is 4, so it never holds.
    PinDeepCoreSlashed (e := e) g limit u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys := by
  by_cases slashed : PinCoreSlashed (e := e) g limit
  · exact .inr (.inl slashed)
  -- A receiver after the limit is not asked about, so a late following slot is vacuous.
  by_cases late : limit < following.toNat
  · exact .inl (.inl fun _ _ _ _ low high _ _ =>
      absurd (low.trans high) (Nat.not_le_of_lt late))
  have callTime : T n ≤ limit :=
    (callTime_le_following atSlots calls.1 slotOk nextOk followingOk).trans (Nat.le_of_not_lt late)
  obtain ⟨never, cut, cutSlots, charged, deeper⟩ :=
    Execution.charged_of_uncharged pq pre genesis anchored anchorSlot initial slots fit.positive
      parameters forkWindow bounded roots slashed caller atSlots calls callTime
      obligations
  rcases Execution.confirmedWalk_end_on_honest_heads_pq_minimal_of_windowsRead (margin := 0)
      scheduled pq upgraded pre possessed genesis anchorGenesis anchored anchorSlot anchorBoundary
      initial anchorHeader anchorZero sync slots fits admitted votes prompt windows fit minLookahead
      exitWindow ring long parameters half maxAligned increment band delay caps activation
      forkWindow room bounded registered roots absent unslashed scoreFits enough terminal
      deepBalance byzantine included windowsRead reference caller counts confirmationEpoch
      anchorEpochBefore
      (fun m member => upToDate m (List.mem_of_mem_take member)) cutSlots cut charged slotOk nextOk
      followingOk with
    safe | over | deep | collision
  · exact .inl safe
  · exact absurd over never
  · exact .inr (.inr (.inl (deeper deep)))
  · exact .inr (.inr (.inr collision))

/-- On minimal, the headline without a charge for slashed core members.

Its charged form is `confirmedWalk_end_on_honest_heads_pq_minimal`.

Each call leaves no margin, and its reserve charges no correlation penalty.

The reserve still prices the rewards and debits that possible slashings can cause.

The theorem says nothing about a run once one core member is slashed (`PinCoreSlashed`).

It follows from the charged form at margin `0`. -/
theorem Execution.confirmedWalk_minimal_uncharged [DecidablePred (· ∈ J)]
    {Δ limit : ℕ} {horizon : Epoch} {anchor : Store Preset.minimal fork}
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
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- An assumption on the anchor: its registry leaves room up to the horizon.
    (room : AnchorRegistryRoom Preset.minimal anchorState horizon)
    (bounded : HonestStoreEpochsBounded (e := e) horizon limit)
    -- No registration on the chains of the calls names a Keccak digest as its key.
    (registered : HonestRegistrationsPossessed (e := e) g limit)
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
      CallObligationsUncharged (e := e) limit u optimistic m input out)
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
    -- Otherwise a core member was slashed near a state that an honest store reads.
    PinCoreSlashed (e := e) g limit ∨
    -- Otherwise core stake on a run past depth 4 was slashed near such a state.
    --
    -- It asks for a call past depth 4 and up to `pinDeepLimit`, which is 4, so it never holds.
    PinDeepCoreSlashed (e := e) g limit u events i ∨
    -- Otherwise two keys of the run to the anchor derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision pre.legacyKeys := by
  by_cases slashed : PinCoreSlashed (e := e) g limit
  · exact .inr (.inl slashed)
  -- A receiver after the limit is not asked about, so a late following slot is vacuous.
  by_cases late : limit < following.toNat
  · exact .inl (.inl fun _ _ _ _ low high _ _ =>
      absurd (low.trans high) (Nat.not_le_of_lt late))
  have callTime : T n ≤ limit :=
    (callTime_le_following atSlots calls.1 slotOk nextOk followingOk).trans (Nat.le_of_not_lt late)
  obtain ⟨never, cut, cutSlots, charged, deeper⟩ :=
    Execution.charged_of_uncharged pq pre genesis anchored anchorSlot initial slots fit.positive
      parameters forkWindow bounded roots slashed caller atSlots calls callTime
      obligations
  rcases Execution.confirmedWalk_end_on_honest_heads_pq_minimal (margin := 0)
      scheduled pq upgraded pre possessed genesis anchorGenesis anchored anchorSlot anchorBoundary
      initial anchorHeader anchorZero sync slots fits admitted votes prompt windows fit minLookahead
      exitWindow ring long parameters half maxAligned increment band delay caps activation
      forkWindow room bounded registered roots absent unslashed scoreFits enough terminal
      deepBalance byzantine included heldAdvance reference caller confirmationEpoch
      anchorEpochBefore
      (fun m member => upToDate m (List.mem_of_mem_take member)) cutSlots cut charged slotOk nextOk
      followingOk with
    safe | over | deep | collision
  · exact .inl safe
  · exact absurd over never
  · exact .inr (.inr (.inl (deeper deep)))
  · exact .inr (.inr (.inr collision))

end

end EthLib.Consensus.Models.Network
