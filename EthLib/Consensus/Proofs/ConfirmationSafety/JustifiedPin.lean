module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustifiedPq
public import EthLib.Consensus.Proofs.ForkSchedule
import EthLib.Consensus.Proofs.ConfirmationSafety.PinMoveDrift
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreExitEnvelope
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ExitReserveBound
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinCoreLedger
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.StakeCeilingPq
import EthLib.Consensus.Proofs.Transition.ActivationExitOrder

/-!
# The voters of a call pin the justification at every fork from Altair

On mainnet and minimal, the preset facts and the core laws of the pin are proved here.

The premises on the run stay, and some apply only before Izar or only from PQ.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety PinDrift Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- A fork that is not before Izar, and is not Izar, is PQ or later. -/
private theorem pq_le_of_not_lt_izar : ∀ f : Fork, ¬ f < .izar → f ≠ .izar → .pq ≤ f := by
  intro f; cases f <;> decide

/-- From PQ the voters of a call pin its epoch's justified checkpoints, or a named case holds.

The two cases are new slashings that cost over the margin, and two keys with one legacy key.

It holds at each preset and configuration with the facts that the last premises name. -/
private theorem justifiedPinnedAt_of_pq_facts [DecidablePred (· ∈ J)]
    {anchor : Store preset fork} {g : ForkedBeaconState preset} {horizon anchorEpoch : Epoch}
    {margin first last : ℕ}
    -- Honest stores check signatures with BLS before PQ and leanXMSS from PQ.
    (bls : checks = .bls)
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    -- The store of the anchor is `anchor`.
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    -- Each honest store starts as the store `anchor`.
    (start : ∀ w ∈ J, e.start w = anchor)
    -- The anchor block is at the slot of the anchor state.
    (anchorSlot : anchorBlock.slot = anchorState.slot)
    -- The justified epoch of the anchor store is `anchorEpoch`.
    (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
    -- The anchor header matches the anchor block in its slot, proposer, parent and body root.
    (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
      anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
      anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
      SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
    -- The state root of the anchor header is zero.
    (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
    -- Genesis is `g`.
    (genesis : Genesis config checks g)
    -- It reaches the anchor state by the run `pre`.
    (pre : Run config checks g ⟨fork, anchorState⟩)
    -- Through `last`, honest stores hold only blocks with nonzero state roots.
    (roots : HeldBlockStateRootsNonzero (e := e) last)
    -- Through `last`, honest stores do not hold the parent of the anchor.
    (absent : AnchorParentAbsent (e := e) last)
    -- Through `last`, honest stores have current epochs within the horizon.
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    -- Through `last`, every run to an honest held state meets the stake floor at the horizon.
    (enough : HeldRunStakeFloor (e := e) pre horizon last)
    -- Through `last`, honest held states of epochs 2 to `horizon + 1` stake over 3/2 increments.
    (terminal : HeldTerminalStakeFloor (e := e) horizon last)
    -- Through `last`, no honest validator is slashed in a counted state.
    (unslashed : HonestCountedStatesUnslashed (e := e) last)
    -- Through `last`, honest justified chains read each honest finalized checkpoint they reach.
    (finality : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
      ((e.world i).state a).finalizedCheckpoint.epoch ≤
        ((e.world j).state b).justifiedCheckpoint.epoch →
      ((e.world j).state b).getCheckpointBlock ((e.world j).state b).justifiedCheckpoint.root
        ((e.world i).state a).finalizedCheckpoint.epoch =
          .ok ((e.world i).state a).finalizedCheckpoint.root)
    -- The anchor's registry has room for each epoch's deposits through the horizon.
    (room : AnchorRegistryRoom preset anchorState horizon)
    -- The horizon is before the epoch of the next fork.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- The anchor's epoch is after the Izar fork epoch.
    (upgraded : config.IZAR_FORK_EPOCH < getCurrentEpoch anchorState)
    -- The registrations at the upgrade to Izar are held by the owners of their keys.
    (possessed : pre.RegistrationsPossessed)
    -- The usual withdrawal delay is at most that of an unregistered validator, which is positive.
    (delays : config.UpgradeDelayFits)
    -- The withdrawal delay is at least three epochs.
    (withdrawDelay : 3 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The exit churn limits of the configuration are in order.
    (order : ExitChurnOrder config)
    -- The core and the orbit at the largest balance hold at most `2 * 10^17` Gwei.
    (stakeFits : (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
      preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat ≤ 2 * 10 ^ 17)
    -- The preset meets the parameters of direct safety.
    (parameters : DirectSafety.Parameters preset)
    -- The least inclusion delay of an attestation is at least one slot.
    (delay : preset.InclusionDelayPositive)
    -- An epoch has more than one slot.
    (long : 1 < preset.SLOTS_PER_EPOCH)
    -- A state keeps the attesting sets of its previous, current and next epochs.
    (window : RingWindow preset)
    -- The seed lookahead is at least three epochs, so activity is fixed three epochs ahead.
    (exitWindow : preset.SeedLookaheadAtLeastThree)
    -- The ring of mixes is longer than the minimum lookahead plus three epochs.
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The increment is positive and at most the upward band of hysteresis.
    (bands : preset.IncrementWithinUpwardBand)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- The activation balance is at most the largest effective balance before Electra.
    (activation : ActivationWithinMaxEffective preset)
    -- The largest cap of Electra is at most that of Izar.
    (izarCap : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The slashings vector has at least five epochs.
    (vector : 5 ≤ preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {u : ValidatorIndex}
    -- The caller `u` is honest.
    (caller : u ∈ J) (n : ℕ) :
    -- The voters of call `n` pin the justified checkpoints of its epoch.
    (JustifiedPinnedAt (e := e) anchorEpoch margin first last u n ∨
      -- Otherwise the new slashings near the call cost more than the margin.
      PinSlashOverAt (e := e) g last margin u n) ∨
      -- Otherwise two keys of the run to the anchor derive one legacy key.
      LegacyKeyCollision pre.legacyKeys := by
  have twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat := UInt64.lt_iff_toNat_lt.mp long
  -- `pinDeepLimit` is 4, so no call is past depth 4 and within it.
  have deepBalance : PinDeepBalanceDriftWithin (e := e) g last := by
    intro pq u _ n node pulled anc fin target _ _ _ _ _ _ _ w _ k root base counted split
      _ _ _ _ _ _ _ _ _ _ deep shallow
    exact absurd (Nat.lt_of_lt_of_le deep shallow) (Nat.lt_irrefl 4)
  have notDeepSlashed : ¬ PinDeepCoreSlashedAt (e := e) g last u n := by
    rintro ⟨pq, split, state, v, -, -, ⟨node, pulled, anc, fin, target, -, -, -, -, -, -, -, -, -,
      deep, shallow, -⟩, -⟩
    exact absurd (Nat.lt_of_lt_of_le deep shallow) (Nat.lt_irrefl 4)
  rcases justifiedPinnedAt_of_pq_setting (margin := margin) (first := first) bls pq window
      anchored start anchorSlot anchorEpochOk anchorHeader anchorZero parameters delay long genesis
      pre possessed roots absent bounded enough terminal unslashed finality forkWindow
      (pinCoreLedgerLaw_of_genesis caps (fun _ => izarCap) window twoSlots genesis)
      (pinExitTurnoverLaw_of_run genesis window exitWindow twoSlots)
      (PinMove.pinBalanceDriftWithin_of_pq pq genesis anchored start upgraded room bounded long
        exitWindow ring bands withdrawDelay caps activation window delays izarCap vector)
      (pinRunLedgerLaw_of_genesis caps (fun _ => izarCap) window twoSlots genesis)
      (pinRunExitLaw_of_run genesis caps order (fun _ => izarCap) stakeFits window.seedRoom
        exitWindow twoSlots)
      deepBalance caller n with (pinned | slashOver | deep) | collision
  · exact .inl (.inl pinned)
  · exact .inl (.inr slashOver)
  · exact absurd deep notDeepSlashed
  · exact .inr collision

section Deployed

variable [DecidablePred (· ∈ J)] {anchor : Store preset fork} {g : ForkedBeaconState preset}
  {horizon anchorEpoch : Epoch} {margin first last : ℕ}
  (bls : checks = .bls)
  (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
  (start : ∀ w ∈ J, e.start w = anchor) (anchorSlot : anchorBlock.slot = anchorState.slot)
  (anchorEpochOk : anchor.justifiedCheckpoint.epoch = anchorEpoch)
  (anchorHeader : anchorState.latestBlockHeader.slot = anchorBlock.slot ∧
    anchorState.latestBlockHeader.proposerIndex = anchorBlock.proposerIndex ∧
    anchorState.latestBlockHeader.parentRoot = anchorBlock.parentRoot ∧
    SszType.hashTreeRoot anchorBlock.body = .ok anchorState.latestBlockHeader.bodyRoot)
  (anchorZero : anchorState.latestBlockHeader.stateRoot = Vector.replicate 32 0)
  (genesis : Genesis config checks g) (pre : Run config checks g ⟨fork, anchorState⟩)
  (roots : HeldBlockStateRootsNonzero (e := e) last) (absent : AnchorParentAbsent (e := e) last)
  (bounded : HonestStoreEpochsBounded (e := e) horizon last)
  (enough : HeldRunStakeFloor (e := e) pre horizon last)
  (terminal : HeldTerminalStakeFloor (e := e) horizon last)
  (unslashed : HonestCountedStatesUnslashed (e := e) last)
  (finality : ∀ a ∈ J, ∀ b ∈ J, ∀ i j, (e.world i).time ≤ last → (e.world j).time ≤ last →
    ((e.world i).state a).finalizedCheckpoint.epoch ≤
      ((e.world j).state b).justifiedCheckpoint.epoch →
    ((e.world j).state b).getCheckpointBlock ((e.world j).state b).justifiedCheckpoint.root
      ((e.world i).state a).finalizedCheckpoint.epoch =
        .ok ((e.world i).state a).finalizedCheckpoint.root)
  -- Before Izar, an assumption on the run: the pin's guard holds for each selected head.
  (guarded : fork < .izar → PinGuarded (e := e) last)
  (altair : .altair ≤ fork)
  -- From Gloas, an assumption on the anchor: its registry has room past the horizon.
  (room : .glamsterdam ≤ fork → anchorState.validators.data.size +
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        (horizon.toNat + 1 - (getCurrentEpoch anchorState).toNat) ≤
      preset.VALIDATOR_REGISTRY_LIMIT.toNat)
  (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
  -- From PQ, an assumption on the anchor: its epoch is after the Izar fork epoch.
  (upgraded : .pq ≤ fork → config.IZAR_FORK_EPOCH < getCurrentEpoch anchorState)
  -- From PQ, the registrations at the upgrade to Izar are held by the owners of their keys.
  (possessed : .pq ≤ fork → pre.RegistrationsPossessed)

include bls anchored start anchorSlot anchorEpochOk anchorHeader anchorZero genesis pre roots
  absent bounded enough terminal unslashed finality guarded altair room forkWindow upgraded
  possessed

/-- On mainnet, from Altair, a call's voters pin its epoch's justified checkpoints, or a case holds.

The two cases are new slashings that cost over the margin, and two keys with one legacy key.

From PQ it assumes a scheduled mainnet configuration, an anchor after the upgrade and held keys.

Before Izar it assumes the guard for each selected head instead. -/
theorem justifiedPinnedAt_of_setting.mainnet (mainnet : preset = Preset.mainnet)
    -- From PQ the configuration is mainnet with a finite, ordered fork schedule.
    (scheduled : .pq ≤ fork → config.ScheduledFrom Config.mainnet)
    {u : ValidatorIndex}
    -- The caller `u` is honest.
    (caller : u ∈ J) (n : ℕ) :
    -- The voters of call `n` pin the justified checkpoints of its epoch.
    (JustifiedPinnedAt (e := e) anchorEpoch margin first last u n ∨
      -- Otherwise the new slashings near the call cost more than the margin.
      PinSlashOverAt (e := e) g last margin u n) ∨
      -- Otherwise two keys of the run to the anchor derive one legacy key.
      LegacyKeyCollision pre.legacyKeys := by
  subst mainnet
  by_cases early : fork < .izar
  -- Before Izar the pin holds from the guard, with no other case.
  · exact .inl (.inl (justifiedPinned_of_setting.mainnet bls anchored start anchorSlot
      anchorEpochOk anchorHeader anchorZero genesis pre roots absent bounded enough terminal
      unslashed finality (guarded early) altair early room forkWindow rfl u caller n))
  -- No state of a run from genesis is at Izar, so the fork is PQ or later.
  have pq := pq_le_of_not_lt_izar fork early (pre.fork_ne_izar genesis)
  -- The room past the horizon covers the room up to it.
  have roomAt : AnchorRegistryRoom Preset.mainnet anchorState horizon :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _).trans
      (room (Nat.le_trans (by decide) pq))
  have past := upgraded pq
  have held := possessed pq
  -- Each fact read about the configuration reads no fork epoch, so it holds for the member.
  obtain ⟨-, -, _, _, _, _, _, _, _, _, _, rfl⟩ := scheduled pq
  exact justifiedPinnedAt_of_pq_facts bls pq anchored start anchorSlot anchorEpochOk anchorHeader
    anchorZero genesis pre roots absent bounded enough terminal unslashed finality roomAt
    forkWindow past held
    ⟨Config.upgradeDelayFits_mainnet.1, Config.upgradeDelayFits_mainnet.2⟩
    (by dsimp only [Config.withForkEpochs]; decide)
    ⟨ExitChurnOrder.mainnet.1, ExitChurnOrder.mainnet.2, ExitChurnOrder.mainnet.3,
      ExitChurnOrder.mainnet.4, ExitChurnOrder.mainnet.5⟩ checkpointStakeFits_mainnet
    ⟨by decide, by decide, by decide⟩ Preset.inclusionDelayPositive_mainnet (by decide)
    RingWindow.mainnet Preset.seedLookaheadAtLeastThree_mainnet (by decide)
    Preset.incrementWithinUpwardBand_mainnet CapOrder.mainnet ActivationWithinMaxEffective.mainnet
    (by decide) (by decide) caller n

/-- On minimal, from Altair, a call's voters pin its epoch's justified checkpoints, or a case holds.

The two cases are new slashings that cost over the margin, and two keys with one legacy key.

From PQ it assumes a scheduled minimal configuration, an anchor after the upgrade and held keys.

Before Izar it assumes the guard for each selected head instead. -/
theorem justifiedPinnedAt_of_setting.minimal (minimal : preset = Preset.minimal)
    -- From PQ the configuration is minimal with a finite, ordered fork schedule.
    (scheduled : .pq ≤ fork → config.ScheduledFrom Config.minimal)
    {u : ValidatorIndex}
    -- The caller `u` is honest.
    (caller : u ∈ J) (n : ℕ) :
    -- The voters of call `n` pin the justified checkpoints of its epoch.
    (JustifiedPinnedAt (e := e) anchorEpoch margin first last u n ∨
      -- Otherwise the new slashings near the call cost more than the margin.
      PinSlashOverAt (e := e) g last margin u n) ∨
      -- Otherwise two keys of the run to the anchor derive one legacy key.
      LegacyKeyCollision pre.legacyKeys := by
  subst minimal
  by_cases early : fork < .izar
  -- Before Izar the pin holds from the guard, with no other case.
  · exact .inl (.inl (justifiedPinned_of_setting.minimal bls anchored start anchorSlot
      anchorEpochOk anchorHeader anchorZero genesis pre roots absent bounded enough terminal
      unslashed finality (guarded early) altair early room forkWindow rfl u caller n))
  -- No state of a run from genesis is at Izar, so the fork is PQ or later.
  have pq := pq_le_of_not_lt_izar fork early (pre.fork_ne_izar genesis)
  -- The room past the horizon covers the room up to it.
  have roomAt : AnchorRegistryRoom Preset.minimal anchorState horizon :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _).trans
      (room (Nat.le_trans (by decide) pq))
  have past := upgraded pq
  have held := possessed pq
  -- Each fact read about the configuration reads no fork epoch, so it holds for the member.
  obtain ⟨-, -, _, _, _, _, _, _, _, _, _, rfl⟩ := scheduled pq
  exact justifiedPinnedAt_of_pq_facts bls pq anchored start anchorSlot anchorEpochOk anchorHeader
    anchorZero genesis pre roots absent bounded enough terminal unslashed finality roomAt
    forkWindow past held
    ⟨Config.upgradeDelayFits_minimal.1, Config.upgradeDelayFits_minimal.2⟩
    (by dsimp only [Config.withForkEpochs]; decide)
    ⟨ExitChurnOrder.minimal.1, ExitChurnOrder.minimal.2, ExitChurnOrder.minimal.3,
      ExitChurnOrder.minimal.4, ExitChurnOrder.minimal.5⟩ checkpointStakeFits_minimal
    ⟨by decide, by decide, by decide⟩ Preset.inclusionDelayPositive_minimal (by decide)
    RingWindow.minimal Preset.seedLookaheadAtLeastThree_minimal (by decide)
    Preset.incrementWithinUpwardBand_minimal CapOrder.minimal ActivationWithinMaxEffective.minimal
    (by decide) (by decide) caller n

end Deployed

end EthLib.Consensus.Models.Network
