module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HeldDrawsEnd
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HeldStatesSized
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
public import EthLib.Consensus.Proofs.ForkChoice.HeldChainHolds
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.WindowReads
public import EthLib.Consensus.Proofs.Transition.Totality.CandidateDraws
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun
import EthLib.Consensus.Proofs.Transition.ForkBoundary

/-!
# Proofs: from PQ, held honest states advance through the epochs that no block ran

`HeldHeadAdvanceInputs` names what the chain law reads of a run for such an advance.

`HeldHeadAdvanceSetting` names what it reads of the preset, the configuration and the anchor.

`HeldHeadAdvanceInputs.advance` proves the advance from it.
-/

-- From PQ a store reads a slot's committees from its shuffling source (`Store.getSlotCommittee`).
--
-- That source is the head's ancestor at the slot, processed to the start of the slot's epoch.
--
-- When no block of the head's chain ran that epoch, the read runs the epoch transitions itself.
--
-- Before PQ the read takes the shuffling from the head state and runs no epoch transition.
--
-- From PQ, `SignersAtEnds` and `EpochLimitBeforeAltair` say nothing.
--
-- Before the next fork no upgrade to PQ is due.
--
-- So the advance derives those three inputs of the chain law.

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- Before the first slot of the next fork, a run of slots stays at the fork of the state. -/
theorem advanceSlotsAcross_eq_of_before :
    ∀ (count : Nat) {state : BeaconState preset fork},
      (∀ next ∈ config.nextConsensusFork fork,
        state.slot.toNat + count < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat) →
      advanceSlotsAcross config checks count ⟨fork, state⟩ =
        (advanceSlots config checks count state).map (ForkedBeaconState.mk fork)
  | 0, _, _ => rfl
  | count + 1, state, before => by
    simp only [advanceSlotsAcross, advanceSlots]
    rw [advanceSlotAcross_of_before fun next scheduled => by
      have := before next scheduled
      omega]
    cases advanced : advanceSlot config checks state with
    | error => rfl
    | ok after =>
      have := advanceSlot_slot advanced
      simp [bind, Except.bind, Except.map, advanceSlotsAcross_eq_of_before count (state := after)
        fun next scheduled => by
          have := before next scheduled
          omega]

/-- A run of slots that succeeds ends at its state, or processes slots from it. -/
theorem eq_or_processSlots_of_advanceSlots {state reached : BeaconState preset fork} {count : Nat}
    (computed : advanceSlots config checks count state = .ok reached)
    (fits : state.slot.toNat + count < 2 ^ 64) :
    reached = state ∨ ∃ slot, processSlots config checks state slot = .ok reached := by
  rcases Nat.eq_zero_or_pos count with rfl | pos
  · simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    exact .inl computed.symm
  · refine .inr ⟨UInt64.ofNat (state.slot.toNat + count), ?_⟩
    have target : (UInt64.ofNat (state.slot.toNat + count)).toNat = state.slot.toNat + count :=
      UInt64.toNat_ofNat_of_lt' fits
    simp only [processSlots, bind_ok_iff, ensure_ok_iff]
    refine ⟨(), UInt64.lt_iff_toNat_lt.mpr (by omega), ?_⟩
    rw [target, Nat.add_sub_cancel_left]
    exact computed

/-- The conditions of a chain give the preset facts that the advance reads.

The vectors of block roots and of mixes are not empty, and an epoch has a slot.

The longest seed lookahead is longer than the shortest. -/
theorem ChainConditions.advanceFacts {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch : Nat}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch) :
    NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat ∧
      NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat ∧
      preset.MIN_SEED_LOOKAHEAD.toNat < preset.MAX_SEED_LOOKAHEAD.toNat ∧
      0 < preset.SLOTS_PER_EPOCH.toNat := by
  have reach := conditions.run.roots.reach
  have twoSlots := conditions.run.roots.twoSlots
  have apart := conditions.run.apart
  have seedRoom := conditions.run.ring.seedRoom
  exact ⟨⟨by omega⟩, ⟨by omega⟩, by omega, by omega⟩

end EthLib.Consensus

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- A block state that an honest store holds at a time up to the given one. -/
def HeldHonestState (last : Nat) (state : BeaconState preset fork) : Prop :=
  ∃ w ∈ J, ∃ k : Nat, (e.world k).time ≤ last ∧
    ∃ root : Root, ((e.world k).state w).blockStates[root]? = some state

/-- A witness that a state is a state of a chain, what the chain law reads of it.

What the blocks of the chain spent moves from the step's allowance into the start.

The chain's epochs reach the horizon, and its last epoch bounds them. -/
def ChainWitness (config : Config) (start : RunStart) (step : BlockStep)
    (budget epochs lastEpoch : Nat) (horizon : Epoch) (state : BeaconState preset fork)
    (spent : ChainSpend) (startEpoch blocks : Nat) : Prop :=
  spent ≤ step.allowance ∧
    ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch blocks state ∧
    startEpoch + epochs ≤ lastEpoch ∧ horizon.toNat ≤ startEpoch + epochs

/-- What an advance of a held honest state reads of the setting: preset, configuration and anchor.

Each field follows from the other premises of the headlines that take `HeldHeadAdvanceInputs`. -/
structure HeldHeadAdvanceSetting : Prop where
  /-- The state type has a lawful SSZ projection at every fork, as on mainnet and minimal. -/
  projection : ∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)
  /-- The orbit is at least as large as the slots of an epoch, as on mainnet and minimal. -/
  orbit : preset.SLOTS_PER_EPOCH.toNat ≤ config.ORBIT_SIZE.toNat
  /-- The increment is at most the least balance to activate, as on mainnet and minimal. -/
  activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE
  /-- The vector of slashed balances is not empty. -/
  slashingsNonzero : NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat
  /-- An upgrade to PQ needs a positive unregistered delay, at least the withdrawal delay.

  The chain law asks it at every slot that ends at PQ, with or without an upgrade. -/
  delays : config.UpgradeDelayFits
  /-- From Izar the stored maximum is a whole number of increments, and the increment is small.

  As on mainnet and minimal, and empty before Izar. -/
  params : IzarAlignment preset fork
  /-- The stores of the execution verify signatures as the headline's do. -/
  checksBls : checks = .bls
  /-- The least inclusion delay is positive, as on mainnet and minimal. -/
  inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat
  /-- The store's fork is a consensus fork. -/
  consensus : fork.consensus = fork
  /-- Each honest store starts as a store of the anchor, built with the checks of the execution. -/
  stores : ∀ w ∈ J, Store.ForwardReachableWith config checks anchorState anchorBlock (e.start w)
  /-- The anchor state is at the slot of its latest block header. -/
  fresh : anchorState.latestBlockHeader.slot = anchorState.slot

/-- **From PQ, what an advance of a held honest state through the epochs up to the horizon reads.**

`HeldHeadAdvanceSetting` holds what the other premises of a headline give.

Each field is an input of `ChainHolds.processSlotsAcross_exists_ok` or of `DrawsEnd.of_candidates`.

PQ-FORK states how each is discharged. -/
structure HeldHeadAdvanceInputs (start : RunStart) (step : BlockStep) (limits : BlockLimits)
    (budget epochs lastEpoch : Nat) (horizon : Epoch) (limit : Nat) : Prop where
  /-- The conditions of the chain hold. -/
  conditions : ChainConditions preset config start step budget epochs lastEpoch
  /-- The candidates fill the slots at each epoch end that a held honest state reaches. -/
  floor : HeldCandidatesFloor (e := e) horizon limit
  /-- The step covers the limits of a block at each fork up to the store's. -/
  covers : ∀ f, f ≤ fork → step.Covers preset limits start budget epochs f
  /-- The anchor state keeps the facts of the chain, whose epochs reach the horizon. -/
  anchorChain : ∃ startEpoch blocks,
    ChainHolds config start step budget startEpoch blocks anchorState ∧
      startEpoch + epochs ≤ lastEpoch ∧ horizon.toNat ≤ startEpoch + epochs
  /-- Each run from the anchor state to a held honest state is within the deposit budget. -/
  depositBudget : ∀ state, HeldHonestState (e := e) limit state →
    ∀ run : Run config .bls ⟨fork, anchorState⟩ ⟨fork, state⟩,
      run.DepositBudget limits step.allowance
  /-- From PQ, each block's orbit charge on a run from the anchor to a held honest state is bounded.

  The bound is the step's orbit bound. -/
  charged : ∀ state, HeldHonestState (e := e) limit state →
    ∀ run : Run config .bls ⟨fork, anchorState⟩ ⟨fork, state⟩, run.PqBlocksCharged step.orbit
  /-- From a held honest state, the proposer and payload draws up to the horizon end.

  Each ends once its list is not empty (`PqDrawsEndAtEnds`).

  An assumption on the hash of the draws, beside the floor that gives the lists their entries. -/
  draws : ∀ state, HeldHonestState (e := e) limit state → ∀ count,
    (state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤ horizon.toNat →
      PqDrawsEndAtEnds config .bls ⟨fork, state⟩ count
  /-- From a held state of a chain, each epoch end within the horizon meets its open inputs. -/
  epochsOpen : ∀ state spent startEpoch blocks, HeldHonestState (e := e) limit state →
    ChainWitness config start step budget epochs lastEpoch horizon state spent startEpoch blocks →
    ∀ count, (state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤ horizon.toNat →
      PqEpochsOpen config .bls (start.spend spent) (step.spend spent) budget epochs
        ⟨fork, state⟩ count

/-- **From PQ, each held honest state within the horizon is a state of the chain.**

The anchor state keeps the facts of the chain, and the store's runs from it meet the inputs.

The open inputs at each epoch end come from `epochsOpen` at the held parent of each block.

So the run to each held state is the store's own chain of blocks, built block by block. -/
theorem HeldHeadAdvanceInputs.chainWitness {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs lastEpoch : Nat} {horizon : Epoch} {limit : Nat}
    -- The inputs of an advance through the epochs up to the horizon hold.
    (inputs : HeldHeadAdvanceInputs (e := e) start step limits budget epochs lastEpoch horizon
      limit)
    -- The preset, the configuration and the anchor meet what the advance reads of them.
    (setting : HeldHeadAdvanceSetting (e := e))
    -- The horizon is before the first epoch of the next consensus fork, if there is one.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- The fork is PQ or later.
    (pq : .pq ≤ fork) {state : BeaconState preset fork}
    -- An honest store holds the state at a time up to the limit.
    (held : HeldHonestState (e := e) limit state)
    -- The epoch of the state is at most the horizon.
    (within : state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ horizon.toNat) :
    -- The state is a state of a chain, with some spending, start epoch and count of blocks.
    ∃ spent startEpoch blocks,
      ChainWitness config start step budget epochs lastEpoch horizon state spent startEpoch
        blocks := by
  have bls := setting.checksBls
  subst bls
  obtain ⟨-, -, -, positive⟩ := inputs.conditions.advanceFacts
  obtain ⟨w, member, k, time, root, found⟩ := held
  obtain ⟨startEpoch, blocks, anchorHolds, fits, cover⟩ := inputs.anchorChain
  -- A run from the anchor state whose epoch ends meet the open inputs gives a witness.
  have witness : ∀ s : BeaconState preset fork, HeldHonestState (e := e) limit s →
      s.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ horizon.toNat →
      ∀ run : Run config .bls ⟨fork, anchorState⟩ ⟨fork, s⟩,
        run.PqSupplyOpenAtEnds budget step.epochOrbit →
        ∃ spent startEpoch blocks,
          ChainWitness config start step budget epochs lastEpoch horizon s spent startEpoch
            blocks := by
    intro s heldS withinS run opened
    have budgeted := inputs.depositBudget s heldS run
    obtain ⟨count, chain⟩ := run.chainHolds_of_inputs inputs.conditions fits inputs.covers
      setting.inclusion setting.activationIncrement (fun _ => setting.delays) setting.params
      (fun early izar => by exact absurd izar (Nat.not_le_of_lt early))
      setting.consensus setting.fresh anchorHolds
      (show s.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs by omega)
      budgeted (Run.signersAtEnds_of_pq pq run) opened
      (inputs.charged s heldS run)
    exact ⟨run.spent, startEpoch, blocks + count, budgeted.2, chain, fits, cover⟩
  have forward := e.forwardReachableWith (anchorState := anchorState)
    (anchorBlock := anchorBlock) setting.stores k w member
  -- Each held state of the store within the horizon has such a run, by induction on its slot.
  have runs := forward.reachable.blockState_induction forward.blockStatesFromParents
    (fun _ s => s.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ horizon.toNat →
      ∃ run : Run config .bls ⟨fork, anchorState⟩ ⟨fork, s⟩,
        run.PqSupplyOpenAtEnds budget step.epochOrbit)
    (fun _ _ _ => ⟨.nil, trivial⟩)
    (fun _ block parent s c engine signed _ heldS _ allowed message parentHeld transitioned
      previous withinS => by
      subst allowed
      subst message
      have bounds := stateTransition_slot transitioned
      have sEq : s.slot.toNat = signed.message.slot.toNat := congrArg UInt64.toNat bounds.2
      have pLt : parent.slot.toNat < signed.message.slot.toNat := UInt64.lt_iff_toNat_lt.mp bounds.1
      have slotLt : parent.slot.toNat < s.slot.toNat := by omega
      have parentWithin := (Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat)
        slotLt.le).trans withinS
      obtain ⟨tailP, openedP⟩ := previous parentWithin
      have parentHeldHonest : HeldHonestState (e := e) limit parent :=
        ⟨w, member, k, time, _, parentHeld⟩
      obtain ⟨spentP, startP, blocksP, witnessP⟩ :=
        witness parent parentHeldHonest parentWithin tailP openedP
      -- The block's slot is before the next fork.
      have before : ∀ next ∈ config.nextConsensusFork fork,
          signed.message.slot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat :=
        fun next scheduled => by
          have := forkWindow next scheduled
          rw [← sEq]
          exact (Nat.div_lt_iff_lt_mul positive).mp (by omega)
      have across : stateTransitionAcross config .bls engine ⟨fork, parent⟩ signed true = .ok s :=
        (stateTransitionAcross_of_before setting.consensus before).trans transitioned
      obtain ⟨advanced, slotsOk, applied⟩ := stateTransitionAcross_ok across
      simp only [processSlotsAcross, bind_ok_iff, ensure_ok_iff] at slotsOk
      obtain ⟨_, _, adv⟩ := slotsOk
      have advEq : advanced.slot.toNat = signed.message.slot.toNat := by
        have advSlot := advanceSlotsAcross_slot _ adv
        simp only at advSlot
        omega
      -- The epoch ends on the way meet the open inputs, from the parent's `epochsOpen`.
      have bound : (parent.slot.toNat + (signed.message.slot.toNat - parent.slot.toNat)) /
          preset.SLOTS_PER_EPOCH.toNat ≤ horizon.toNat := by
        have : parent.slot.toNat + (signed.message.slot.toNat - parent.slot.toNat) =
            s.slot.toNat := by omega
        rw [this]
        exact withinS
      have pqEpochs := inputs.epochsOpen parent spentP startP blocksP parentHeldHonest witnessP _
        bound
      have supply : PqEpochSupplyOpen config .bls budget step.epochOrbit ⟨fork, parent⟩
          (signed.message.slot.toNat - parent.slot.toNat) :=
        fun steps below r rOk boundary cached cachedOk pqR =>
          (pqEpochs steps below r rOk boundary cached cachedOk pqR).supplyOpen
      obtain ⟨slots, slotsOpened⟩ := exists_run_of_advanceSlotsAcross_open _ adv supply
      have due : upgradeDue config (⟨fork, advanced⟩ : ForkedBeaconState preset) = false :=
        upgradeDue_of_before fun next scheduled => by
          have := before next scheduled
          show advanced.slot.toNat < _
          omega
      exact ⟨(tailP.append slots).snoc (.block engine signed due applied),
        Run.pqSupplyOpenAtEnds_append tailP openedP slots slotsOpened⟩)
    found
  obtain ⟨run, opened⟩ := runs within
  exact witness state ⟨w, member, k, time, root, found⟩ within run opened

/-- **From PQ, a held honest state advances to the start of each later epoch up to the horizon.**

The advance stays within the registry limit. The horizon precedes the next scheduled fork. -/
theorem HeldHeadAdvanceInputs.advance {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs lastEpoch : Nat} {horizon : Epoch} {limit : Nat}
    -- The inputs of an advance through the epochs up to the horizon hold.
    (inputs : HeldHeadAdvanceInputs (e := e) start step limits budget epochs lastEpoch horizon
      limit)
    -- The preset, the configuration and the anchor meet what the advance reads of them.
    (setting : HeldHeadAdvanceSetting (e := e))
    -- The horizon is before the first epoch of the next consensus fork, if there is one.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- The fork is PQ or later.
    (pq : .pq ≤ fork) {state : BeaconState preset fork}
    -- An honest store holds the state at a time up to the limit.
    (held : HeldHonestState (e := e) limit state)
    -- The epoch of the state is before `epoch`.
    {epoch : Epoch} {startSlot : Slot} (behind : getCurrentEpoch state < epoch)
    -- The epoch `epoch` is at most the horizon, and `startSlot` is its first slot.
    (within : epoch ≤ horizon) (startOk : computeStartSlotAtEpoch preset epoch = .ok startSlot) :
    -- Processing the slots from the state to `startSlot` succeeds.
    ∃ shuffled, processSlots config .bls state startSlot = .ok shuffled ∧
      -- The registry of the result is within its limit.
      shuffled.RegistryWithinLimit := by
  obtain ⟨rootsNonzero, mixesNonzero, lookahead, positive⟩ := inputs.conditions.advanceFacts
  have := setting.projection
  have := setting.slashingsNonzero
  have stateWithin : state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ horizon.toNat := by
    have behindNat := UInt64.lt_iff_toNat_lt.mp behind
    have withinNat := UInt64.le_iff_toNat_le.mp within
    have : (getCurrentEpoch state).toNat = state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
      simp [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div]
    omega
  obtain ⟨spent, startEpoch, blocks, witness⟩ :=
    inputs.chainWitness setting forkWindow pq held stateWithin
  have epochsOpen := inputs.epochsOpen state spent startEpoch blocks held witness
  obtain ⟨spentLe, holds, fits, cover⟩ := witness
  have conditions := inputs.conditions.spend spentLe
  obtain ⟨w, member, k, time, root, found⟩ := held
  -- The epoch's start slot is after the state's slot, and in the horizon.
  have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
  have behindNat := UInt64.lt_iff_toNat_lt.mp behind
  have withinNat := UInt64.le_iff_toNat_le.mp within
  have stateEpoch : (getCurrentEpoch state).toNat =
      state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div]
  have slotLt : state.slot.toNat < startSlot.toNat := by
    rw [startNat]
    have := Nat.lt_mul_div_succ state.slot.toNat positive
    have := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat
      (show (getCurrentEpoch state).toNat + 1 ≤ epoch.toNat by omega)
    rw [stateEpoch] at this
    rw [Nat.mul_comm] at this
    omega
  have startEpochEq : startSlot.toNat / preset.SLOTS_PER_EPOCH.toNat = epoch.toNat := by
    rw [startNat, Nat.mul_div_cancel _ positive]
  have later : state.slot < startSlot := UInt64.lt_iff_toNat_lt.mpr slotLt
  set count := startSlot.toNat - state.slot.toNat with countEq
  have endSlot : state.slot.toNat + count = startSlot.toNat := by omega
  have bound : (state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤ horizon.toNat := by
    rw [endSlot, startEpochEq]
    exact withinNat
  -- The start slot is before the first slot of the next fork.
  have before : ∀ next ∈ config.nextConsensusFork fork,
      startSlot.toNat < next.2.toNat * preset.SLOTS_PER_EPOCH.toNat := fun next scheduled => by
    rw [startNat]
    exact Nat.mul_lt_mul_of_pos_right (by have := forkWindow next scheduled; omega) positive
  -- Each state on the way stays at the fork of the state.
  have stays : ∀ steps < count, ∀ reached,
      advanceSlotsAcross config .bls steps ⟨fork, state⟩ = .ok reached →
      ∃ ended, advanceSlots config .bls steps state = .ok ended ∧ reached = ⟨fork, ended⟩ := by
    intro steps below reached reachedOk
    rw [advanceSlotsAcross_eq_of_before steps fun next scheduled => by
      have := before next scheduled
      omega] at reachedOk
    cases ended : advanceSlots config .bls steps state with
    | error => simp [ended, Except.map] at reachedOk
    | ok ended' =>
      simp only [ended, Except.map, Except.ok.injEq] at reachedOk
      exact ⟨ended', rfl, reachedOk.symm⟩
  -- From PQ the signers and the epoch limit say nothing, and no upgrade is due.
  have signers : SignersAtEnds config .bls ⟨fork, state⟩ count := by
    intro steps below reached reachedOk _ _ _ early
    obtain ⟨_, -, rfl⟩ := stays steps below reached reachedOk
    exact absurd pq (Nat.not_le_of_lt early)
  have epochLimit : EpochLimitBeforeAltair (preset := preset) ⟨fork, state⟩ count :=
    fun early => absurd (Nat.le_trans (by decide) pq) (Nat.not_le_of_lt early)
  have noDue : ∀ steps < count, ∀ reached, advanceSlotsAcross config .bls steps ⟨fork, state⟩ =
      .ok reached → ∀ advanced, advanceSlot config .bls reached.state = .ok advanced →
      ∀ upgrading, UpgradesPass config .bls ⟨reached.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → False := by
    intro steps below reached reachedOk advanced advancedOk upgrading passes due
    obtain ⟨ended, endedOk, rfl⟩ := stays steps below reached reachedOk
    have endedSlot := advanceSlots_slot steps endedOk
    have advancedSlot := advanceSlot_slot advancedOk
    have notDue : upgradeDue config (⟨fork, advanced⟩ : ForkedBeaconState preset) = false :=
      upgradeDue_of_before fun next scheduled => by
        have := before next scheduled
        simp only at advancedSlot ⊢
        omega
    cases passes with
    | refl => exact absurd (notDue.symm.trans due) Bool.false_ne_true
    | step stepDue => exact absurd (notDue.symm.trans stepDue) Bool.false_ne_true
  -- No Heze upgrade is due, so the run needs no indices and no registrations or draws.
  have indices : IzarUpgradeIndices config .bls ⟨fork, state⟩ count :=
    fun steps below reached reachedOk advanced advancedOk upgrading passes due =>
      (noDue steps below reached reachedOk advanced advancedOk upgrading passes due).elim
  have izarInputs : IzarUpgradeInputs config .bls ⟨fork, state⟩ count :=
    fun steps below reached reachedOk advanced advancedOk upgrading passes due =>
      (noDue steps below reached reachedOk advanced advancedOk upgrading passes due).elim
  -- The draws end, from the candidate floor and the draws with lists that are not empty.
  have fill : CandidatesFillAtEnds config .bls ⟨fork, state⟩ count := by
    intro steps below reached reachedOk boundary pq' candidates candidatesOk
    obtain ⟨ended, endedOk, rfl⟩ := stays steps below reached reachedOk
    have endedSlot := advanceSlots_slot steps endedOk
    -- The epoch end is before the target's start slot, so its epoch is before the horizon.
    have endedEpoch : (getCurrentEpoch ended).toNat < horizon.toNat := by
      have : (getCurrentEpoch ended).toNat = ended.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
        simp [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div]
      rw [this]
      have endedLt : ended.slot.toNat < startSlot.toNat := by omega
      have := Nat.div_lt_of_lt_mul (n := preset.SLOTS_PER_EPOCH.toNat) (k := epoch.toNat)
        (by rw [Nat.mul_comm, ← startNat]; exact endedLt)
      omega
    exact inputs.floor w member k time root state found ended
      (eq_or_processSlots_of_advanceSlots endedOk (by have := startSlot.toNat_lt; omega))
      boundary endedEpoch pq' candidates candidatesOk
  -- From PQ, the other draw arms say nothing, and before the next fork no upgrade is due.
  have ofCandidates : DrawsEndOfCandidates config .bls ⟨fork, state⟩ count := by
    intro steps below reached reachedOk
    have hashDraws := inputs.draws state ⟨w, member, k, time, root, found⟩ count bound steps below
      reached reachedOk
    obtain ⟨ended, endedOk, rfl⟩ := stays steps below reached reachedOk
    refine ⟨fun boundary cached cachedOk =>
      EpochDrawsEndOfCandidates.of_pq pq (hashDraws boundary cached cachedOk), ?_⟩
    intro advanced advancedOk upgrading passes due _
    have endedSlot := advanceSlots_slot steps endedOk
    have advancedSlot := advanceSlot_slot advancedOk
    have notDue : upgradeDue config (⟨fork, advanced⟩ : ForkedBeaconState preset) = false :=
      upgradeDue_of_before fun next scheduled => by
        have := before next scheduled
        simp only at advancedSlot ⊢
        omega
    cases passes with
    | refl => exact absurd (notDue.symm.trans due) Bool.false_ne_true
    | step stepDue => exact absurd (notDue.symm.trans stepDue) Bool.false_ne_true
  have draws : DrawsEnd config .bls ⟨fork, state⟩ count :=
    DrawsEnd.of_candidates lookahead positive setting.orbit fill ofCandidates
  -- The states on the way are sized, from the run bounds of the chain.
  have sized : StatesSized config .bls ⟨fork, state⟩ count :=
    ChainHolds.statesSized conditions fits setting.delays
      (fun _ => setting.params (Nat.le_trans (by decide) pq)) holds pq
      (by rw [endSlot, startEpochEq]; omega) fun steps below reached reachedOk boundary cached
        cachedOk pq' =>
      (epochsOpen count bound steps below reached reachedOk boundary cached cachedOk pq').supplyOpen
  obtain ⟨after, afterOk, afterHolds⟩ := ChainHolds.processSlotsAcross_exists_ok conditions fits
    setting.delays holds later (by rw [startEpochEq]; omega) signers draws sized epochLimit
    indices izarInputs (epochsOpen count bound)
    fun _ _ _ _ _ => setting.params (Nat.le_trans (by decide) pq)
  rw [processSlotsAcross_of_before before] at afterOk
  cases processed : processSlots config .bls state startSlot with
  | error => simp [processed, Except.map] at afterOk
  | ok shuffled =>
    simp only [processed, Except.map, Except.ok.injEq] at afterOk
    subst afterOk
    refine ⟨shuffled, rfl, ?_⟩
    -- The advanced state keeps the facts of the chain, whose load is within the registry limit.
    have shuffledSlot := (processSlots_slot processed).2
    have counted : (getCurrentEpoch shuffled).toNat ≤ startEpoch + epochs := by
      have : (getCurrentEpoch shuffled).toNat = epoch.toNat := by
        simp [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div, shuffledSlot, startEpochEq]
      omega
    exact afterHolds.bounded.size_le.trans (afterHolds.run conditions counted).load.1

/-- **From PQ, each shuffling source of an honest store's window advances to its epoch.**

The store is held at a time up to the limit, and the window ends in an epoch up to the horizon.

This is the receiver read's `ShufflingSourcesAdvance`, and the caller's for `NearWindowCounts`. -/
theorem HeldHeadAdvanceInputs.shufflingSourcesAdvance {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs lastEpoch : Nat} {horizon : Epoch} {limit : Nat}
    -- The inputs of an advance through the epochs up to the horizon hold.
    (inputs : HeldHeadAdvanceInputs (e := e) start step limits budget epochs lastEpoch horizon
      limit)
    -- The preset, the configuration and the anchor meet what the advance reads of them.
    (setting : HeldHeadAdvanceSetting (e := e))
    -- The horizon is before the first epoch of the next consensus fork, if there is one.
    (forkWindow : ∀ next ∈ config.nextConsensusFork fork, horizon.toNat < next.2.toNat)
    -- The fork is PQ or later, and the validator `w` is honest.
    (pq : .pq ≤ fork) {w : ValidatorIndex} (member : w ∈ J) {k : Nat}
    -- Event `k` happens by the time `limit`.
    (time : (e.world k).time ≤ limit) {head : Root} {first last : Slot}
    -- The epoch of the last slot is at most the horizon.
    (inHorizon : computeEpochAtSlot preset last ≤ horizon) :
    -- In the store of `w`, the states behind the slots of the window advance to their epochs.
    ((e.world k).state w).ShufflingSourcesAdvance config head first last := by
  intro slot _ high ancestor source startSlot _ sourceOk behind startOk
  have found : ((e.world k).state w).blockStates[ancestor.root]? = some source := by
    unfold Store.blockState at sourceOk
    split at sourceOk
    · rename_i read
      simp only [pure, Except.pure, Except.ok.injEq] at sourceOk
      rw [read, sourceOk]
    · cases sourceOk
  refine inputs.advance setting forkWindow pq ⟨w, member, k, time, ancestor.root, found⟩ behind
    ?_ startOk
  -- The slot's epoch is at most the epoch of the window's end.
  refine UInt64.le_trans ?_ inHorizon
  rw [UInt64.le_iff_toNat_le]
  simp only [computeEpochAtSlot, UInt64.toNat_div]
  exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp high)

end EthLib.Consensus.Models.Network
