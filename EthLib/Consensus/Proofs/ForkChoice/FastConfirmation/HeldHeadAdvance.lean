module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.WindowReads
public import EthLib.Consensus.Proofs.Transition.Totality.CandidateDraws
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun
import EthLib.Consensus.Proofs.Transition.ForkBoundary

/-!
# Proofs: from PQ, held honest states advance through the epochs that no block ran

From PQ a store reads the committees of a slot from its shuffling source: the head's ancestor at the
slot, with its slots processed to the start of the slot's epoch (`Store.getSlotCommittee`). When no
block of the head's chain ran that epoch, the read runs the epoch transitions from a held state
itself. Before PQ the read takes the shuffling from the head state under the seed lookahead, and
runs no epoch transition.

`HeldHeadAdvanceInputs` names what the chain law `ChainHolds.processSlotsAcross_exists_ok` reads for
such an advance, and `HeldHeadAdvanceInputs.advance` proves the advance from it. Its fields:
- `floor`: the candidate floor `HeldCandidatesFloor`, a liveness assumption on the registry;
- `draws`: the draws ending once their lists are not empty, which depends on the hashes only;
- `conditions` and `chain`: the chain bounds, and a chain witness for each held state;
- `sized` and `epochsOpen`: the remaining open inputs of the chain law.
The other inputs of the chain law are derived: from PQ, `SignersAtEnds` and
`EpochLimitBeforeAltair` say nothing, and before the next fork no upgrade to PQ is due.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- Before the first slot of the next fork, a run of slots stays at the fork of the state. -/
theorem advanceSlotsAcross_eq_of_before :
    ∀ (count : Nat) {state : BeaconState preset fork},
      (∀ next ∈ config.nextFork fork,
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

What the blocks of the chain spent moves from the step's allowance into the start. The chain's
epochs reach the horizon, and its last epoch bounds them. -/
def ChainWitness (config : Config) (start : RunStart) (step : BlockStep)
    (budget epochs lastEpoch : Nat) (horizon : Epoch) (state : BeaconState preset fork)
    (spent : ChainSpend) (startEpoch blocks : Nat) : Prop :=
  spent ≤ step.allowance ∧
    ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch blocks state ∧
    startEpoch + epochs ≤ lastEpoch ∧ horizon.toNat ≤ startEpoch + epochs

/-- **From PQ, what an advance of a held honest state through the epochs up to the horizon reads.**

Each field is an input of the chain law `ChainHolds.processSlotsAcross_exists_ok`, or of the split
of its draw premise (`DrawsEnd.of_candidates`). PQ-FORK states how each is discharged. -/
structure HeldHeadAdvanceInputs (start : RunStart) (step : BlockStep)
    (budget epochs lastEpoch : Nat) (horizon : Epoch) (limit : Nat) : Prop where
  /-- The state type has a lawful SSZ projection at every fork, as on mainnet and minimal. -/
  projection : ∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)
  /-- The vectors of block roots, mixes and slashed balances are not empty. -/
  rootsNonzero : NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat
  mixesNonzero : NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat
  slashingsNonzero : NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat
  /-- The longest seed lookahead is longer than the shortest, as on mainnet and minimal. -/
  lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.MAX_SEED_LOOKAHEAD.toNat
  /-- The orbit is at least as large as the slots of an epoch, as on mainnet and minimal. -/
  orbit : preset.SLOTS_PER_EPOCH.toNat ≤ config.ORBIT_SIZE.toNat
  /-- An upgrade to PQ needs a positive unregistered delay, at least the withdrawal delay. -/
  delays : config.UpgradeDelayFits
  /-- The conditions of the chain hold. -/
  conditions : ChainConditions preset config start step budget epochs lastEpoch
  /-- The candidates fill the slots at each epoch end that a held honest state reaches. -/
  floor : HeldCandidatesFloor (e := e) horizon limit
  /-- Each held honest state is a state of the chain. -/
  chain : ∀ state, HeldHonestState (e := e) limit state →
    ∃ spent startEpoch blocks,
      ChainWitness config start step budget epochs lastEpoch horizon state spent startEpoch blocks
  /-- From a held honest state, the draws up to the horizon end once their lists are not empty. -/
  draws : ∀ state, HeldHonestState (e := e) limit state → ∀ count,
    (state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤ horizon.toNat →
      DrawsEndOfCandidates config .bls ⟨fork, state⟩ count
  /-- From a held honest state, the states reached up to the horizon are sized. -/
  sized : ∀ state, HeldHonestState (e := e) limit state → ∀ count,
    (state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤ horizon.toNat →
      StatesSized config .bls ⟨fork, state⟩ count
  /-- From a held honest state of a chain, each epoch end up to the horizon meets its open
  inputs. -/
  epochsOpen : ∀ state spent startEpoch blocks, HeldHonestState (e := e) limit state →
    ChainWitness config start step budget epochs lastEpoch horizon state spent startEpoch blocks →
    ∀ count, (state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤ horizon.toNat →
      PqEpochsOpen config .bls (start.spend spent) (step.spend spent) budget epochs
        ⟨fork, state⟩ count

/-- **From PQ, a held honest state advances to the start of each later epoch up to the horizon.**

The advance stays within the registry limit. The horizon precedes the next scheduled fork. -/
theorem HeldHeadAdvanceInputs.advance {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch : Nat} {horizon : Epoch} {limit : Nat}
    (inputs : HeldHeadAdvanceInputs (e := e) start step budget epochs lastEpoch horizon limit)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    (pq : .pq ≤ fork) {state : BeaconState preset fork} (held : HeldHonestState (e := e) limit state)
    {epoch : Epoch} {startSlot : Slot} (behind : getCurrentEpoch state < epoch)
    (within : epoch ≤ horizon) (startOk : computeStartSlotAtEpoch preset epoch = .ok startSlot) :
    ∃ shuffled, processSlots config .bls state startSlot = .ok shuffled ∧
      shuffled.RegistryWithinLimit := by
  have := inputs.projection
  have := inputs.rootsNonzero
  have := inputs.mixesNonzero
  have := inputs.slashingsNonzero
  obtain ⟨spent, startEpoch, blocks, witness⟩ := inputs.chain state held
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
  have before : ∀ next ∈ config.nextFork fork,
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
  have pqOk : PqUpgradesOk config .bls ⟨fork, state⟩ count := by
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
  -- The draws end, from the candidate floor and the draws with lists that are not empty.
  have fill : CandidatesFillAtEnds config .bls ⟨fork, state⟩ count := by
    intro steps below reached reachedOk boundary pq' candidates candidatesOk
    obtain ⟨ended, endedOk, rfl⟩ := stays steps below reached reachedOk
    have endedSlot := advanceSlots_slot steps endedOk
    have endedEpoch : (getCurrentEpoch ended).toNat ≤ horizon.toNat + 1 := by
      have : (getCurrentEpoch ended).toNat = ended.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
        simp [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div]
      rw [this]
      have := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat)
        (show ended.slot.toNat ≤ startSlot.toNat by omega)
      rw [startEpochEq] at this
      omega
    exact inputs.floor w member k time root state found ended
      (eq_or_processSlots_of_advanceSlots endedOk (by have := startSlot.toNat_lt; omega))
      boundary endedEpoch pq' candidates candidatesOk
  have draws : DrawsEnd config .bls ⟨fork, state⟩ count :=
    DrawsEnd.of_candidates inputs.lookahead positive inputs.orbit fill
      (inputs.draws state ⟨w, member, k, time, root, found⟩ count bound)
  have heldState : HeldHonestState (e := e) limit state := ⟨w, member, k, time, root, found⟩
  obtain ⟨after, afterOk, afterHolds⟩ := ChainHolds.processSlotsAcross_exists_ok conditions fits
    inputs.delays holds later (by rw [startEpochEq]; omega) signers draws
    (inputs.sized state heldState count bound) epochLimit pqOk
    (inputs.epochsOpen state spent startEpoch blocks heldState ⟨spentLe, holds, fits, cover⟩
      count bound)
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
    {budget epochs lastEpoch : Nat} {horizon : Epoch} {limit : Nat}
    (inputs : HeldHeadAdvanceInputs (e := e) start step budget epochs lastEpoch horizon limit)
    (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (forkWindow : ∀ next ∈ config.nextFork fork, horizon.toNat < next.2.toNat)
    (pq : .pq ≤ fork) {w : ValidatorIndex} (member : w ∈ J) {k : Nat}
    (time : (e.world k).time ≤ limit) {head : Root} {first last : Slot}
    (inHorizon : computeEpochAtSlot preset last ≤ horizon) :
    ((e.world k).state w).ShufflingSourcesAdvance config head first last := by
  intro slot _ high ancestor source startSlot _ sourceOk behind startOk
  have found : ((e.world k).state w).blockStates[ancestor.root]? = some source := by
    unfold Store.blockState at sourceOk
    split at sourceOk
    · rename_i read
      simp only [pure, Except.pure, Except.ok.injEq] at sourceOk
      rw [read, sourceOk]
    · cases sourceOk
  refine inputs.advance positive forkWindow pq ⟨w, member, k, time, ancestor.root, found⟩ behind
    ?_ startOk
  -- The slot's epoch is at most the epoch of the window's end.
  refine UInt64.le_trans ?_ inHorizon
  rw [UInt64.le_iff_toNat_le]
  simp only [computeEpochAtSlot, UInt64.toNat_div]
  exact Nat.div_le_div_right (UInt64.le_iff_toNat_le.mp high)

end EthLib.Consensus.Models.Network
