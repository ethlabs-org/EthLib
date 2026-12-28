module

public import EthLib.Consensus.Proofs.ForkSchedule
public import EthLib.Consensus.Proofs.Transition.Totality.ChainHolds

/-!
# Proofs: every slot advance within the horizon succeeds on a bounded state

A run of slots advances a state one slot at a time, with the upgrades due on the way.

Each state that it reaches keeps the invariant, the shape of the state and the bounds of the run.

So every slot advance within the horizon succeeds, under hypotheses on the states reached.

The `_pq` forms replace the cut before PQ with open inputs in the first two epochs.

After them they use the run's arithmetic at Izar's cap.

The other hypotheses stay.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The facts that each state of a bounded run of slots keeps.

The run starts at a given epoch, and the bounds count the epochs since then.

Before Altair, the pending attestations are as block processing stored and checked them. -/
structure RunHolds (config : Config) (start : RunStart) (budget startEpoch : Nat) {fork : Fork}
    (state : BeaconState preset fork) : Prop where
  /-- The state is at the first epoch of the run or later. -/
  started : startEpoch ≤ (getCurrentEpoch state).toNat
  /-- The state keeps the invariant of the state transition. -/
  invariant : Invariant state
  /-- The state keeps its shape. -/
  shaped : Shaped state
  /-- Each pending attestation has its slot in its epoch, a nonzero delay, and a known proposer. -/
  wellFormed : PendingWellFormed state
  /-- The committee and the signers of each pending attestation succeed. -/
  resolved : PendingResolved state
  /-- In the first two epochs after genesis, the two justified checkpoints are equal. -/
  early : JustifiedEarly state
  /-- Each pending attestation has the target and the source that its block checked. -/
  voted : PendingVoted Set.univ state
  /-- The bounds of the run hold, after as many epochs as the state is past the first one. -/
  bounded : RunBounded config start budget ((getCurrentEpoch state).toNat - startEpoch) state
  /-- From the second epoch of the run, no one has signed in the current epoch. -/
  quietCurrent : startEpoch < (getCurrentEpoch state).toNat → QuietCurrent state
  /-- From the third epoch of the run, no one has signed. -/
  quiet : startEpoch + 2 ≤ (getCurrentEpoch state).toNat → Quiet state
  /-- Each slashed validator has an assigned exit. -/
  exiting : SlashedExitAssigned state
  /-- The pending consolidations are ordered, and each names two different validators. -/
  queued : PendingConsolidationsSound config state
  /-- Each validator with a participation flag set is active at the epoch of the flag. -/
  flagged : FlagsActive state
  /-- At Heze each registration has execution credentials and each owner occurs once. -/
  registrations : ∀ (heze : .hegota ≤ fork) (before : fork < .izar),
    RegistrationsReachable state ⟨heze, before⟩
  /-- From PQ the attesting sets are well formed. -/
  sets : AttestingSetsWellFormed state
  /-- Each pool fits the registry and each orbit draws as many members as fit. -/
  orbitSizes : OrbitSizes config state
  /-- From PQ the ring holds exactly the sets of the window around the current epoch. -/
  ring : RingHolds state (getCurrentEpoch state).toNat
  /-- No run reaches the tag `.izar`, since Heze upgrades straight to the tag `.pq`. -/
  scheduled : fork ≠ .izar

/-- Before the tag `.pq`, a run is before Izar, since it never reaches the tag `.izar`. -/
private theorem RunHolds.lt_izar {start : RunStart} {budget startEpoch : Nat} {fork : Fork}
    {state : BeaconState preset fork} (holds : RunHolds config start budget startEpoch state)
    (early : fork < .pq) : fork < .izar := by
  have scheduled := holds.scheduled
  cases fork <;> first | exact absurd rfl scheduled | exact absurd early (by decide) | decide

/-- Each stored candidate count fits the registry. -/
theorem RunHolds.setsCounted (holds : RunHolds config start budget startEpoch state) :
    AttestingSetsCounted state := fun pq e set ok => (holds.orbitSizes pq e set ok).1

/-- A state that keeps the facts of a run keeps those of a chain whose blocks raise no bound. -/
theorem RunHolds.toChainHolds {start : RunStart} {budget startEpoch : Nat} {fork : Fork}
    {state : BeaconState preset fork} (holds : RunHolds config start budget startEpoch state)
    -- The effective balances are within the budget.
    (budgeted : effectiveBalanceSum state ≤ budget) :
    ChainHolds config start BlockStep.zero budget startEpoch 0 state := by
  refine ⟨holds.started, holds.invariant, holds.shaped, holds.wellFormed, holds.resolved,
    holds.early, holds.voted, Nat.zero_le _, ?_, ⟨0, 0, ?_⟩, holds.exiting, holds.queued,
    holds.flagged, holds.registrations, holds.sets, holds.orbitSizes,
    holds.ring, holds.scheduled⟩
  · rw [RunStart.afterChain_zero]
    exact holds.bounded
  · -- Before any block, the chain has charged nothing.
    exact ChainCharge.zero holds.bounded.supply holds.bounded.slashed
      holds.invariant.balancesMatch budgeted

/-- A state that keeps the facts of a run keeps those of a chain with any step, before any block.

The effective balances must be within the budget. -/
theorem RunHolds.toChainHolds_step {start : RunStart} {step : BlockStep} {budget startEpoch : Nat}
    {fork : Fork} {state : BeaconState preset fork}
    (holds : RunHolds config start budget startEpoch state)
    (budgeted : effectiveBalanceSum state ≤ budget) :
    ChainHolds config start step budget startEpoch 0 state := by
  have chain := holds.toChainHolds budgeted
  -- With no block, the chain raises the supply by the rewards and three fixed bounds.
  --
  -- They are the departure bound, the cap of one block and the whistle bound.
  have raised : ∀ elapsed, start.afterChain step 0 elapsed =
      { start with
        supply := start.supply + (elapsed + 1) * (step.rewards + step.epochOrbit) +
          step.departures + step.cap + step.whistle
        slashed := start.slashed + step.slashed } := by
    intro elapsed
    cases start
    simp [RunStart.afterChain, RunStart.afterBlocks]
  refine ⟨chain.started, chain.invariant, chain.shaped, chain.wellFormed, chain.resolved,
    chain.early, chain.voted, chain.counted, ?_, ⟨0, 0, ?_⟩, chain.exiting, chain.queued,
    chain.flagged, chain.registrations, chain.sets, chain.orbitSizes, chain.ring,
    chain.scheduled⟩
  · rw [raised]
    exact holds.bounded.raise (by omega) (Nat.le_add_right _ _)
  · exact ChainCharge.zero holds.bounded.supply holds.bounded.slashed
      holds.invariant.balancesMatch budgeted

/-- A state of a bounded run, before the end of the run, has its effective balances in the budget.
-/
private theorem RunHolds.budgeted {start : RunStart} {budget epochs lastEpoch startEpoch : Nat}
    {fork : Fork} {state : BeaconState preset fork}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunHolds config start budget startEpoch state)
    (within : (state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs) :
    effectiveBalanceSum state ≤ budget := by
  have epoch := getCurrentEpoch_toNat state
  have next := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat)
    (Nat.le_add_right state.slot.toNat 1)
  exact holds.bounded.effective_le conditions (by omega)

/-! ## One slot -/

/-- A state of a chain whose blocks raise no bound, with the absence of signers, is in a run. -/
private theorem RunHolds.of_chainHolds {start : RunStart} {budget startEpoch blocks : Nat}
    {fork : Fork}
    {state : BeaconState preset fork}
    (holds : ChainHolds config start BlockStep.zero budget startEpoch blocks state)
    (quietCurrent : startEpoch < (getCurrentEpoch state).toNat → QuietCurrent state)
    (quiet : startEpoch + 2 ≤ (getCurrentEpoch state).toNat → Quiet state) :
    RunHolds config start budget startEpoch state := by
  have bounded := holds.bounded
  rw [RunStart.afterChain_zero] at bounded
  exact ⟨holds.started, holds.invariant, holds.shaped, holds.wellFormed, holds.resolved,
    holds.early, holds.voted, bounded, quietCurrent, quiet, holds.exiting, holds.queued,
    holds.flagged, holds.registrations, holds.sets, holds.orbitSizes,
    holds.ring, holds.scheduled⟩

/-- At the end of each epoch of a run, the signers hold at most the active balance.

In the first two epochs of the run this is the hypothesis, and after them no one has signed.

Only an epoch end before PQ reads the signers. -/
private theorem RunHolds.signers {start : RunStart} {budget startEpoch : Nat} {fork : Fork}
    {state : BeaconState preset fork} (holds : RunHolds config start budget startEpoch state)
    (signers : (getCurrentEpoch state).toNat < startEpoch + 2 →
      (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot state = .ok cached → fork < .pq → SignersWithinActive cached) :
    (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot state = .ok cached → fork < .pq → SignersWithinActive cached := by
  intro boundary cached cachedOk before
  by_cases early : (getCurrentEpoch state).toNat < startEpoch + 2
  · exact signers early boundary cached cachedOk before
  · obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact (holds.quiet (by omega)).signers

/-- The signers of a run meet the epoch ends of a chain, which also accept enough active stake. -/
private theorem RunHolds.signersOrStake {start : RunStart} {budget startEpoch rise : Nat}
    {fork : Fork} {state : BeaconState preset fork}
    -- A state of a run.
    (holds : RunHolds config start budget startEpoch state)
    -- In the first two epochs of the run, the signers before PQ hold at most the active balance.
    (signers : (getCurrentEpoch state).toNat < startEpoch + 2 →
      (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot state = .ok cached → fork < .pq → SignersWithinActive cached) :
    -- At an epoch end before PQ, the signers are within the active balance, or the stake covers.
    (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot state = .ok cached → fork < .pq →
        SignersWithinActive cached ∨ StakeCovers budget rise cached :=
  fun boundary cached cachedOk early => .inl (holds.signers signers boundary cached cachedOk early)

/-- One slot keeps the absence of signers of a run, with the upgrades on the way. -/
private theorem RunHolds.quiet_of_advanceSlotAcross {start : RunStart} {budget startEpoch : Nat}
    {forked next : ForkedBeaconState preset}
    (holds : RunHolds config start budget startEpoch forked.state)
    (computed : advanceSlotAcross config checks forked = .ok next) :
    (startEpoch < (getCurrentEpoch next.state).toNat → QuietCurrent next.state) ∧
      (startEpoch + 2 ≤ (getCurrentEpoch next.state).toNat → Quiet next.state) := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  have epochEq : getCurrentEpoch next.state = getCurrentEpoch advanced := by
    unfold getCurrentEpoch
    rw [processUpgrades_slot upgraded]
  rw [epochEq]
  -- The epoch moves on by at most one.
  have moves : (getCurrentEpoch advanced).toNat = (getCurrentEpoch forked.state).toNat ∨
      (getCurrentEpoch advanced).toNat = (getCurrentEpoch forked.state).toNat + 1 := by
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, advanceSlot_slot advancedOk,
      Nat.succ_div]
    split <;> simp
  refine ⟨fun late => ?_, fun late => ?_⟩
  · refine QuietCurrent.of_processUpgrades (forked := ⟨forked.fork, advanced⟩) ?_ upgraded
    change QuietCurrent advanced
    rcases moves with same | crossed
    · exact (holds.quietCurrent (by omega)).of_advanceSlot advancedOk
    · exact advanceSlot_quietCurrent_of_lt advancedOk (by omega)
  · refine Quiet.of_processUpgrades (forked := ⟨forked.fork, advanced⟩) ?_ upgraded
    change Quiet advanced
    rcases moves with same | crossed
    · exact (holds.quiet (by omega)).of_advanceSlot advancedOk
    · exact (holds.quietCurrent (by omega)).quiet_of_advanceSlot_of_lt advancedOk (by omega)

/-- Blocks that raise no bound leave the top of the chain at the start. -/
private theorem RunStart.chainTop_zero (start : RunStart) (epochs : Nat) :
    start.chainTop preset BlockStep.zero epochs = start := by
  cases start
  simp [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks,
    BlockStep.zero]

/-- From PQ, an epoch end of a run meets the input of a quiet chain epoch.

In the first two epochs of the run it meets its open inputs.

After them no one has signed (`RunHolds.quiet`), and the run's arithmetic at Izar's cap holds. -/
private theorem RunHolds.pqEpoch {start : RunStart} {budget epochs startEpoch : Nat} {fork : Fork}
    {state : BeaconState preset fork} (holds : RunHolds config start budget startEpoch state)
    (pqEarly : (getCurrentEpoch state).toNat < startEpoch + 2 →
      (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot state = .ok cached → ∀ pq : .pq ≤ fork,
        PqEpochOpenAt config checks start BlockStep.zero budget epochs cached pq)
    (pqRun : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 → .pq ≤ fork →
      PqRunConditions preset config start budget epochs) :
    (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot state = .ok cached → ∀ pq : .pq ≤ fork,
        PqEpochOpenAt config checks start BlockStep.zero budget epochs cached pq ∨
          (Quiet cached ∧ PqRunConditions preset config
            (start.chainTop preset BlockStep.zero epochs) budget epochs) := by
  intro boundary cached cachedOk pq
  by_cases early : (getCurrentEpoch state).toNat < startEpoch + 2
  · exact .inl (pqEarly early boundary cached cachedOk pq)
  · refine .inr ⟨?_, by rw [RunStart.chainTop_zero]; exact pqRun boundary pq⟩
    -- The cached roots keep every flag.
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact holds.quiet (by omega)

/-- An epoch end of a run from Izar is from PQ, where the run's arithmetic aligns Izar's cap. -/
private theorem RunHolds.izarAligned {start : RunStart} {budget epochs startEpoch : Nat}
    {fork : Fork} {state : BeaconState preset fork}
    (holds : RunHolds config start budget startEpoch state)
    (pqRun : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 → .pq ≤ fork →
      PqRunConditions preset config start budget epochs) :
    (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 → IzarAlignment preset fork :=
  fun boundary izar => by
    by_cases pq : .pq ≤ fork
    · exact (pqRun boundary pq).aligned (by decide)
    · exact absurd izar (Nat.not_le_of_lt (holds.lt_izar (Nat.lt_of_not_le pq)))

/-- One slot of a bounded run succeeds, with the upgrades due at the slot it reaches.

An epoch it ends may be from PQ.

In the first two epochs of the run such an end meets its open inputs.

After them no one has signed.

The run's arithmetic at Izar's cap then replaces the open inputs.

The other premises stay. -/
theorem RunHolds.advanceSlotAcross_exists_ok_pq
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {budget epochs lastEpoch startEpoch : Nat}
    {forked : ForkedBeaconState preset}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    -- The run ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    (holds : RunHolds config start budget startEpoch forked.state)
    -- From Gloas, the state is sized, so that the slot can take its root.
    (sized : .glamsterdam ≤ forked.fork → Serialization.Ssz.SszType.Sized forked.state)
    -- The epoch of the next slot is at most the first epoch of the run plus the number of epochs.
    (within : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- Before PQ, in the first two epochs of the run, the signers hold at most the active balance.
    (signers : (getCurrentEpoch forked.state).toNat < startEpoch + 2 →
      (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → forked.fork < .pq →
        SignersWithinActive cached)
    -- From PQ, in the first two epochs of the run, an epoch it ends meets its open inputs.
    (pqEarly : (getCurrentEpoch forked.state).toNat < startEpoch + 2 →
      (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → ∀ pq : .pq ≤ forked.fork,
        PqEpochOpenAt config checks start BlockStep.zero budget epochs cached pq)
    -- From PQ, an epoch it ends reads the run's arithmetic at Izar's cap.
    (pqRun : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      .pq ≤ forked.fork → PqRunConditions preset config start budget epochs)
    -- From PQ, the consolidation charge of an epoch fits one step of the exit ceiling.
    (consolidation : epochConsolidationChargeAt preset config budget ≤ start.exitStep preset budget)
    -- At the end of an epoch, the draws of the epoch transition end.
    (draws : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → EpochDrawsEnd config checks cached)
    -- The draws of the upgrades due at the next slot end, except the upgrades to Izar and to PQ.
    (upgradeDraws : ∀ advanced, advanceSlot config checks forked.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨forked.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → upgrading.fork ≠ .hegota →
          upgrading.fork ≠ .izar →
          UpgradeDrawsEnd upgrading)
    -- At a due upgrade from Heze, each stored index names an entry.
    --
    -- It also asks three things of the preset, which mainnet and minimal prove:
    --
    -- - Electra's cap is at most Izar's;
    -- - Izar's cap is below `2^63`;
    -- - an epoch has at most as many slots as an orbit has members.
    (indices : IzarUpgradeIndicesAt config checks forked)
    -- At a due upgrade from Heze, enough validators are registered and the draws end.
    (izarInputs : IzarUpgradeInputsAt config checks forked)
    -- Before Altair, the epoch is within the limit before Altair.
    (limit : forked.fork < .altair →
      (getCurrentEpoch forked.state).toNat ≤ preset.epochLimitBeforeAltair) :
    ∃ next, advanceSlotAcross config checks forked = .ok next := by
  exact ChainHolds.advanceSlotAcross_exists_ok_quiet (conditions.toChain consolidation) fits
    (holds.toChainHolds (holds.budgeted conditions within)) sized within
    (holds.signersOrStake signers) (holds.pqEpoch pqEarly pqRun) (holds.izarAligned pqRun)
    draws upgradeDraws indices izarInputs limit

/-- One slot of a bounded run succeeds, with the upgrades due at the slot it reaches. -/
theorem RunHolds.advanceSlotAcross_exists_ok
    -- The states have lawful SSZ types, and three buffers of the preset have a positive length.
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    -- The bounds at the start, a budget, a count of epochs, and two epochs.
    {start : RunStart} {budget epochs lastEpoch startEpoch : Nat}
    -- The state before the slot, with its fork.
    {forked : ForkedBeaconState preset}
    -- The conditions of the run hold for that many epochs, up to the last epoch.
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    -- The run ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The state keeps the facts of a run that starts at `startEpoch`.
    (holds : RunHolds config start budget startEpoch forked.state)
    -- From Gloas, the state is sized, so that the slot can take its root.
    (sized : .glamsterdam ≤ forked.fork → Serialization.Ssz.SszType.Sized forked.state)
    -- The epoch of the next slot is at most the first epoch of the run plus the number of epochs.
    (within : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- In the first two epochs of the run, the signers hold at most the active balance.
    (signers : (getCurrentEpoch forked.state).toNat < startEpoch + 2 →
      (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → SignersWithinActive cached)
    -- An epoch it ends is before PQ: the cut of PQ-FORK.
    (early : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 → forked.fork < .pq)
    -- From PQ, the consolidation charge of an epoch fits one step of the exit ceiling.
    (consolidation : epochConsolidationChargeAt preset config budget ≤ start.exitStep preset budget)
    -- At the end of an epoch, the draws of the epoch transition end.
    (draws : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → EpochDrawsEnd config checks cached)
    -- The draws of the upgrades due at the next slot end, except the upgrades to Izar and to PQ.
    (upgradeDraws : ∀ advanced, advanceSlot config checks forked.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨forked.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → upgrading.fork ≠ .hegota →
          upgrading.fork ≠ .izar →
          UpgradeDrawsEnd upgrading)
    -- At a due upgrade from Heze, each stored index names an entry.
    --
    -- It also asks three things of the preset, which mainnet and minimal prove:
    --
    -- - Electra's cap is at most Izar's;
    -- - Izar's cap is below `2^63`;
    -- - an epoch has at most as many slots as an orbit has members.
    (indices : IzarUpgradeIndicesAt config checks forked)
    -- At a due upgrade from Heze, enough validators are registered and the draws end.
    (izarInputs : IzarUpgradeInputsAt config checks forked)
    -- Before Altair, the epoch is within the limit before Altair.
    (limit : forked.fork < .altair →
      (getCurrentEpoch forked.state).toNat ≤ preset.epochLimitBeforeAltair) :
    -- The slot and its upgrades succeed.
    ∃ next, advanceSlotAcross config checks forked = .ok next :=
  RunHolds.advanceSlotAcross_exists_ok_pq conditions fits holds sized within
    (fun first boundary cached cachedOk _ => signers first boundary cached cachedOk)
    (fun _ boundary _ _ pq => absurd pq (Nat.not_le_of_lt (early boundary)))
    (fun boundary pq => absurd pq (Nat.not_le_of_lt (early boundary)))
    consolidation draws upgradeDraws indices izarInputs limit

/-- One slot of a bounded run keeps the facts of the run, with the upgrades on the way.

An epoch it ends from PQ meets its open inputs in the first two epochs of the run.

After them the run's arithmetic at Izar's cap replaces the open inputs; the other premises stay. -/
theorem RunHolds.of_advanceSlotAcross_pq {start : RunStart}
    {budget epochs lastEpoch startEpoch : Nat} {forked next : ForkedBeaconState preset}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch)
    (holds : RunHolds config start budget startEpoch forked.state)
    (within : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    (signers : (getCurrentEpoch forked.state).toNat < startEpoch + 2 →
      (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → forked.fork < .pq →
        SignersWithinActive cached)
    (pqEarly : (getCurrentEpoch forked.state).toNat < startEpoch + 2 →
      (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → ∀ pq : .pq ≤ forked.fork,
        PqEpochOpenAt config checks start BlockStep.zero budget epochs cached pq)
    (pqRun : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      .pq ≤ forked.fork → PqRunConditions preset config start budget epochs)
    -- An upgrade to PQ needs a positive unregistered delay, at least the withdrawal delay.
    (delays : config.UpgradeDelayFits)
    -- From PQ, the consolidation charge of an epoch fits one step of the exit ceiling.
    (consolidation : epochConsolidationChargeAt preset config budget ≤ start.exitStep preset budget)
    -- An upgrade to Izar needs Electra's largest effective balance to be at most Izar's.
    (order : forked.fork < .izar → .izar ≤ next.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (computed : advanceSlotAcross config checks forked = .ok next) :
    RunHolds config start budget startEpoch next.state := by
  obtain ⟨quietCurrent, quiet⟩ := holds.quiet_of_advanceSlotAcross computed
  exact RunHolds.of_chainHolds (ChainHolds.of_advanceSlotAcross_quiet
    (conditions.toChain consolidation) fits (holds.toChainHolds (holds.budgeted conditions within))
    within (holds.signersOrStake signers)
    (fun boundary cached cachedOk pq => (holds.pqEpoch pqEarly pqRun boundary cached cachedOk pq).elim
      (fun opened => .inr opened.supplyOpen) (fun quiet => .inl quiet.1))
    (holds.izarAligned pqRun) (fun _ => delays) order computed)
    quietCurrent quiet

/-- One slot of a bounded run keeps the facts of the run, with the upgrades on the way. -/
theorem RunHolds.of_advanceSlotAcross
    -- The bounds at the start, a budget, a count of epochs, two epochs, and two states.
    {start : RunStart}
    {budget epochs lastEpoch startEpoch : Nat} {forked next : ForkedBeaconState preset}
    -- The conditions of the run hold for that many epochs, up to the last epoch.
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    -- The run ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    -- The state keeps the facts of a run that starts at `startEpoch`.
    (holds : RunHolds config start budget startEpoch forked.state)
    -- The epoch of the next slot is at most the first epoch of the run plus the number of epochs.
    (within : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- In the first two epochs of the run, the signers hold at most the active balance.
    (signers : (getCurrentEpoch forked.state).toNat < startEpoch + 2 →
      (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → SignersWithinActive cached)
    -- An epoch it ends is before PQ: the cut of PQ-FORK.
    (early : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 → forked.fork < .pq)
    -- An upgrade to PQ needs a positive unregistered delay, at least the withdrawal delay.
    (delays : config.UpgradeDelayFits)
    -- From PQ, the consolidation charge of an epoch fits one step of the exit ceiling.
    (consolidation : epochConsolidationChargeAt preset config budget ≤ start.exitStep preset budget)
    -- An upgrade to Izar needs Electra's largest effective balance to be at most Izar's.
    (order : forked.fork < .izar → .izar ≤ next.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The slot and its upgrades take `forked` to `next`.
    (computed : advanceSlotAcross config checks forked = .ok next) :
    -- The next state keeps the facts of the run.
    RunHolds config start budget startEpoch next.state :=
  RunHolds.of_advanceSlotAcross_pq conditions fits holds within
    (fun first boundary cached cachedOk _ => signers first boundary cached cachedOk)
    (fun _ boundary _ _ pq => absurd pq (Nat.not_le_of_lt (early boundary)))
    (fun boundary pq => absurd pq (Nat.not_le_of_lt (early boundary)))
    delays consolidation order computed

/-- A slot that crosses Izar upgrades from Heze, whose bounds order the two maxima. -/
theorem IzarUpgradeIndicesAt.order {forked next : ForkedBeaconState preset}
    (indices : IzarUpgradeIndicesAt config checks forked)
    (computed : advanceSlotAcross config checks forked = .ok next)
    (early : forked.fork < .izar) (late : .izar ≤ next.fork) :
    preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  have bounds := indices advanced advancedOk
  -- Each upgrade before the crossing leaves the facts of the upgrades after it.
  replace early : (⟨forked.fork, advanced⟩ : ForkedBeaconState preset).fork < .izar := early
  generalize (⟨forked.fork, advanced⟩ : ForkedBeaconState preset) = upgrading
    at bounds upgraded early
  fun_induction processUpgrades config checks upgrading with
  | case1 upgrading due more =>
    obtain ⟨post, postOk, rest⟩ := bind_ok_iff.mp upgraded
    by_cases crossed : .izar ≤ post.val.fork
    · have heze := (upgradeNext_eq_pq_of_crossing postOk early crossed).1
      clear more rest crossed postOk post
      obtain ⟨fork, pre⟩ := upgrading
      dsimp only at heze
      subst heze
      exact (bounds _ (.refl _) due pre rfl).2.electra
    · exact more post (fun reached pass => bounds reached (.step due postOk pass)) rest
        (Nat.lt_of_not_le crossed)
  | case2 upgrading _ =>
    cases upgraded
    exact absurd late (Nat.not_le_of_lt early)

/-- A run of slots succeeds and keeps a fact when each of its slot advances does. -/
theorem advanceSlotsAcross_of_step
    -- The fact that the run keeps, and a condition on each state before a slot.
    {Holds Ahead : ForkedBeaconState preset → Prop}
    -- The last epoch of the run.
    {lastEpoch : Nat}
    -- A slot advance from a state with the fact succeeds and keeps it, under three conditions.
    (step : ∀ {forked : ForkedBeaconState preset}, Holds forked →
      -- Its next slot is within the last epoch.
      (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ lastEpoch →
      -- Its state meets the condition.
      Ahead forked →
      -- Before Altair, its epoch is within the epoch limit before Altair.
      (forked.fork < .altair →
        (getCurrentEpoch forked.state).toNat ≤ preset.epochLimitBeforeAltair) →
      ∃ next, advanceSlotAcross config checks forked = .ok next ∧ Holds next) :
    -- For a count of slots, the run starts from a state with the fact.
    ∀ (count : Nat) {forked : ForkedBeaconState preset}, Holds forked →
      -- Its last slot is within the last epoch.
      (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤ lastEpoch →
      -- It meets the condition at each state it reaches before its end.
      (∀ steps < count, ∀ reached,
        advanceSlotsAcross config checks steps forked = .ok reached → Ahead reached) →
      -- Before Altair, it ends within the epoch limit.
      EpochLimitBeforeAltair forked count →
      -- The run succeeds, and its last state has the fact.
      ∃ after, advanceSlotsAcross config checks count forked = .ok after ∧ Holds after := by
  intro count
  induction count with
  | zero => exact fun holds _ _ _ => ⟨_, rfl, holds⟩
  | succ count ih =>
    intro forked holds within ahead limit
    have stepWithin : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ lastEpoch :=
      (Nat.div_le_div_right (by omega)).trans within
    have stepLimit : forked.fork < .altair →
        (getCurrentEpoch forked.state).toNat ≤ preset.epochLimitBeforeAltair := fun before => by
      rw [getCurrentEpoch_toNat]
      exact (Nat.div_le_div_right (by omega)).trans (limit before)
    obtain ⟨next, nextOk, nextHolds⟩ :=
      step holds stepWithin (ahead 0 (Nat.succ_pos _) forked rfl) stepLimit
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp nextOk
    have nextSlot : next.state.slot.toNat = forked.state.slot.toNat + 1 := by
      rw [processUpgrades_slot upgraded]
      exact advanceSlot_slot advancedOk
    have nextConsensusFork : forked.fork ≤ next.fork :=
      processUpgrades_fork_le (forked := ⟨forked.fork, advanced⟩) upgraded
    -- The rest of the run starts from the next state, one step later.
    have shifted : ∀ {steps reached}, advanceSlotsAcross config checks steps next = .ok reached →
        advanceSlotsAcross config checks (steps + 1) forked = .ok reached := fun reachedOk => by
      simp only [advanceSlotsAcross, nextOk, bind, Except.bind]
      exact reachedOk
    obtain ⟨after, afterOk, afterHolds⟩ := ih (forked := next) nextHolds
      (by rwa [nextSlot, Nat.add_right_comm, Nat.add_assoc])
      (fun steps below reached reachedOk =>
        ahead (steps + 1) (by omega) reached (shifted reachedOk))
      (fun before => by
        rw [nextSlot, Nat.add_right_comm, Nat.add_assoc]
        exact limit (Nat.lt_of_le_of_lt nextConsensusFork before))
    exact ⟨after, by simp only [advanceSlotsAcross, nextOk, bind, Except.bind]; exact afterOk,
      afterHolds⟩

/-- Before PQ, in the first two epochs of a run, the signers hold at most the total active balance.

The condition reads the state at the end of each of those epochs, with the roots cached.

From PQ the epoch reads no signer, so the condition asks nothing there. -/
def SignersEarlyBeforePq (config : Config) (checks : SignatureChecks)
    (forked : ForkedBeaconState preset) (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    (getCurrentEpoch reached.state).toNat < (getCurrentEpoch forked.state).toNat + 2 →
    (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
    ∀ cached, processSlot reached.state = .ok cached → reached.fork < .pq →
      SignersWithinActive cached

/-- `SignersEarly` asks for the signers at every fork, so it gives `SignersEarlyBeforePq`. -/
theorem SignersEarly.beforePq {forked : ForkedBeaconState preset} {count : Nat}
    (signers : SignersEarly config checks forked count) :
    SignersEarlyBeforePq config checks forked count :=
  fun steps below reached reachedOk first boundary cached cachedOk _ =>
    signers steps below reached reachedOk first boundary cached cachedOk

/-- From PQ, in the first two epochs of a run of empty slots, each epoch end meets its open inputs.

The epochs count from the first epoch of the run.

The inputs are those of a chain whose blocks raise no bound (`BlockStep.zero`).

From the third epoch no flag is set, and the run needs none of them. -/
def PqEarlyEpochsOpen (config : Config) (checks : SignatureChecks) (start : RunStart)
    (budget epochs : Nat) (forked : ForkedBeaconState preset) (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    (getCurrentEpoch reached.state).toNat < (getCurrentEpoch forked.state).toNat + 2 →
    (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
    ∀ cached, processSlot reached.state = .ok cached → ∀ pq : .pq ≤ reached.fork,
      PqEpochOpenAt config checks start BlockStep.zero budget epochs cached pq

/-- A run of slots from a state of a run succeeds and keeps the facts of the run.

The hypotheses on the states it reaches read the first epoch of the run.

From PQ, an epoch end in the first two epochs meets its open inputs.

Every epoch end from PQ reads the run's arithmetic at Izar's cap. -/
private theorem advanceSlotsAcross_run
    -- The states have lawful SSZ types, and three buffers of the preset have a positive length.
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    -- The bounds at the start, a budget, a count of epochs, and two epochs.
    {start : RunStart} {budget epochs lastEpoch startEpoch : Nat}
    -- The conditions of the run hold for that many epochs, up to the last epoch.
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    -- The run ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch) (delays : config.UpgradeDelayFits)
    -- From PQ, the consolidation charge of an epoch fits one step of the exit ceiling.
    (consolidation : epochConsolidationChargeAt preset config budget ≤
      start.exitStep preset budget) :
    -- For a count of slots, the state keeps the facts of a run that starts at `startEpoch`.
    ∀ (count : Nat) {forked : ForkedBeaconState preset},
      RunHolds config start budget startEpoch forked.state →
      -- The last slot is in an epoch at most `startEpoch + epochs`.
      (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs →
      -- In the first two epochs of the run, the signers hold at most the active balance.
      (∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
        (getCurrentEpoch reached.state).toNat < startEpoch + 2 →
        (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot reached.state = .ok cached → reached.fork < .pq →
          SignersWithinActive cached) →
      (∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
        (getCurrentEpoch reached.state).toNat < startEpoch + 2 →
        (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot reached.state = .ok cached → ∀ pq : .pq ≤ reached.fork,
          PqEpochOpenAt config checks start BlockStep.zero budget epochs cached pq) →
      (∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
        (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        .pq ≤ reached.fork → PqRunConditions preset config start budget epochs) →
      -- The draws end, and the states it reaches are sized.
      DrawsEnd config checks forked count → StatesSized config checks forked count →
      -- Before Altair, the run ends within the epoch limit.
      EpochLimitBeforeAltair forked count → IzarUpgradeIndices config checks forked count →
      IzarUpgradeInputs config checks forked count →
      -- The run succeeds, and its last state keeps the facts of the run.
      ∃ after, advanceSlotsAcross config checks count forked = .ok after ∧
        RunHolds config start budget startEpoch after.state :=
  fun count _ holds within signers pqEarly pqRun draws sized limit indices izarInputs =>
  advanceSlotsAcross_of_step
    (Holds := fun f => RunHolds config start budget startEpoch f.state)
    (Ahead := fun f =>
      ((getCurrentEpoch f.state).toNat < startEpoch + 2 →
        (f.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot f.state = .ok cached → f.fork < .pq → SignersWithinActive cached) ∧
      ((f.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot f.state = .ok cached → EpochDrawsEnd config checks cached) ∧
      (∀ advanced, advanceSlot config checks f.state = .ok advanced →
        ∀ upgrading, UpgradesPass config checks ⟨f.fork, advanced⟩ upgrading →
          upgradeDue config upgrading = true → upgrading.fork ≠ .hegota →
            upgrading.fork ≠ .izar →
            UpgradeDrawsEnd upgrading) ∧
      (.glamsterdam ≤ f.fork → Serialization.Ssz.SszType.Sized f.state) ∧
      IzarUpgradeIndicesAt config checks f ∧ IzarUpgradeInputsAt config checks f ∧
      ((getCurrentEpoch f.state).toNat < startEpoch + 2 →
        (f.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot f.state = .ok cached → ∀ pq : .pq ≤ f.fork,
          PqEpochOpenAt config checks start BlockStep.zero budget epochs cached pq) ∧
      ((f.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 → .pq ≤ f.fork →
        PqRunConditions preset config start budget epochs))
    (fun {forked} holds stepWithin ahead stepLimit => by
      obtain ⟨stepSigners, stepDraws, stepUpgradeDraws, stepSized, stepIndices, stepInputs,
        stepEarly, stepRun⟩ := ahead
      obtain ⟨next, nextOk⟩ := RunHolds.advanceSlotAcross_exists_ok_pq conditions fits holds
        stepSized stepWithin stepSigners stepEarly stepRun consolidation stepDraws
        stepUpgradeDraws stepIndices stepInputs stepLimit
      exact ⟨next, nextOk, RunHolds.of_advanceSlotAcross_pq conditions fits holds stepWithin
        stepSigners stepEarly stepRun delays consolidation (stepIndices.order nextOk) nextOk⟩)
    count holds within (fun steps below reached reachedOk =>
      ⟨signers steps below reached reachedOk, (draws steps below reached reachedOk).1,
        (draws steps below reached reachedOk).2, sized steps below reached reachedOk,
        indices steps below reached reachedOk, izarInputs steps below reached reachedOk,
        pqEarly steps below reached reachedOk, pqRun steps below reached reachedOk⟩) limit

/-! ## The run -/

/-- A run of slots from a bounded state succeeds and keeps the facts of the run, across PQ ends.

In its first two epochs a PQ epoch end meets its open inputs (`PqEarlyEpochsOpen`).

From the third epoch no one has signed, so `PqRunConditions` replaces the open inputs there.
-/
theorem advanceSlotsAcross_exists_ok_of_run_pq
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {budget epochs lastEpoch count : Nat}
    {forked : ForkedBeaconState preset}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (fits : (getCurrentEpoch forked.state).toNat + epochs ≤ lastEpoch)
    (holds : RunHolds config start budget (getCurrentEpoch forked.state).toNat forked.state)
    (within : (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤
      (getCurrentEpoch forked.state).toNat + epochs)
    (signers : SignersEarlyBeforePq config checks forked count)
    (pqEarly : PqEarlyEpochsOpen config checks start budget epochs forked count)
    -- Each epoch end from PQ that the run reaches reads the run's arithmetic at Izar's cap.
    (pqRun : ∀ steps < count, ∀ reached,
      advanceSlotsAcross config checks steps forked = .ok reached →
      (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 → .pq ≤ reached.fork →
      PqRunConditions preset config start budget epochs)
    -- An upgrade to PQ needs a positive unregistered delay, at least the withdrawal delay.
    (delays : config.UpgradeDelayFits)
    -- From PQ, the consolidation charge of an epoch fits one step of the exit ceiling.
    (consolidation : epochConsolidationChargeAt preset config budget ≤ start.exitStep preset budget)
    (draws : DrawsEnd config checks forked count) (sized : StatesSized config checks forked count)
    (limit : EpochLimitBeforeAltair forked count)
    -- At a due upgrade from Heze, each stored index names an entry.
    --
    -- At that upgrade the preset also meets three bounds (`IzarUpgradeIndices`).
    (indices : IzarUpgradeIndices config checks forked count)
    -- At each due upgrade from Heze, enough validators are registered and the draws end.
    (izarInputs : IzarUpgradeInputs config checks forked count) :
    ∃ after, advanceSlotsAcross config checks count forked = .ok after ∧
      RunHolds config start budget (getCurrentEpoch forked.state).toNat after.state :=
  advanceSlotsAcross_run conditions fits delays consolidation count holds within signers pqEarly
    pqRun draws sized limit indices izarInputs

/-- A run of slots from a bounded state succeeds and keeps the facts of the run. -/
theorem advanceSlotsAcross_exists_ok_of_run
    -- The states have lawful SSZ types, and three buffers of the preset have a positive length.
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    -- The bounds at the start, a budget, a count of epochs, an epoch and a count of slots.
    {start : RunStart} {budget epochs lastEpoch count : Nat}
    -- The state the run starts from.
    {forked : ForkedBeaconState preset}
    -- The conditions of the run hold for that many epochs, up to the last epoch.
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    -- The last epoch is at least that many epochs past the epoch of the state.
    (fits : (getCurrentEpoch forked.state).toNat + epochs ≤ lastEpoch)
    -- The state keeps the facts of a run that starts at its own epoch.
    (holds : RunHolds config start budget (getCurrentEpoch forked.state).toNat forked.state)
    -- The last slot of the run is at most that many epochs past the epoch of the state.
    (within : (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤
      (getCurrentEpoch forked.state).toNat + epochs)
    -- In its first two epochs, the signers hold at most the active balance.
    (signers : SignersEarly config checks forked count)
    -- An upgrade to PQ needs a positive unregistered delay, at least the withdrawal delay.
    (delays : config.UpgradeDelayFits)
    -- From PQ, the consolidation charge of an epoch fits one step of the exit ceiling.
    (consolidation : epochConsolidationChargeAt preset config budget ≤ start.exitStep preset budget)
    -- The draws of the run end, at each state they read.
    (draws : DrawsEnd config checks forked count)
    -- Each state from Gloas that the run reaches before its end is sized.
    (sized : StatesSized config checks forked count)
    -- Before Altair, the run ends within the epoch limit.
    (limit : EpochLimitBeforeAltair forked count)
    -- At a due upgrade from Heze, each stored index names an entry.
    --
    -- It also asks three things of the preset, which mainnet and minimal prove:
    --
    -- - Electra's cap is at most Izar's;
    -- - Izar's cap is below `2^63`;
    -- - an epoch has at most as many slots as an orbit has members.
    (indices : IzarUpgradeIndices config checks forked count)
    -- At each due upgrade from Heze, enough validators are registered and the draws end.
    (izarInputs : IzarUpgradeInputs config checks forked count)
    (beforePq : EpochsBeforePq config checks forked count) :
    -- The run succeeds, and its last state keeps the facts of the run.
    ∃ after, advanceSlotsAcross config checks count forked = .ok after ∧
      RunHolds config start budget (getCurrentEpoch forked.state).toNat after.state :=
  advanceSlotsAcross_exists_ok_of_run_pq conditions fits holds within signers.beforePq
    (fun steps below reached reachedOk _ boundary _ _ pq =>
      absurd pq (Nat.not_le_of_lt (beforePq steps below reached reachedOk boundary)))
    (fun steps below reached reachedOk boundary pq =>
      absurd pq (Nat.not_le_of_lt (beforePq steps below reached reachedOk boundary)))
    delays consolidation draws sized limit indices izarInputs

/-- Every slot advance within the horizon succeeds from a bounded state, across PQ epoch ends.

In the first two epochs a PQ epoch end meets its open inputs (`PqEarlyEpochsOpen`).

Each PQ epoch end reads the run's arithmetic at Izar's cap (`PqRunConditions`), once one is reached.

The state that the advance returns keeps the facts of the run. -/
theorem processSlotsAcross_exists_ok_of_run_pq
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {budget epochs lastEpoch : Nat}
    {forked : ForkedBeaconState preset} {slot : Slot}
    -- The conditions hold for some number of epochs, which is within the horizon of the scores.
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    -- Their last epoch is at least that number of epochs past the epoch of the state.
    (fits : (getCurrentEpoch forked.state).toNat + epochs ≤ lastEpoch)
    -- The state keeps the facts of a run that starts at its own epoch.
    (holds : RunHolds config start budget (getCurrentEpoch forked.state).toNat forked.state)
    (later : forked.state.slot < slot)
    -- The later slot is in an epoch at most that number of epochs past the epoch of the state.
    (within : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
      (getCurrentEpoch forked.state).toNat + epochs)
    -- Before PQ, in its first two epochs, the signers hold at most the active balance.
    (signers : SignersEarlyBeforePq config checks forked (slot.toNat - forked.state.slot.toNat))
    -- From PQ, in its first two epochs, each epoch end meets its open inputs.
    (pqEarly : PqEarlyEpochsOpen config checks start budget epochs forked
      (slot.toNat - forked.state.slot.toNat))
    -- Each epoch end from PQ that the run reaches reads the run's arithmetic at Izar's cap.
    (pqRun : ∀ steps < slot.toNat - forked.state.slot.toNat, ∀ reached,
      advanceSlotsAcross config checks steps forked = .ok reached →
      (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 → .pq ≤ reached.fork →
      PqRunConditions preset config start budget epochs)
    -- An upgrade to PQ needs a positive unregistered delay, at least the withdrawal delay.
    (delays : config.UpgradeDelayFits)
    -- From PQ, the consolidation charge of an epoch fits one step of the exit ceiling.
    (consolidation : epochConsolidationChargeAt preset config budget ≤ start.exitStep preset budget)
    -- The draws end.
    (draws : DrawsEnd config checks forked (slot.toNat - forked.state.slot.toNat))
    -- The states it reaches are sized.
    (sized : StatesSized config checks forked (slot.toNat - forked.state.slot.toNat))
    -- Before Altair, the run ends within the epoch limit.
    (limit : EpochLimitBeforeAltair forked (slot.toNat - forked.state.slot.toNat))
    -- At a due upgrade from Heze, each stored index names an entry.
    --
    -- It also asks three things of the preset, which mainnet and minimal prove:
    --
    -- - Electra's cap is at most Izar's;
    -- - Izar's cap is below `2^63`;
    -- - an epoch has at most as many slots as an orbit has members.
    (indices : IzarUpgradeIndices config checks forked (slot.toNat - forked.state.slot.toNat))
    -- At each due upgrade from Heze, enough validators are registered and the draws end.
    (izarInputs : IzarUpgradeInputs config checks forked (slot.toNat - forked.state.slot.toNat)) :
    ∃ after, processSlotsAcross config checks forked slot = .ok after ∧
      RunHolds config start budget (getCurrentEpoch forked.state).toNat after.state := by
  have ahead := UInt64.lt_iff_toNat_lt.mp later
  obtain ⟨after, afterOk, afterHolds⟩ := advanceSlotsAcross_exists_ok_of_run_pq conditions fits
    holds (by rwa [Nat.add_sub_cancel' ahead.le]) signers pqEarly pqRun delays consolidation draws
    sized limit indices izarInputs
  exact ⟨after, processSlotsAcross_ok_iff.mpr ⟨later, afterOk⟩, afterHolds⟩

/-- Every slot advance within the horizon succeeds from a bounded state. -/
theorem processSlotsAcross_exists_ok_of_run
    -- The states have lawful SSZ types, and three buffers of the preset have a positive length.
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    -- The bounds at the start, a budget, a count of epochs and an epoch.
    {start : RunStart} {budget epochs lastEpoch : Nat}
    -- The state the advance starts from, and the target slot.
    {forked : ForkedBeaconState preset} {slot : Slot}
    -- The conditions hold for some number of epochs, which is within the horizon of the scores.
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    -- Their last epoch is at least that number of epochs past the epoch of the state.
    (fits : (getCurrentEpoch forked.state).toNat + epochs ≤ lastEpoch)
    -- The state keeps the facts of a run that starts at its own epoch.
    (holds : RunHolds config start budget (getCurrentEpoch forked.state).toNat forked.state)
    -- The target slot is after the slot of the state.
    (later : forked.state.slot < slot)
    -- The later slot is in an epoch at most that number of epochs past the epoch of the state.
    (within : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
      (getCurrentEpoch forked.state).toNat + epochs)
    -- In its first two epochs, the signers hold at most the active balance.
    (signers : SignersEarly config checks forked (slot.toNat - forked.state.slot.toNat))
    -- An upgrade to PQ needs a positive unregistered delay, at least the withdrawal delay.
    (delays : config.UpgradeDelayFits)
    -- From PQ, the consolidation charge of an epoch fits one step of the exit ceiling.
    (consolidation : epochConsolidationChargeAt preset config budget ≤ start.exitStep preset budget)
    -- The draws end.
    (draws : DrawsEnd config checks forked (slot.toNat - forked.state.slot.toNat))
    -- The states it reaches are sized.
    (sized : StatesSized config checks forked (slot.toNat - forked.state.slot.toNat))
    -- Before Altair, the run ends within the epoch limit.
    (limit : EpochLimitBeforeAltair forked (slot.toNat - forked.state.slot.toNat))
    -- At a due upgrade from Heze, each stored index names an entry.
    --
    -- It also asks three things of the preset, which mainnet and minimal prove:
    --
    -- - Electra's cap is at most Izar's;
    -- - Izar's cap is below `2^63`;
    -- - an epoch has at most as many slots as an orbit has members.
    (indices : IzarUpgradeIndices config checks forked (slot.toNat - forked.state.slot.toNat))
    -- At each due upgrade from Heze, enough validators are registered and the draws end.
    (izarInputs : IzarUpgradeInputs config checks forked (slot.toNat - forked.state.slot.toNat))
    (beforePq : EpochsBeforePq config checks forked (slot.toNat - forked.state.slot.toNat)) :
    -- The advance succeeds, and the state it returns keeps the facts of the run.
    ∃ after, processSlotsAcross config checks forked slot = .ok after ∧
      RunHolds config start budget (getCurrentEpoch forked.state).toNat after.state := by
  have ahead := UInt64.lt_iff_toNat_lt.mp later
  obtain ⟨after, afterOk, afterHolds⟩ := advanceSlotsAcross_exists_ok_of_run conditions fits
    holds (by rwa [Nat.add_sub_cancel' ahead.le]) signers delays consolidation draws sized limit
    indices izarInputs beforePq
  exact ⟨after, processSlotsAcross_ok_iff.mpr ⟨later, afterOk⟩, afterHolds⟩

/-- On mainnet, every slot advance within `2.25 * 10^6` epochs succeeds from a bounded state. -/
theorem processSlotsAcross_exists_ok_mainnet
    -- The state the advance starts from.
    {forked : ForkedBeaconState Preset.mainnet}
    -- The epoch of the state is at most `2^40`, and a target slot.
    {slot : Slot} (early : (getCurrentEpoch forked.state).toNat ≤ 2 ^ 40)
    -- The state keeps the facts of a run from its epoch, mainnet bounds, budget 2^57 Gwei.
    (holds : RunHolds Config.mainnet (RunStart.mainnet (getCurrentEpoch forked.state).toNat)
      (2 ^ 57) (getCurrentEpoch forked.state).toNat forked.state)
    -- The target slot is after the slot of the state.
    (later : forked.state.slot < slot)
    -- The target slot is at most `2.25 * 10^6` epochs, about 27 years, past the state.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      (getCurrentEpoch forked.state).toNat + 2250000)
    -- In the first two epochs, the signers hold at most the active balance.
    (signers : SignersEarly Config.mainnet checks forked (slot.toNat - forked.state.slot.toNat))
    -- Each draw ends; unlike the draws at the cap, this survives the empty-slot leak from Electra.
    (draws : DrawsEnd Config.mainnet checks forked (slot.toNat - forked.state.slot.toNat))
    -- The states the advance reaches are sized.
    (sized : StatesSized Config.mainnet checks forked (slot.toNat - forked.state.slot.toNat))
    -- Before Altair, the advance ends within the epoch limit.
    (limit : EpochLimitBeforeAltair forked (slot.toNat - forked.state.slot.toNat))
    (beforePq : EpochsBeforePq Config.mainnet checks forked
      (slot.toNat - forked.state.slot.toNat)) :
    -- The advance succeeds, and the state it returns keeps the facts of the run.
    ∃ after, processSlotsAcross Config.mainnet checks forked slot = .ok after ∧
      RunHolds Config.mainnet (RunStart.mainnet (getCurrentEpoch forked.state).toNat) (2 ^ 57)
        (getCurrentEpoch forked.state).toNat after.state :=
  -- The bounds alone hold for that many epochs.
  processSlotsAcross_exists_ok_of_run (runConditions_mainnet early) (Nat.le_refl _) holds later
    within signers Config.upgradeDelayFits_mainnet
    (consolidationFits_mainnet _) draws sized limit (IzarUpgradeIndices.mainnet checks forked _)
    (IzarUpgradeInputs.mainnet checks forked _)
    beforePq

/-- The conditions of a run hold for fewer epochs, with a last epoch that moves back as far. -/
private theorem RunConditions.shorten {start : RunStart} {budget epochs lastEpoch fewer last : Nat}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (le : fewer ≤ epochs) (lastLe : last ≤ lastEpoch) (first : last - fewer = lastEpoch - epochs) :
    RunConditions preset config start budget fewer last := by
  have issued := Nat.mul_le_mul_right (preset.epochIssuanceBeforeAltair budget) le
  have stepped := Nat.mul_le_mul_right (start.exitStep preset budget) le
  have churned := Nat.mul_le_mul_right (depositChurnBound config) (Nat.add_le_add_right le 1)
  have ceilingLe : start.ceilingAt preset budget fewer ≤ start.ceilingAt preset budget epochs := by
    unfold RunStart.ceilingAt
    omega
  exact { conditions with
    supplyRatio := (Nat.mul_le_mul_right _ (by omega)).trans conditions.supplyRatio
    supplyRoom := by have := conditions.supplyRoom; omega
    horizon := fun f early => le.trans (conditions.horizon f early)
    firstStart := by rw [first]; exact conditions.firstStart
    exitRoom := by have := conditions.exitRoom; omega
    depositRoom := by have := conditions.depositRoom; omega
    history := by have := conditions.history; omega
    slotRoom := Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
      conditions.slotRoom
    epochRoom := by have := conditions.epochRoom; omega
    pqDelayRoom := by have := conditions.pqDelayRoom; omega
    headroomRoom := by have := conditions.headroomRoom; omega }

/-- On mainnet, the arithmetic of a quiet PQ epoch end holds for 562949 epochs at Izar's cap.

The run starts with the mainnet bounds and a budget of `2^57` Gwei. -/
theorem pqRunConditions_mainnet (startEpoch : Nat) :
    PqRunConditions Preset.mainnet Config.mainnet (RunStart.mainnet startEpoch) (2 ^ 57) 562949 := by
  -- The horizon of zero scores at 8192 ETH is 562949 epochs.
  --
  -- The load `2^22` over 1024 seats gives an orbit scale of 4096.
  --
  -- The weighted base reward at the cap is 431075999744 Gwei.
  --
  -- The supply room is 110525736131861504 Gwei, below `2^63`.
  --
  -- The moved room is 12297854087473034410 Gwei, below `2^64`.
  have root : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have budgetRoot : (2 ^ 57 : Nat).sqrt = 379625062 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have scale : (RunStart.mainnet startEpoch).orbitScale Config.mainnet = 4096 := by
    simp only [RunStart.orbitScale, RunStart.mainnet]
    decide
  refine ⟨rewardsFitRoot_mainnet_izar (by dsimp only [RunStart.mainnet]; decide) (by decide),
    by dsimp only [RunStart.mainnet]; decide, ?_, ?_, ?_, by decide,
    ⟨by decide, by dsimp only [RunStart.mainnet]; decide⟩, fun _ => ⟨by decide, by decide⟩⟩
  · simp only [Preset.rewardsCeiling, Preset.baseRewardCeiling, root]
    decide
  · rw [scale]
    simp only [Preset.rewardsCeilingPq, Preset.baseRewardCeiling, Preset.budgetIncrements, root]
    exact ⟨by decide, by decide⟩
  · simp only [RunStart.mainnet, orbitIssuance, Preset.baseRewardCeiling,
      Preset.epochIssuanceBeforeAltair, root, budgetRoot]
    decide

/-- On a finite ordered mainnet-based schedule, every slot advance within 562949 epochs succeeds.

In the first two epochs of the run a PQ epoch end takes its open inputs (`PqEarlyEpochsOpen`).

The early issuance bound can exclude a large previous candidate pool even at zero slack.

No joint witness through a completed PQ epoch end is known. See the coverage limits in PQ-FORK.md. -/
theorem processSlotsAcross_exists_ok_mainnetIzar {forked : ForkedBeaconState Preset.mainnet}
    -- The configuration is mainnet with its fork epochs moved and ordered, Izar below the sentinel.
    --
    -- This does not make the fork slot reachable, and a run may end no epoch at PQ.
    --
    -- From the third epoch, `pqRunConditions_mainnet` replaces the open PQ inputs.
    (scheduled : config.ScheduledFrom Config.mainnet)
    -- The epoch of the state is at most `2^40`.
    {slot : Slot} (early : (getCurrentEpoch forked.state).toNat ≤ 2 ^ 40)
    -- The state keeps the facts of a run from its epoch, with the mainnet bounds at the start.
    --
    -- The budget of effective balances is `2^57` Gwei.
    (holds : RunHolds config (RunStart.mainnet (getCurrentEpoch forked.state).toNat)
      (2 ^ 57) (getCurrentEpoch forked.state).toNat forked.state)
    (later : forked.state.slot < slot)
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      (getCurrentEpoch forked.state).toNat + 562949)
    (signers : SignersEarlyBeforePq config checks forked (slot.toNat - forked.state.slot.toNat))
    (pqEarly : PqEarlyEpochsOpen config checks (RunStart.mainnet (getCurrentEpoch forked.state).toNat)
      (2 ^ 57) 562949 forked (slot.toNat - forked.state.slot.toNat))
    (draws : DrawsEnd config checks forked (slot.toNat - forked.state.slot.toNat))
    (sized : StatesSized config checks forked (slot.toNat - forked.state.slot.toNat))
    (limit : EpochLimitBeforeAltair forked (slot.toNat - forked.state.slot.toNat))
    -- The due Izar upgrade takes its indices and inputs as hypotheses.
    (indices : IzarUpgradeIndices config checks forked (slot.toNat - forked.state.slot.toNat))
    (izarInputs : IzarUpgradeInputs config checks forked (slot.toNat - forked.state.slot.toNat)) :
    ∃ after, processSlotsAcross config checks forked slot = .ok after ∧
      RunHolds config (RunStart.mainnet (getCurrentEpoch forked.state).toNat) (2 ^ 57)
        (getCurrentEpoch forked.state).toNat after.state := by
  -- The member keeps every field of mainnet that the run reads; only its fork epochs differ.
  --
  -- So each mainnet fact holds for it, rebuilt at the member.
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := scheduled.eq
  have base := (runConditions_mainnet early).shorten (fewer := 562949)
    (last := (getCurrentEpoch forked.state).toNat + 562949) (by decide) (by omega) (by omega)
  have pqBase := pqRunConditions_mainnet (getCurrentEpoch forked.state).toNat
  have divisors := Config.divisorsPositive_mainnet
  have delays := Config.upgradeDelayFits_mainnet
  exact processSlotsAcross_exists_ok_of_run_pq
    { base with
      configPositive := ⟨divisors.1, divisors.2, divisors.3, divisors.4⟩
      fit := fun f before => { base.fit f before with } }
    (Nat.le_refl _) holds later within signers pqEarly
    (fun _ _ _ _ _ _ => { pqBase with fit := { pqBase.fit with } }) ⟨delays.1, delays.2⟩
    (consolidationFits_mainnet _) draws sized limit indices izarInputs

/-! ## Runs with an early orbit reserve

The `…Reserved` forms cover runs of empty slots only, not chains with blocks.

In the first two epochs of a run a PQ epoch end can pay the orbit for the flags set before it.

They give each such end the orbit allowance `R` of `RunStart.earlyOrbitReserve`.

It is the root bound of the orbit at the run's orbit scale and zero slack.

The supply budget of the run rises once by `4R`, a budget and not actual issuance.

For a zero early allowance and the original invariant, use the forms without the suffix.
-/

/-- The step of an early epoch of a run of empty slots: an orbit allowance `r`, and nothing else. -/
def BlockStep.earlyOrbit (r : Nat) : BlockStep := { BlockStep.zero with epochOrbit := r }

/-- The orbit allowance of an early PQ epoch end of a run.

It is the root bound of the orbit (`orbitIssuanceRootSlack`) at the run's scale and zero slack.

It reads the load of the start, not its supply or its scores. -/
def RunStart.earlyOrbitReserve (preset : Preset) (config : Config) (start : RunStart)
    (budget : Nat) : Nat :=
  orbitIssuanceRootSlack preset (start.orbitScale config) budget 0 1

/-- The start of a run with its supply budget raised once by four early orbit allowances. -/
def RunStart.reserved (start : RunStart) (r : Nat) : RunStart :=
  { start with supply := start.supply + 4 * r }

/-- With no block, the early step raises only the supply, by its allowance for each epoch. -/
private theorem RunStart.afterChain_earlyOrbit (start : RunStart) (r elapsed : Nat) :
    start.afterChain (BlockStep.earlyOrbit r) 0 elapsed =
      { start with supply := start.supply + (elapsed + 1) * r } := by
  cases start
  simp [RunStart.afterChain, RunStart.afterBlocks, BlockStep.earlyOrbit, BlockStep.zero]

/-- The top of a chain of the early step raises only the supply, by its allowance per epoch. -/
private theorem RunStart.chainTop_earlyOrbit (start : RunStart) (r epochs : Nat) :
    start.chainTop preset (BlockStep.earlyOrbit r) epochs =
      { start with supply := start.supply + (epochs + 2) * r } := by
  cases start
  simp [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks,
    BlockStep.earlyOrbit, BlockStep.zero]

/-- A run with a smaller supply at the start meets the same conditions. -/
private theorem RunConditions.lowerSupply {start : RunStart} {budget epochs lastEpoch supply : Nat}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (le : supply ≤ start.supply) :
    RunConditions preset config { start with supply := supply } budget epochs lastEpoch :=
  { conditions with
    supplyRatio := (Nat.mul_le_mul_right _ (Nat.add_le_add_right le _)).trans conditions.supplyRatio
    supplyRoom := by have := conditions.supplyRoom; dsimp only; omega }

/-- The first `min epochs 2` epochs of a reserved run are a chain of the early step.

Its top raises the supply by at most `4r`, which the reserved start already counts. -/
private theorem RunConditions.earlySegment {start : RunStart} {r budget epochs lastEpoch : Nat}
    (conditions : RunConditions preset config (start.reserved r) budget epochs lastEpoch)
    (le : epochs ≤ lastEpoch)
    (consolidation :
      epochConsolidationChargeAt preset config budget ≤ start.exitStep preset budget) :
    ChainConditions preset config start (BlockStep.earlyOrbit r) budget (min epochs 2)
      (lastEpoch - epochs + min epochs 2) := by
  refine ⟨?_, ?_, consolidation⟩
  · rw [RunStart.chainTop_earlyOrbit]
    have short := conditions.shorten (fewer := min epochs 2)
      (last := lastEpoch - epochs + min epochs 2) (Nat.min_le_left _ _) (by omega) (by omega)
    have raised := Nat.mul_le_mul_right r (show min epochs 2 + 2 ≤ 4 by omega)
    exact short.lowerSupply (supply := start.supply + (min epochs 2 + 2) * r)
      (by simp only [RunStart.reserved]; omega)
  · have first := conditions.firstStart
    simp only [RunStart.reserved] at first
    omega

/-- A run's facts hold at the start raised by four allowances. -/
private theorem RunHolds.toReserved {start : RunStart} {budget startEpoch : Nat} {fork : Fork}
    {state : BeaconState preset fork} (holds : RunHolds config start budget startEpoch state)
    (r : Nat) : RunHolds config (start.reserved r) budget startEpoch state :=
  { holds with
    bounded := (holds.bounded.raiseSupply (supply := start.supply + 4 * r)
      (Nat.le_add_right _ _)) }

/-- A state of the early chain, at most three epochs past the start, is in the reserved run.

The early chain raises the supply by its allowance once per epoch so far and once more.

That is at most four allowances. -/
private theorem RunHolds.of_chainHoldsEarly {start : RunStart} {r budget startEpoch : Nat}
    {fork : Fork} {state : BeaconState preset fork}
    (holds : ChainHolds config start (BlockStep.earlyOrbit r) budget startEpoch 0 state)
    (soon : (getCurrentEpoch state).toNat ≤ startEpoch + 3)
    (quietCurrent : startEpoch < (getCurrentEpoch state).toNat → QuietCurrent state)
    (quiet : startEpoch + 2 ≤ (getCurrentEpoch state).toNat → Quiet state) :
    RunHolds config (start.reserved r) budget startEpoch state := by
  have bounded := holds.bounded
  rw [RunStart.afterChain_earlyOrbit] at bounded
  have counted := Nat.mul_le_mul_right r
    (show (getCurrentEpoch state).toNat - startEpoch + 1 ≤ 4 by omega)
  have raised := bounded.raiseSupply (supply := start.supply + 4 * r) (by dsimp only; omega)
  exact ⟨holds.started, holds.invariant, holds.shaped, holds.wellFormed, holds.resolved,
    holds.early, holds.voted, raised, quietCurrent, quiet, holds.exiting, holds.queued,
    holds.flagged, holds.registrations, holds.sets, holds.orbitSizes,
    holds.ring, holds.scheduled⟩

/-- The next slot is in the current epoch or the next one. -/
private theorem nextSlotEpoch_le (state : BeaconState preset fork) :
    (state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ (getCurrentEpoch state).toNat + 1 := by
  rw [getCurrentEpoch_toNat, Nat.succ_div]
  split <;> omega

/-- After the last slot of an epoch, the next slot is in the next epoch. -/
private theorem nextSlotEpoch_of_boundary {state : BeaconState preset fork}
    (boundary : (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0) :
    (state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat = (getCurrentEpoch state).toNat + 1 := by
  rw [getCurrentEpoch_toNat, Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero boundary)]

/-- One slot moves the state to the epoch of the next slot. -/
private theorem advanceSlotAcross_epoch {forked next : ForkedBeaconState preset}
    (computed : advanceSlotAcross config checks forked = .ok next) :
    (getCurrentEpoch next.state).toNat =
      (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  have epochEq : getCurrentEpoch next.state = getCurrentEpoch advanced := by
    unfold getCurrentEpoch
    rw [processUpgrades_slot upgraded]
  rw [epochEq, getCurrentEpoch_toNat, advanceSlot_slot advancedOk]

/-- From PQ, in the first two epochs of a run of empty slots, each epoch end meets its open inputs.

They are read at the early step, whose orbit allowance is `RunStart.earlyOrbitReserve`.

They read a chain of `min epochs 2` epochs.

The epochs count from the first epoch of the run. -/
def PqEarlyEpochsOpenReserved (config : Config) (checks : SignatureChecks) (start : RunStart)
    (budget epochs : Nat) (forked : ForkedBeaconState preset) (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    (getCurrentEpoch reached.state).toNat < (getCurrentEpoch forked.state).toNat + 2 →
    (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
    ∀ cached, processSlot reached.state = .ok cached → ∀ pq : .pq ≤ reached.fork,
      PqEpochOpenAt config checks start
        (BlockStep.earlyOrbit (start.earlyOrbitReserve preset config budget))
        budget (min epochs 2) cached pq

/-- One slot of a run of empty slots succeeds, with the early orbit reserve.

It covers runs of empty slots only, not chains with blocks.

It gives existence only.

For a zero early allowance and the original invariant, use the form without the suffix.

The run's supply budget rises once by `4R` (`RunStart.reserved`), a budget and not actual issuance.

In the first `min epochs 2` epochs the state also keeps the facts of the early chain (`early`).

Their epoch ends take their open inputs at the early step.

After them, the run's quiet route reads the reserved start. -/
theorem RunHolds.advanceSlotAcross_exists_ok_pqReserved
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {budget epochs lastEpoch startEpoch : Nat}
    {forked : ForkedBeaconState preset}
    (conditions : RunConditions preset config
      (start.reserved (start.earlyOrbitReserve preset config budget)) budget epochs lastEpoch)
    -- The run ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    (holds : RunHolds config (start.reserved (start.earlyOrbitReserve preset config budget))
      budget startEpoch forked.state)
    -- In the first `min epochs 2` epochs, the state keeps the facts of the early chain.
    (early : (getCurrentEpoch forked.state).toNat < startEpoch + min epochs 2 →
      ChainHolds config start (BlockStep.earlyOrbit (start.earlyOrbitReserve preset config budget))
        budget startEpoch 0 forked.state)
    -- From Gloas, the state is sized, so that the slot can take its root.
    (sized : .glamsterdam ≤ forked.fork → Serialization.Ssz.SszType.Sized forked.state)
    -- The epoch of the next slot is at most the first epoch of the run plus the number of epochs.
    (within : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- Before PQ, in the first two epochs of the run, the signers hold at most the active balance.
    (signers : (getCurrentEpoch forked.state).toNat < startEpoch + 2 →
      (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → forked.fork < .pq →
        SignersWithinActive cached)
    -- From PQ, in the first two epochs of the run, an epoch end meets its inputs at the early step.
    (pqEarly : (getCurrentEpoch forked.state).toNat < startEpoch + 2 →
      (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → ∀ pq : .pq ≤ forked.fork,
        PqEpochOpenAt config checks start
          (BlockStep.earlyOrbit (start.earlyOrbitReserve preset config budget)) budget
          (min epochs 2) cached pq)
    -- From PQ, an epoch it ends reads the run's arithmetic at Izar's cap, at the reserved start.
    (pqRun : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      .pq ≤ forked.fork → PqRunConditions preset config
        (start.reserved (start.earlyOrbitReserve preset config budget)) budget epochs)
    -- From PQ, the consolidation charge of an epoch fits one step of the exit ceiling.
    (consolidation : epochConsolidationChargeAt preset config budget ≤ start.exitStep preset budget)
    -- At the end of an epoch, the draws of the epoch transition end.
    (draws : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → EpochDrawsEnd config checks cached)
    -- The draws of the upgrades due at the next slot end, except the upgrades to Izar and to PQ.
    (upgradeDraws : ∀ advanced, advanceSlot config checks forked.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨forked.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → upgrading.fork ≠ .hegota →
          upgrading.fork ≠ .izar →
          UpgradeDrawsEnd upgrading)
    -- At a due upgrade from Heze, each stored index names an entry (`IzarUpgradeIndicesAt`).
    (indices : IzarUpgradeIndicesAt config checks forked)
    -- At a due upgrade from Heze, enough validators are registered and the draws end.
    (izarInputs : IzarUpgradeInputsAt config checks forked)
    -- Before Altair, the epoch is within the limit before Altair.
    (limit : forked.fork < .altair →
      (getCurrentEpoch forked.state).toNat ≤ preset.epochLimitBeforeAltair) :
    ∃ next, advanceSlotAcross config checks forked = .ok next := by
  have nextLe := nextSlotEpoch_le forked.state
  by_cases segment : (getCurrentEpoch forked.state).toNat < startEpoch + min epochs 2
  · -- In the early chain, an epoch end takes its open inputs at the early step.
    exact ChainHolds.advanceSlotAcross_exists_ok_quiet
      (conditions.earlySegment (by omega) consolidation) (by omega) (early segment) sized
      (by omega) (holds.signersOrStake signers)
      (fun boundary cached cachedOk pq =>
        .inl (pqEarly (by omega) boundary cached cachedOk pq))
      (holds.izarAligned pqRun) draws upgradeDraws indices izarInputs limit
  · -- After it, an early epoch end would need a slot past the run (h < 2), or there is none.
    exact RunHolds.advanceSlotAcross_exists_ok_pq conditions fits holds sized within signers
      (fun first boundary _ _ _ => absurd (nextSlotEpoch_of_boundary boundary) (by omega))
      pqRun consolidation draws upgradeDraws indices izarInputs limit

/-- One slot of a run of empty slots keeps its facts, with the early orbit reserve.

It covers runs of empty slots only, not chains with blocks.

For a zero early allowance and the original invariant, use `RunHolds.of_advanceSlotAcross_pq`.

It concludes the facts of the run only at the reserved start, whose supply budget is `4R` higher.

That is a budget, not actual issuance, and it does not give the facts at the original start.

Its input is the facts of the run at the reserved start (`holds`).

In the first `min epochs 2` epochs it also takes the early chain at the original start (`early`).

It returns that early chain for the next state while the next state is still inside those epochs.

Each next state is raised from them again, so iterating it reserves only once. -/
theorem RunHolds.of_advanceSlotAcross_pqReserved {start : RunStart}
    {budget epochs lastEpoch startEpoch : Nat} {forked next : ForkedBeaconState preset}
    (conditions : RunConditions preset config
      (start.reserved (start.earlyOrbitReserve preset config budget)) budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch)
    (holds : RunHolds config (start.reserved (start.earlyOrbitReserve preset config budget))
      budget startEpoch forked.state)
    (early : (getCurrentEpoch forked.state).toNat < startEpoch + min epochs 2 →
      ChainHolds config start (BlockStep.earlyOrbit (start.earlyOrbitReserve preset config budget))
        budget startEpoch 0 forked.state)
    (within : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    (signers : (getCurrentEpoch forked.state).toNat < startEpoch + 2 →
      (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → forked.fork < .pq →
        SignersWithinActive cached)
    (pqEarly : (getCurrentEpoch forked.state).toNat < startEpoch + 2 →
      (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → ∀ pq : .pq ≤ forked.fork,
        PqEpochOpenAt config checks start
          (BlockStep.earlyOrbit (start.earlyOrbitReserve preset config budget)) budget
          (min epochs 2) cached pq)
    (pqRun : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      .pq ≤ forked.fork → PqRunConditions preset config
        (start.reserved (start.earlyOrbitReserve preset config budget)) budget epochs)
    -- An upgrade to PQ needs a positive unregistered delay, at least the withdrawal delay.
    (delays : config.UpgradeDelayFits)
    -- From PQ, the consolidation charge of an epoch fits one step of the exit ceiling.
    (consolidation : epochConsolidationChargeAt preset config budget ≤ start.exitStep preset budget)
    -- An upgrade to Izar needs Electra's largest effective balance to be at most Izar's.
    (order : forked.fork < .izar → .izar ≤ next.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (computed : advanceSlotAcross config checks forked = .ok next) :
    RunHolds config (start.reserved (start.earlyOrbitReserve preset config budget)) budget
        startEpoch next.state ∧
      ((getCurrentEpoch next.state).toNat < startEpoch + min epochs 2 →
        ChainHolds config start
          (BlockStep.earlyOrbit (start.earlyOrbitReserve preset config budget))
          budget startEpoch 0 next.state) := by
  have nextLe := nextSlotEpoch_le forked.state
  have nextEpoch := advanceSlotAcross_epoch computed
  have epochNat := getCurrentEpoch_toNat forked.state
  have epochLe := Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat)
    (Nat.le_add_right forked.state.slot.toNat 1)
  by_cases segment : (getCurrentEpoch forked.state).toNat < startEpoch + min epochs 2
  · -- The early chain carries the slot, with the supply input of each epoch end it takes.
    have nextEarly := ChainHolds.of_advanceSlotAcross_quiet
      (conditions.earlySegment (by omega) consolidation) (by omega) (early segment) (by omega)
      (holds.signersOrStake signers)
      (fun boundary cached cachedOk pq =>
        .inr (pqEarly (by omega) boundary cached cachedOk pq).supplyOpen)
      (holds.izarAligned pqRun) (fun _ => delays) order computed
    obtain ⟨quietCurrent, quiet⟩ := holds.quiet_of_advanceSlotAcross computed
    -- The next state's reserved facts come from the early chain, not from this state's reserve.
    exact ⟨RunHolds.of_chainHoldsEarly nextEarly (by omega) quietCurrent quiet,
      fun _ => nextEarly⟩
  · -- After the early chain, the run's route at the reserved start carries the slot.
    refine ⟨RunHolds.of_advanceSlotAcross_pq conditions fits holds within signers
      (fun first boundary _ _ _ => absurd (nextSlotEpoch_of_boundary boundary) (by omega))
      pqRun delays consolidation order computed, fun late => absurd late (by omega)⟩

/-- A run of slots keeps the facts of the run at the reserved start, with the early orbit reserve.

In the first `min epochs 2` epochs the states also keep the facts of the early chain. -/
private theorem advanceSlotsAcross_runReserved
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {budget epochs lastEpoch startEpoch : Nat}
    (conditions : RunConditions preset config
      (start.reserved (start.earlyOrbitReserve preset config budget)) budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch) (delays : config.UpgradeDelayFits)
    (consolidation : epochConsolidationChargeAt preset config budget ≤
      start.exitStep preset budget) :
    ∀ (count : Nat) {forked : ForkedBeaconState preset},
      (RunHolds config (start.reserved (start.earlyOrbitReserve preset config budget)) budget
          startEpoch forked.state ∧
        ((getCurrentEpoch forked.state).toNat < startEpoch + min epochs 2 →
          ChainHolds config start
            (BlockStep.earlyOrbit (start.earlyOrbitReserve preset config budget))
            budget startEpoch 0 forked.state)) →
      (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs →
      (∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
        (getCurrentEpoch reached.state).toNat < startEpoch + 2 →
        (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot reached.state = .ok cached → reached.fork < .pq →
          SignersWithinActive cached) →
      (∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
        (getCurrentEpoch reached.state).toNat < startEpoch + 2 →
        (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot reached.state = .ok cached → ∀ pq : .pq ≤ reached.fork,
          PqEpochOpenAt config checks start
            (BlockStep.earlyOrbit (start.earlyOrbitReserve preset config budget)) budget
            (min epochs 2) cached pq) →
      (∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
        (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        .pq ≤ reached.fork → PqRunConditions preset config
          (start.reserved (start.earlyOrbitReserve preset config budget)) budget epochs) →
      DrawsEnd config checks forked count → StatesSized config checks forked count →
      EpochLimitBeforeAltair forked count → IzarUpgradeIndices config checks forked count →
      IzarUpgradeInputs config checks forked count →
      ∃ after, advanceSlotsAcross config checks count forked = .ok after ∧
        RunHolds config (start.reserved (start.earlyOrbitReserve preset config budget)) budget
          startEpoch after.state ∧
        ((getCurrentEpoch after.state).toNat < startEpoch + min epochs 2 →
          ChainHolds config start
            (BlockStep.earlyOrbit (start.earlyOrbitReserve preset config budget))
            budget startEpoch 0 after.state) :=
  fun count _ holds within signers pqEarly pqRun draws sized limit indices izarInputs =>
  advanceSlotsAcross_of_step
    (Holds := fun f =>
      RunHolds config (start.reserved (start.earlyOrbitReserve preset config budget)) budget
          startEpoch f.state ∧
        ((getCurrentEpoch f.state).toNat < startEpoch + min epochs 2 →
          ChainHolds config start
            (BlockStep.earlyOrbit (start.earlyOrbitReserve preset config budget))
            budget startEpoch 0 f.state))
    (Ahead := fun f =>
      ((getCurrentEpoch f.state).toNat < startEpoch + 2 →
        (f.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot f.state = .ok cached → f.fork < .pq → SignersWithinActive cached) ∧
      ((f.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot f.state = .ok cached → EpochDrawsEnd config checks cached) ∧
      (∀ advanced, advanceSlot config checks f.state = .ok advanced →
        ∀ upgrading, UpgradesPass config checks ⟨f.fork, advanced⟩ upgrading →
          upgradeDue config upgrading = true → upgrading.fork ≠ .hegota →
            upgrading.fork ≠ .izar →
            UpgradeDrawsEnd upgrading) ∧
      (.glamsterdam ≤ f.fork → Serialization.Ssz.SszType.Sized f.state) ∧
      IzarUpgradeIndicesAt config checks f ∧ IzarUpgradeInputsAt config checks f ∧
      ((getCurrentEpoch f.state).toNat < startEpoch + 2 →
        (f.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot f.state = .ok cached → ∀ pq : .pq ≤ f.fork,
          PqEpochOpenAt config checks start
            (BlockStep.earlyOrbit (start.earlyOrbitReserve preset config budget)) budget
            (min epochs 2) cached pq) ∧
      ((f.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 → .pq ≤ f.fork →
        PqRunConditions preset config
          (start.reserved (start.earlyOrbitReserve preset config budget)) budget epochs))
    (fun {forked} holds stepWithin ahead stepLimit => by
      obtain ⟨stepSigners, stepDraws, stepUpgradeDraws, stepSized, stepIndices, stepInputs,
        stepEarly, stepRun⟩ := ahead
      obtain ⟨next, nextOk⟩ := RunHolds.advanceSlotAcross_exists_ok_pqReserved conditions fits
        holds.1 holds.2 stepSized stepWithin stepSigners stepEarly stepRun consolidation
        stepDraws stepUpgradeDraws stepIndices stepInputs stepLimit
      exact ⟨next, nextOk, RunHolds.of_advanceSlotAcross_pqReserved conditions fits holds.1
        holds.2 stepWithin stepSigners stepEarly stepRun delays consolidation
        (stepIndices.order nextOk) nextOk⟩)
    count holds within (fun steps below reached reachedOk =>
      ⟨signers steps below reached reachedOk, (draws steps below reached reachedOk).1,
        (draws steps below reached reachedOk).2, sized steps below reached reachedOk,
        indices steps below reached reachedOk, izarInputs steps below reached reachedOk,
        pqEarly steps below reached reachedOk, pqRun steps below reached reachedOk⟩) limit

/-- A run of slots succeeds across PQ epoch ends, with the early orbit reserve.

It covers runs of empty slots only, not chains with blocks.

For a zero early allowance and the original invariant, use the form without the suffix.

It concludes the facts of the run only at the reserved start, whose supply budget is `4R` higher.

That is a budget, not actual issuance, and it does not give the facts at the original start.

Only the input state keeps the facts of the run at the original start (`holds`).

The output state keeps them at the reserved start only.

In the first two epochs a PQ epoch end meets its open inputs at the early step. -/
theorem advanceSlotsAcross_exists_ok_of_run_pqReserved
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {budget epochs lastEpoch count : Nat}
    {forked : ForkedBeaconState preset}
    (conditions : RunConditions preset config
      (start.reserved (start.earlyOrbitReserve preset config budget)) budget epochs lastEpoch)
    (fits : (getCurrentEpoch forked.state).toNat + epochs ≤ lastEpoch)
    (holds : RunHolds config start budget (getCurrentEpoch forked.state).toNat forked.state)
    (within : (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤
      (getCurrentEpoch forked.state).toNat + epochs)
    (signers : SignersEarlyBeforePq config checks forked count)
    (pqEarly : PqEarlyEpochsOpenReserved config checks start budget epochs forked count)
    -- Each epoch end from PQ that the run reaches reads the run's arithmetic at Izar's cap.
    (pqRun : ∀ steps < count, ∀ reached,
      advanceSlotsAcross config checks steps forked = .ok reached →
      (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 → .pq ≤ reached.fork →
      PqRunConditions preset config
        (start.reserved (start.earlyOrbitReserve preset config budget)) budget epochs)
    -- An upgrade to PQ needs a positive unregistered delay, at least the withdrawal delay.
    (delays : config.UpgradeDelayFits)
    -- From PQ, the consolidation charge of an epoch fits one step of the exit ceiling.
    (consolidation : epochConsolidationChargeAt preset config budget ≤ start.exitStep preset budget)
    (draws : DrawsEnd config checks forked count) (sized : StatesSized config checks forked count)
    (limit : EpochLimitBeforeAltair forked count)
    -- At a due upgrade from Heze, each stored index names an entry (`IzarUpgradeIndices`).
    (indices : IzarUpgradeIndices config checks forked count)
    -- At each due upgrade from Heze, enough validators are registered and the draws end.
    (izarInputs : IzarUpgradeInputs config checks forked count) :
    ∃ after, advanceSlotsAcross config checks count forked = .ok after ∧
      RunHolds config (start.reserved (start.earlyOrbitReserve preset config budget)) budget
        (getCurrentEpoch forked.state).toNat after.state := by
  -- The start state is raised to the reserved start and enters the early chain.
  have reserved := holds.toReserved (start.earlyOrbitReserve preset config budget)
  have budgeted : effectiveBalanceSum forked.state ≤ budget :=
    reserved.bounded.effective_le conditions (by omega)
  obtain ⟨after, afterOk, afterHolds, -⟩ := advanceSlotsAcross_runReserved conditions fits delays
    consolidation count ⟨reserved, fun _ => holds.toChainHolds_step budgeted⟩ within signers
    pqEarly pqRun draws sized limit indices izarInputs
  exact ⟨after, afterOk, afterHolds⟩

/-- Every slot advance within the horizon succeeds across PQ epoch ends, with the early reserve.

It covers runs of empty slots only, not chains with blocks.

For a zero early allowance and the original invariant, use the form without the suffix.

It concludes the facts of the run only at the reserved start, whose supply budget is `4R` higher.

That is a budget, not actual issuance, and it does not give the facts at the original start.

At Izar's cap of 8,192 ETH the score ceiling is `⌊(2,251,799 - s)/4⌋` for a starting score `s`.

In these generic conditions a largest starting score of at most 3 allows 562,949 epochs.

A score of 12 allows 562,946 epochs, and 20 allows 562,944.

The fixed `RunStart.mainnet` start requires zero starting scores, even for fewer slots.

So positive scores need the generic conditions, or the mainnet form, which sets them to `2^20`.

Only the input state keeps the facts of the run at the original start (`holds`).

The output state keeps them at the reserved start only. -/
theorem processSlotsAcross_exists_ok_of_run_pqReserved
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {budget epochs lastEpoch : Nat}
    {forked : ForkedBeaconState preset} {slot : Slot}
    (conditions : RunConditions preset config
      (start.reserved (start.earlyOrbitReserve preset config budget)) budget epochs lastEpoch)
    (fits : (getCurrentEpoch forked.state).toNat + epochs ≤ lastEpoch)
    (holds : RunHolds config start budget (getCurrentEpoch forked.state).toNat forked.state)
    (later : forked.state.slot < slot)
    (within : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
      (getCurrentEpoch forked.state).toNat + epochs)
    (signers : SignersEarlyBeforePq config checks forked (slot.toNat - forked.state.slot.toNat))
    (pqEarly : PqEarlyEpochsOpenReserved config checks start budget epochs forked
      (slot.toNat - forked.state.slot.toNat))
    (pqRun : ∀ steps < slot.toNat - forked.state.slot.toNat, ∀ reached,
      advanceSlotsAcross config checks steps forked = .ok reached →
      (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 → .pq ≤ reached.fork →
      PqRunConditions preset config
        (start.reserved (start.earlyOrbitReserve preset config budget)) budget epochs)
    (delays : config.UpgradeDelayFits)
    (consolidation : epochConsolidationChargeAt preset config budget ≤ start.exitStep preset budget)
    (draws : DrawsEnd config checks forked (slot.toNat - forked.state.slot.toNat))
    (sized : StatesSized config checks forked (slot.toNat - forked.state.slot.toNat))
    (limit : EpochLimitBeforeAltair forked (slot.toNat - forked.state.slot.toNat))
    (indices : IzarUpgradeIndices config checks forked (slot.toNat - forked.state.slot.toNat))
    (izarInputs : IzarUpgradeInputs config checks forked (slot.toNat - forked.state.slot.toNat)) :
    ∃ after, processSlotsAcross config checks forked slot = .ok after ∧
      RunHolds config (start.reserved (start.earlyOrbitReserve preset config budget)) budget
        (getCurrentEpoch forked.state).toNat after.state := by
  have ahead := UInt64.lt_iff_toNat_lt.mp later
  obtain ⟨after, afterOk, afterHolds⟩ := advanceSlotsAcross_exists_ok_of_run_pqReserved
    conditions fits holds (by rwa [Nat.add_sub_cancel' ahead.le]) signers pqEarly pqRun delays
    consolidation draws sized limit indices izarInputs
  exact ⟨after, processSlotsAcross_ok_iff.mpr ⟨later, afterOk⟩, afterHolds⟩

/-- On mainnet, the early orbit reserve is 87,076,878,680,064 Gwei at the load `2^22`.

The budget is `2^57` Gwei, so `4R` is 348,307,514,720,256 Gwei, about 348,308 ETH.

The orbit scale is 4,096, and the root bound of one epoch at zero slack is 21,259,003,584 Gwei. -/
private theorem RunStart.earlyOrbitReserve_mainnet {config : Config}
    (seats : config.ORBIT_SIZE = Config.mainnet.ORBIT_SIZE) {start : RunStart}
    (load : start.load = 2 ^ 22) :
    start.earlyOrbitReserve Preset.mainnet config (2 ^ 57) = 87076878680064 := by
  have budgetRoot : (max Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat (2 ^ 57)).sqrt =
      379625062 := by
    rw [show max Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat (2 ^ 57) = 2 ^ 57 by decide]
    exact (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [RunStart.earlyOrbitReserve, orbitIssuanceRootSlack, RunStart.orbitScale, seats, load,
    budgetRoot]
  decide

/-- A run's conditions hold at another supply and score bound that meet the fields reading them. -/
private theorem RunConditions.withSupplyScores {start : RunStart}
    {budget epochs lastEpoch supply scores : Nat}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (supplyRatio : (supply + epochs * preset.epochIssuanceBeforeAltair budget) *
        preset.HYSTERESIS_QUOTIENT.toNat ≤
      budget * (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat))
    (supplyRoom : supply + epochs * preset.epochIssuanceBeforeAltair budget +
      preset.epochIssuance budget < 2 ^ 63)
    (fit : ∀ f, f < .izar → RewardsFit preset config (capMaxAt preset f).toNat budget scores)
    (horizon : ∀ f, f < .izar → epochs ≤ preset.horizon config scores (capMaxAt preset f).toNat) :
    RunConditions preset config { start with supply := supply, scores := scores } budget epochs
      lastEpoch :=
  { conditions with supplyRatio, supplyRoom, fit, horizon }

/-- On mainnet the conditions of a run hold for 300,805 epochs at the 48M ETH start raised by `4R`.

That start bounds every inactivity score by `2^20` and the supply by 48 million ETH plus `4R`.

The initial `holds` of the mainnet form reads the 48 million ETH start itself. -/
private theorem runConditions_mainnetReserved {startEpoch : Nat} (early : startEpoch ≤ 2 ^ 40) :
    RunConditions Preset.mainnet Config.mainnet
      ({ RunStart.mainnet startEpoch with supply := 48 * 10 ^ 15, scores := 2 ^ 20 }.reserved
        87076878680064) (2 ^ 57) 300805 (startEpoch + 300805) := by
  have root : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have base := (runConditions_mainnet early).shorten (fewer := 300805)
    (last := startEpoch + 300805) (by decide) (by omega) (by omega)
  exact base.withSupplyScores (supply := 48 * 10 ^ 15 + 4 * 87076878680064) (scores := 2 ^ 20)
    (by simp only [Preset.epochIssuanceBeforeAltair, root]; decide)
    (by simp only [Preset.epochIssuanceBeforeAltair, Preset.epochIssuance, root]; decide)
    -- Before Izar the cap is at most 2,048 ETH, so a score of `2^20` keeps the product in 64 bits.
    (fun _ early => (rewardsFit_mainnet early).of_scoreBound
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (capMaxAt_le_electra CapOrder.mainnet early))
        (by decide)))
    -- At 2,048 ETH, scores from `2^20` fit for 1,989,655 epochs.
    (fun fork early => Nat.le_trans (by decide)
      (Preset.mainnet.horizon_anti Config.mainnet (2 ^ 20)
        (Nat.lt_of_lt_of_le (by decide) (capMaxAt_ge CapOrder.mainnet fork fun _ => by decide))
        (capMaxAt_le_electra CapOrder.mainnet early)))

/-- On mainnet, a quiet PQ epoch end's arithmetic holds for 300,805 epochs at Izar's cap.

It reads the start of 48 million ETH raised by `4R`, with scores up to `2^20`.

From `2^20` the worst-case score bound is 2,251,796 after 300,805 epochs, within 2,251,799.

The supply room is 116,504,991,948,839,936 Gwei, below `2^63`. -/
private theorem pqRunConditions_mainnetReserved (startEpoch : Nat) :
    PqRunConditions Preset.mainnet Config.mainnet
      ({ RunStart.mainnet startEpoch with supply := 48 * 10 ^ 15, scores := 2 ^ 20 }.reserved
        87076878680064) (2 ^ 57) 300805 := by
  have root : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat.sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have budgetRoot : (2 ^ 57 : Nat).sqrt = 379625062 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have scale : ({ RunStart.mainnet startEpoch with
      supply := 48 * 10 ^ 15, scores := 2 ^ 20 }.reserved 87076878680064).orbitScale
        Config.mainnet = 4096 := by
    simp only [RunStart.orbitScale, RunStart.reserved, RunStart.mainnet]
    decide
  refine ⟨rewardsFitRoot_mainnet_izar (by dsimp only [RunStart.reserved]; decide) (by decide),
    by dsimp only [RunStart.reserved]; decide, ?_, ?_, ?_, by decide,
    ⟨by decide, by dsimp only [RunStart.reserved, RunStart.mainnet]; decide⟩,
    fun _ => ⟨by decide, by decide⟩⟩
  · simp only [Preset.rewardsCeiling, Preset.baseRewardCeiling, root]
    decide
  · rw [scale]
    simp only [Preset.rewardsCeilingPq, Preset.baseRewardCeiling, Preset.budgetIncrements, root]
    exact ⟨by decide, by decide⟩
  · simp only [RunStart.reserved, RunStart.mainnet, orbitIssuance, Preset.baseRewardCeiling,
      Preset.epochIssuanceBeforeAltair, root, budgetRoot]
    decide

/-- On a finite ordered mainnet-based schedule, every slot advance within 300805 epochs succeeds.

It uses the early orbit reserve.

It covers runs of empty slots only, not chains with blocks.

For a zero early allowance and the original invariant, use the form without the suffix.

This form instead gives the first two epochs an early orbit allowance.

The supply budget rises once by 4R = 348,307,514,720,256 Gwei, about 348,308 ETH.

That is a budget, not actual issuance.

The input state keeps the facts of the run at the start of 48 million ETH and scores up to `2^20`.

The output state keeps them only at that start raised by 4R, not at the input start.

That start overrides the zero scores of `RunStart.mainnet` with `2^20` = 1,048,576.

It keeps the effective field at 36 million ETH.

The supply-ratio alternative admits up to 64 million ETH at the start.

At Izar's cap the score ceiling is ⌊(2,251,799 − 1,048,576)/4⌋ = 300,805 epochs.

So the horizon is fixed at 300,805 epochs, with its own score override.

Larger scores or a longer horizon need the generic forms.

In the first two epochs a PQ epoch end takes its open inputs at the early orbit step.

No joint witness through a completed PQ epoch end is known.

See the coverage limits in PQ-FORK.md. -/
theorem processSlotsAcross_exists_ok_mainnetIzarReserved {forked : ForkedBeaconState Preset.mainnet}
    -- The configuration is mainnet with its fork epochs moved and ordered, Izar below the sentinel.
    (scheduled : config.ScheduledFrom Config.mainnet)
    -- The epoch of the state is at most `2^40`.
    {slot : Slot} (early : (getCurrentEpoch forked.state).toNat ≤ 2 ^ 40)
    -- The state keeps the facts of a run from its epoch, at the 48 million ETH, `2^20`-score start.
    --
    -- The budget of effective balances is `2^57` Gwei.
    (holds : RunHolds config
      { RunStart.mainnet (getCurrentEpoch forked.state).toNat with
        supply := 48 * 10 ^ 15, scores := 2 ^ 20 }
      (2 ^ 57) (getCurrentEpoch forked.state).toNat forked.state)
    (later : forked.state.slot < slot)
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      (getCurrentEpoch forked.state).toNat + 300805)
    (signers : SignersEarlyBeforePq config checks forked (slot.toNat - forked.state.slot.toNat))
    (pqEarly : PqEarlyEpochsOpenReserved config checks
      { RunStart.mainnet (getCurrentEpoch forked.state).toNat with
        supply := 48 * 10 ^ 15, scores := 2 ^ 20 }
      (2 ^ 57) 300805 forked (slot.toNat - forked.state.slot.toNat))
    (draws : DrawsEnd config checks forked (slot.toNat - forked.state.slot.toNat))
    (sized : StatesSized config checks forked (slot.toNat - forked.state.slot.toNat))
    (limit : EpochLimitBeforeAltair forked (slot.toNat - forked.state.slot.toNat))
    -- The due Izar upgrade takes its indices and inputs as hypotheses.
    (indices : IzarUpgradeIndices config checks forked (slot.toNat - forked.state.slot.toNat))
    (izarInputs : IzarUpgradeInputs config checks forked (slot.toNat - forked.state.slot.toNat)) :
    ∃ after, processSlotsAcross config checks forked slot = .ok after ∧
      RunHolds config
        ({ RunStart.mainnet (getCurrentEpoch forked.state).toNat with
            supply := 48 * 10 ^ 15, scores := 2 ^ 20 }.reserved 87076878680064)
        (2 ^ 57) (getCurrentEpoch forked.state).toNat after.state := by
  -- The member keeps every field of mainnet that the run reads; only its fork epochs differ.
  --
  -- So each mainnet fact holds for it, rebuilt at the member.
  obtain ⟨altair, bellatrix, capella, deneb, electra, fulu, gloas, heze, izar, rfl⟩ :=
    scheduled.eq
  have reserve := RunStart.earlyOrbitReserve_mainnet (config := Config.mainnet.withForkEpochs
    altair bellatrix capella deneb electra fulu gloas heze izar) rfl
    (start := { RunStart.mainnet (getCurrentEpoch forked.state).toNat with
      supply := 48 * 10 ^ 15, scores := 2 ^ 20 }) rfl
  have base := runConditions_mainnetReserved early
  have pqBase := pqRunConditions_mainnetReserved (getCurrentEpoch forked.state).toNat
  have divisors := Config.divisorsPositive_mainnet
  have delays := Config.upgradeDelayFits_mainnet
  have result := processSlotsAcross_exists_ok_of_run_pqReserved (budget := 2 ^ 57)
    (by
      rw [reserve]
      exact { base with
        configPositive := ⟨divisors.1, divisors.2, divisors.3, divisors.4⟩
        fit := fun f before => { base.fit f before with } })
    (Nat.le_refl _) holds later within signers pqEarly
    (fun _ _ _ _ _ _ => by
      rw [reserve]
      exact { pqBase with fit := { pqBase.fit with } })
    ⟨delays.1, delays.2⟩ (consolidationFits_mainnet (getCurrentEpoch forked.state).toNat) draws
    sized limit indices izarInputs
  rwa [reserve] at result

/-! ## A start that meets the facts -/

/-- The empty state at genesis, before any deposit, keeps the facts of a run from its epoch.

It meets any bounds at the start and any budget, since it has no validator and no balance. -/
theorem runHolds_emptyGenesisState {fork : Fork} (before : fork < .altair) (start : RunStart)
    (budget : Nat) (genesisTime : UInt64) (eth1BlockHash : Hash32) (depositCount : UInt64)
    (bodyRoot : Root) :
    RunHolds config start budget 0 (emptyGenesisState (preset := preset) config before
      genesisTime eth1BlockHash depositCount bodyRoot) := by
  have never : ∀ {later : Fork}, .altair ≤ later → ¬ later ≤ fork := fun altair atLeast =>
    absurd (Nat.lt_of_lt_of_le before (Nat.le_trans altair atLeast)) (by simp)
  have quiet := emptyGenesisState_quiet (preset := preset) (config := config) before genesisTime
    eth1BlockHash depositCount bodyRoot
  have notAltair : ¬ .altair ≤ fork := fun altair => never altair (Nat.le_refl _)
  have notElectra : ¬ .pectra ≤ fork := never (by decide)
  refine
    { started := Nat.zero_le _
      invariant := emptyGenesisState_invariant before _ _ _ _
      shaped := ?_
      wellFormed := ?_
      resolved := ?_
      early := fun _ => rfl
      voted := ?_
      bounded := ?_
      quietCurrent := fun _ => quiet.1
      quiet := fun _ => quiet
      -- The registry is empty, so no validator is slashed.
      exiting := fun _ _ found => by simp [emptyGenesisState] at found
      queued := ⟨⟨fun electra => (notElectra electra).elim,
        fun electra => (notElectra electra).elim⟩, fun electra => (notElectra electra).elim⟩
      -- Before Altair a state has no flags.
      flagged := fun altair => (notAltair altair).elim
      registrations := fun heze => (notAltair (Nat.le_trans (by decide) heze)).elim
      sets := .of_lt (Nat.lt_trans before (by decide)) _
      orbitSizes := fun late => (Nat.not_le_of_lt (Nat.lt_trans before (by decide)) late).elim
      ring := .of_lt (Nat.lt_trans before (by decide)) _ _
      scheduled := fun same => absurd (same ▸ before) (by decide) }
  · exact ⟨rfl, fun altair => (notAltair altair).elim, fun altair => (notAltair altair).elim,
      fun _ member => by simp [emptyGenesisState] at member,
      fun _ _ member => by simp [emptyGenesisState] at member,
      fun electra => (notElectra electra).elim⟩
  · exact fun _ => ⟨fun _ member => by simp [emptyGenesisState] at member,
      fun _ member => by simp [emptyGenesisState] at member⟩
  · intro _ _ member
    simp [emptyGenesisState] at member
  · intro _ current _ member
    cases current <;> simp [recentPending, emptyGenesisState] at member
  refine ⟨?_, Or.inl ?_, ?_, fun altair => (notAltair altair).elim,
    fun _ member => by simp [emptyGenesisState] at member,
    fun electra => (notElectra electra).elim, fun electra => (notElectra electra).elim, ?_,
    fun capella => (never (by decide) capella).elim,
    fun electra => (notElectra electra).elim, fun electra => (notElectra electra).elim,
    fun electra => (notElectra electra).elim, fun electra => (notElectra electra).elim,
    ?_, .of_lt (Nat.lt_trans before (by decide)) _,
    fun gloas => (notElectra (Nat.le_trans (by decide) gloas)).elim,
    fun gloas => (notElectra (Nat.le_trans (by decide) gloas)).elim,
    fun electra => (notElectra electra).elim⟩
  all_goals simp [balanceSum, pendingDepositSum, effectiveBalanceSum, registryLoad,
    slashedBalanceSum, emptyGenesisState, notElectra]

/-- Before the Altair fork epoch, no upgrade is due from Phase 0. -/
private theorem upgradeDue_phase0 {state : BeaconState preset .phase0}
    (before : state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat < config.ALTAIR_FORK_EPOCH.toNat) :
    upgradeDue config (⟨.phase0, state⟩ : ForkedBeaconState preset) = false := by
  simp only [upgradeDue, Config.nextConsensusFork, Option.any_some, Bool.and_eq_false_iff,
    beq_eq_false_iff_ne]
  refine .inr fun same => ?_
  have epoch : (computeEpochAtSlot preset state.slot).toNat =
      state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
    simp [computeEpochAtSlot, UInt64.toNat_div]
  rw [same] at epoch
  omega

/-- A run before the Altair fork epoch stays at Phase 0 and moves the slot by its length. -/
private theorem advanceSlotsAcross_phase0 : ∀ (steps : Nat) {state : BeaconState preset .phase0}
    {reached : ForkedBeaconState preset},
    (state.slot.toNat + steps) / preset.SLOTS_PER_EPOCH.toNat < config.ALTAIR_FORK_EPOCH.toNat →
    advanceSlotsAcross config checks steps ⟨.phase0, state⟩ = .ok reached →
    ∃ ended : BeaconState preset .phase0, reached = ⟨.phase0, ended⟩ ∧
      ended.slot.toNat = state.slot.toNat + steps
  | 0, state, reached, _, computed => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    exact ⟨state, computed.symm, rfl⟩
  | steps + 1, state, reached, before, computed => by
    simp only [advanceSlotsAcross, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp nextOk
    have slot : advanced.slot.toNat = state.slot.toNat + 1 := advanceSlot_slot advancedOk
    -- The next slot is still before the fork epoch, so no upgrade runs.
    have notDue : upgradeDue config (⟨.phase0, advanced⟩ : ForkedBeaconState preset) = false :=
      upgradeDue_phase0 (Nat.lt_of_le_of_lt (Nat.div_le_div_right (by omega)) before)
    rw [processUpgrades_of_not_due notDue, Except.ok.injEq] at upgraded
    subst upgraded
    obtain ⟨ended, same, endedSlot⟩ := advanceSlotsAcross_phase0 steps
      (by rwa [slot, Nat.add_right_comm, Nat.add_assoc]) rest
    exact ⟨ended, same, by omega⟩

/-- On mainnet, from the empty state at genesis, every slot advance before Altair succeeds.

So the hypotheses of the mainnet theorem can hold together, with an empty registry before Altair.
-/
theorem processSlotsAcross_exists_ok_emptyGenesisState {slot : Slot} (later : 0 < slot.toNat)
    (beforeAltair : slot.toNat / 32 < 74240) (genesisTime : UInt64) (eth1BlockHash : Hash32)
    (depositCount : UInt64) (bodyRoot : Root) :
    ∃ after, processSlotsAcross Config.mainnet checks
      ⟨.phase0, emptyGenesisState (preset := Preset.mainnet) Config.mainnet (by decide)
        genesisTime eth1BlockHash depositCount bodyRoot⟩ slot = .ok after := by
  have before : Fork.phase0 < .altair := by decide
  have slot0 : (emptyGenesisState (preset := Preset.mainnet) Config.mainnet before genesisTime
      eth1BlockHash depositCount bodyRoot).slot.toNat = 0 := rfl
  have epoch : (getCurrentEpoch (emptyGenesisState (preset := Preset.mainnet) Config.mainnet
      before genesisTime eth1BlockHash depositCount bodyRoot)).toNat = 0 := by
    simp [getCurrentEpoch, computeEpochAtSlot, emptyGenesisState, GENESIS_SLOT]
  obtain ⟨signers, draws, sized, limit⟩ := runHypotheses_mainnet (checks := checks)
    (count := slot.toNat) (emptyGenesisState_quiet before genesisTime eth1BlockHash depositCount
      bodyRoot) (by rw [slot0, Nat.zero_add]; exact beforeAltair)
  have holds := runHolds_emptyGenesisState (preset := Preset.mainnet) (config := Config.mainnet)
    before (RunStart.mainnet 0) (2 ^ 57) genesisTime eth1BlockHash depositCount bodyRoot
  obtain ⟨after, computed, -⟩ := processSlotsAcross_exists_ok_mainnet (checks := checks)
    (forked := ⟨.phase0, emptyGenesisState Config.mainnet before genesisTime eth1BlockHash
      depositCount bodyRoot⟩) (slot := slot)
    (by rw [epoch]; exact Nat.zero_le _) (by rw [epoch]; exact holds)
    (UInt64.lt_iff_toNat_lt.mpr (by rw [slot0]; exact later))
    (by rw [epoch]; change slot.toNat / 32 ≤ 0 + 2250000; omega)
    (by rw [slot0, Nat.sub_zero]; exact signers)
    (by rw [slot0, Nat.sub_zero]; exact draws.drawsEnd fun _ _ _ _ =>
      ⟨(drawFits_presets _).1, fun _ _ _ _ _ => (drawFits_presets _).1⟩)
    (by rw [slot0, Nat.sub_zero]; exact sized)
    (by rw [slot0, Nat.sub_zero]; exact limit)
    (fun steps short reached reachedOk _ => by
      obtain ⟨ended, rfl, -⟩ := advanceSlotsAcross_phase0 steps (by
        rw [slot0, Nat.zero_add]
        change steps / 32 < 74240
        omega) reachedOk
      show Fork.phase0 < Fork.pq
      decide)
  exact ⟨after, computed⟩

end EthLib.Consensus
