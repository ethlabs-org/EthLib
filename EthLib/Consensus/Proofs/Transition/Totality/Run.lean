module

public import EthLib.Consensus.Proofs.Transition.Totality.PqEpochRun

/-!
# Proofs: every slot advance within the horizon succeeds on a bounded state

A run of slots advances a state one slot at a time, with the upgrades due on the way.

Each state that it reaches keeps the invariant, the shape of the state and the bounds of the run.

So every slot advance within the horizon succeeds, under four hypotheses on the states reached.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The facts that each state of a bounded run of slots keeps.

The run starts at a given epoch, and the bounds count the epochs since then.

From PQ each epoch may issue the orbit up to `orbit` Gwei beyond the budget's issuance.

The bounds count that allowance as a chain with no block does (`BlockStep.orbitOnly`).

With `orbit = 0` they are the bounds of the run itself (`RunStart.afterChain_zero`).

Before Altair, the pending attestations are as block processing stored and checked them. -/
structure RunHolds (config : Config) (start : RunStart) (orbit budget startEpoch : Nat)
    {fork : Fork} (state : BeaconState preset fork) : Prop where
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
  bounded : RunBounded config
    (start.afterChain (BlockStep.orbitOnly orbit) 0 ((getCurrentEpoch state).toNat - startEpoch))
    budget ((getCurrentEpoch state).toNat - startEpoch) state
  /-- Some whistleblower rewards and some rise of the slashed balances bound the slashings so far.

  The supply stays within the bound that counts the orbit's allowance of the past epochs. -/
  charged : ∃ whistled raised,
    ChainCharge config start (BlockStep.orbitOnly orbit) budget startEpoch 0 state whistled raised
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
  /-- From Heze and before PQ, each registered validator has execution credentials and no exit.
  -/
  registrations : ∀ (heze : .hegota ≤ fork) (before : fork < .pq), RegisteredValidatorsEligible
    state ⟨heze, before⟩
  /-- From PQ the attesting sets are well formed. -/
  sets : AttestingSetsWellFormed state
  /-- Each pool fits the registry and each orbit draws as many members as fit. -/
  orbitSizes : OrbitSizes config state
  /-- From PQ the ring holds exactly the sets of the window around the current epoch. -/
  ring : RingHolds state (getCurrentEpoch state).toNat
  /-- From PQ each set has a core of at most `CORE_SIZE` and an orbit of at most `ORBIT_SIZE`. -/
  setsSized : AttestingSetsSized config state


/-- Each stored candidate count fits the registry. -/
theorem RunHolds.setsCounted (holds : RunHolds config start orbit budget startEpoch state) :
    AttestingSetsCounted state := fun pq e set ok => (holds.orbitSizes pq e set ok).1

/-- A state of a run keeps the facts of a chain with no block, at the step of the orbit. -/
theorem RunHolds.toChainHolds {start : RunStart} {orbit budget startEpoch : Nat} {fork : Fork}
    {state : BeaconState preset fork}
    (holds : RunHolds config start orbit budget startEpoch state) :
    ChainHolds config start (BlockStep.orbitOnly orbit) budget startEpoch 0 state :=
  ⟨holds.started, holds.invariant, holds.shaped, holds.wellFormed, holds.resolved,
    holds.early, holds.voted, Nat.zero_le _, holds.bounded, holds.charged, holds.exiting,
    holds.queued, holds.flagged, holds.registrations, holds.sets, holds.orbitSizes,
    holds.ring, holds.setsSized⟩

/-! ## One slot -/

/-- A state of a chain with no block, at the step of the orbit, and with no signers, is in a run.
-/
private theorem RunHolds.of_chainHolds {start : RunStart} {orbit budget startEpoch : Nat}
    {fork : Fork} {state : BeaconState preset fork}
    (holds : ChainHolds config start (BlockStep.orbitOnly orbit) budget startEpoch 0 state)
    (quietCurrent : startEpoch < (getCurrentEpoch state).toNat → QuietCurrent state)
    (quiet : startEpoch + 2 ≤ (getCurrentEpoch state).toNat → Quiet state) :
    RunHolds config start orbit budget startEpoch state :=
  ⟨holds.started, holds.invariant, holds.shaped, holds.wellFormed, holds.resolved,
    holds.early, holds.voted, holds.bounded, holds.charged, quietCurrent, quiet, holds.exiting,
    holds.queued, holds.flagged, holds.registrations, holds.sets, holds.orbitSizes,
    holds.ring, holds.setsSized⟩

/-- At the end of each epoch of a run, the signers hold at most the active balance.

In the first two epochs of the run this is the hypothesis, and after them no one has signed. -/
private theorem RunHolds.signers {start : RunStart} {orbit budget startEpoch : Nat} {fork : Fork}
    {state : BeaconState preset fork} (holds : RunHolds config start orbit budget startEpoch state)
    (signers : (getCurrentEpoch state).toNat < startEpoch + 2 →
      (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot state = .ok cached → SignersWithinActive cached) :
    (state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot state = .ok cached → fork < .pq → SignersWithinActive cached := by
  intro boundary cached cachedOk _
  by_cases early : (getCurrentEpoch state).toNat < startEpoch + 2
  · exact signers early boundary cached cachedOk
  · obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact (holds.quiet (by omega)).signers


/-- One slot keeps the absence of signers of a run, with the upgrades on the way. -/
private theorem RunHolds.quiet_of_advanceSlotAcross {start : RunStart}
    {orbit budget startEpoch : Nat}
    {forked next : ForkedBeaconState preset}
    (holds : RunHolds config start orbit budget startEpoch forked.state)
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



/-- From PQ, the open inputs of an epoch that a slot of a run ends, from the supply premise. -/
private theorem RunHolds.pqEpoch {start : RunStart}
    {orbit budget epochs lastEpoch startEpoch : Nat} {forked : ForkedBeaconState preset}
    (conditions : ChainConditions preset config start (BlockStep.orbitOnly orbit) budget epochs
      lastEpoch)
    (holds : RunHolds config start orbit budget startEpoch forked.state)
    (within : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    (supply : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → ∀ pq : .pq ≤ forked.fork,
        PqSupplyFits config cached pq budget orbit
          ((start.chainTop preset (BlockStep.orbitOnly orbit) epochs).orbitScale config)) :
    (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → ∀ pq : .pq ≤ forked.fork,
        PqEpochOpenAt config checks start (BlockStep.orbitOnly orbit) budget epochs cached pq :=
  fun boundary cached cachedOk pq => by
    have cachedHolds := holds.toChainHolds.of_processSlot conditions.run.ring.seedRoom cachedOk
    have time : (getCurrentEpoch cached).toNat ≤ startEpoch + epochs := by
      rw [getCurrentEpoch_toNat, processSlot_slot cachedOk]
      exact (Nat.div_le_div_right (Nat.le_succ _)).trans within
    exact PqEpochOpenAt.of_run pq conditions cachedHolds time (supply boundary cached cachedOk pq)

/-- One slot of a bounded run succeeds, with the upgrades due at the slot it reaches. -/
theorem RunHolds.advanceSlotAcross_exists_ok
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {orbit budget epochs lastEpoch startEpoch : Nat}
    {forked : ForkedBeaconState preset}
    -- The conditions of a chain with no block, at the step that allows the orbit.
    (conditions : ChainConditions preset config start (BlockStep.orbitOnly orbit) budget epochs
      lastEpoch)
    -- The run ends by the last epoch of the conditions.
    (fits : startEpoch + epochs ≤ lastEpoch)
    (holds : RunHolds config start orbit budget startEpoch forked.state)
    -- From Gloas, the state is sized, so that the slot can take its root.
    (sized : .glamsterdam ≤ forked.fork → Serialization.Ssz.SszType.Sized forked.state)
    -- The epoch of the next slot is at most the first epoch of the run plus the number of epochs.
    (within : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- In the first two epochs of the run, the signers hold at most the active balance.
    (signers : (getCurrentEpoch forked.state).toNat < startEpoch + 2 →
      (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → SignersWithinActive cached)
    -- From PQ, an epoch it ends meets the supply premise at the run's orbit scale.
    (supply : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → ∀ pq : .pq ≤ forked.fork,
        PqSupplyFits config cached pq budget orbit
          ((start.chainTop preset (BlockStep.orbitOnly orbit) epochs).orbitScale config))
    -- At the end of an epoch, the draws of the epoch transition end.
    (draws : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → EpochDrawsEnd config checks cached)
    -- The draws of the upgrades due at the next slot end, except the upgrade to PQ.
    (upgradeDraws : ∀ advanced, advanceSlot config checks forked.state = .ok advanced →
      ∀ upgrading, UpgradesPass config checks ⟨forked.fork, advanced⟩ upgrading →
        upgradeDue config upgrading = true → upgrading.fork ≠ .hegota →
          UpgradeDrawsEnd upgrading)
    -- The upgrade to PQ, when due, succeeds in the context of the run.
    (pqOk : PqUpgradeOkAt config checks forked)
    -- Before Altair, the epoch is within the limit before Altair.
    (limit : forked.fork < .altair →
      (getCurrentEpoch forked.state).toNat ≤ preset.epochLimitBeforeAltair) :
    ∃ next, advanceSlotAcross config checks forked = .ok next :=
  ChainHolds.advanceSlotAcross_exists_ok conditions fits holds.toChainHolds sized within
    (holds.signers signers) (holds.pqEpoch conditions within supply) draws upgradeDraws pqOk limit

/-- One slot of a bounded run keeps the facts of the run, with the upgrades on the way.

The epoch of the next slot is at most the first epoch of the run plus the number of epochs.

The run then ends by the last epoch of the conditions.

In the first two epochs of the run, the signers hold at most the active balance. -/
theorem RunHolds.of_advanceSlotAcross {start : RunStart}
    {orbit budget epochs lastEpoch startEpoch : Nat} {forked next : ForkedBeaconState preset}
    (conditions : ChainConditions preset config start (BlockStep.orbitOnly orbit) budget epochs
      lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch)
    (holds : RunHolds config start orbit budget startEpoch forked.state)
    (within : (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    (signers : (getCurrentEpoch forked.state).toNat < startEpoch + 2 →
      (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → SignersWithinActive cached)
    -- From PQ, an epoch it ends meets the supply premise at the run's orbit scale.
    (supply : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      ∀ cached, processSlot forked.state = .ok cached → ∀ pq : .pq ≤ forked.fork,
        PqSupplyFits config cached pq budget orbit
          ((start.chainTop preset (BlockStep.orbitOnly orbit) epochs).orbitScale config))
    -- An upgrade to PQ needs a positive unregistered delay, at least the withdrawal delay.
    (delays : config.UpgradeDelayFits)
    (computed : advanceSlotAcross config checks forked = .ok next) :
    RunHolds config start orbit budget startEpoch next.state := by
  obtain ⟨quietCurrent, quiet⟩ := holds.quiet_of_advanceSlotAcross computed
  exact RunHolds.of_chainHolds (ChainHolds.of_advanceSlotAcross conditions fits holds.toChainHolds
    within (holds.signers signers)
    (fun boundary cached cachedOk pq =>
      (holds.pqEpoch (checks := checks) conditions within supply boundary cached cachedOk
        pq).supplyOpen)
    (fun _ => delays) computed)
    quietCurrent quiet

/-- A run of slots succeeds and keeps a fact when each of its slot advances does. -/
theorem advanceSlotsAcross_of_step {Holds Ahead : ForkedBeaconState preset → Prop}
    {lastEpoch : Nat}
    -- Each advance reads that its next slot is within the last epoch, and a condition on its state.
    --
    -- It also reads the epoch limit before Altair.
    (step : ∀ {forked : ForkedBeaconState preset}, Holds forked →
      (forked.state.slot.toNat + 1) / preset.SLOTS_PER_EPOCH.toNat ≤ lastEpoch →
      Ahead forked →
      (forked.fork < .altair →
        (getCurrentEpoch forked.state).toNat ≤ preset.epochLimitBeforeAltair) →
      ∃ next, advanceSlotAcross config checks forked = .ok next ∧ Holds next) :
    -- The run starts from a state with the fact.
    --
    -- Its last slot is within the last epoch.
    --
    -- It meets the condition at each state it reaches before its end, and the epoch limit.
    ∀ (count : Nat) {forked : ForkedBeaconState preset}, Holds forked →
      (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤ lastEpoch →
      (∀ steps < count, ∀ reached,
        advanceSlotsAcross config checks steps forked = .ok reached → Ahead reached) →
      EpochLimitBeforeAltair forked count →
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
    have nextFork : forked.fork ≤ next.fork :=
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
        exact limit (Nat.lt_of_le_of_lt nextFork before))
    exact ⟨after, by simp only [advanceSlotsAcross, nextOk, bind, Except.bind]; exact afterOk,
      afterHolds⟩


/-- A run of slots from a state of a run succeeds and keeps the facts of the run.

The hypotheses on the states it reaches read the first epoch of the run. -/
private theorem advanceSlotsAcross_run
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {orbit budget epochs lastEpoch startEpoch : Nat}
    (conditions : ChainConditions preset config start (BlockStep.orbitOnly orbit) budget epochs
      lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch) (delays : config.UpgradeDelayFits) :
    ∀ (count : Nat) {forked : ForkedBeaconState preset},
      RunHolds config start orbit budget startEpoch forked.state →
      (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs →
      (∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
        (getCurrentEpoch reached.state).toNat < startEpoch + 2 →
        (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot reached.state = .ok cached → SignersWithinActive cached) →
      DrawsEnd config checks forked count → StatesSized config checks forked count →
      EpochLimitBeforeAltair forked count → PqUpgradesOk config checks forked count →
      PqEpochsSupply config checks budget orbit
        ((start.chainTop preset (BlockStep.orbitOnly orbit) epochs).orbitScale config) forked
        count →
      ∃ after, advanceSlotsAcross config checks count forked = .ok after ∧
        RunHolds config start orbit budget startEpoch after.state :=
  fun count _ holds within signers draws sized limit pqOk supply =>
  advanceSlotsAcross_of_step
    (Holds := fun f => RunHolds config start orbit budget startEpoch f.state)
    (Ahead := fun f =>
      ((getCurrentEpoch f.state).toNat < startEpoch + 2 →
        (f.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot f.state = .ok cached → SignersWithinActive cached) ∧
      ((f.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot f.state = .ok cached → EpochDrawsEnd config checks cached) ∧
      (∀ advanced, advanceSlot config checks f.state = .ok advanced →
        ∀ upgrading, UpgradesPass config checks ⟨f.fork, advanced⟩ upgrading →
          upgradeDue config upgrading = true → upgrading.fork ≠ .hegota →
            UpgradeDrawsEnd upgrading) ∧
      (.glamsterdam ≤ f.fork → Serialization.Ssz.SszType.Sized f.state) ∧
      PqUpgradeOkAt config checks f ∧
      ((f.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot f.state = .ok cached → ∀ pq : .pq ≤ f.fork,
          PqSupplyFits config cached pq budget orbit
            ((start.chainTop preset (BlockStep.orbitOnly orbit) epochs).orbitScale config)))
    (fun {forked} holds stepWithin ahead stepLimit => by
      obtain ⟨stepSigners, stepDraws, stepUpgradeDraws, stepSized, stepPqOk, stepSupply⟩ := ahead
      obtain ⟨next, nextOk⟩ := RunHolds.advanceSlotAcross_exists_ok conditions fits holds
        stepSized stepWithin stepSigners stepSupply stepDraws stepUpgradeDraws stepPqOk stepLimit
      exact ⟨next, nextOk, RunHolds.of_advanceSlotAcross conditions fits holds stepWithin
        stepSigners stepSupply delays nextOk⟩)
    count holds within (fun steps below reached reachedOk =>
      ⟨signers steps below reached reachedOk, (draws steps below reached reachedOk).1,
        (draws steps below reached reachedOk).2, sized steps below reached reachedOk,
        pqOk steps below reached reachedOk, supply steps below reached reachedOk⟩) limit

/-! ## The run -/

/-- A run of slots from a bounded state succeeds and keeps the facts of the run.

The run starts at the epoch of the state, and its last slot is at most that many epochs later.

It reads the conditions of a chain with no block, at the step that allows the orbit `orbit`.

With `orbit = 0` they follow from `RunConditions` (`RunConditions.toChain`).

The run takes its hypotheses on the states it reaches.

From PQ they are the supply premise at each epoch end (`PqEpochsSupply`).

They are also the availability of the draws (`DrawsAvailableAtEnds`). -/
theorem advanceSlotsAcross_exists_ok_of_run
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {orbit budget epochs lastEpoch count : Nat}
    {forked : ForkedBeaconState preset}
    (conditions : ChainConditions preset config start (BlockStep.orbitOnly orbit) budget epochs
      lastEpoch)
    (fits : (getCurrentEpoch forked.state).toNat + epochs ≤ lastEpoch)
    (holds : RunHolds config start orbit budget (getCurrentEpoch forked.state).toNat forked.state)
    (within : (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤
      (getCurrentEpoch forked.state).toNat + epochs)
    (signers : SignersEarly config checks forked count)
    -- An upgrade to PQ needs a positive unregistered delay, at least the withdrawal delay.
    (delays : config.UpgradeDelayFits)
    -- The draws end on lists with entries, and from PQ they have entries.
    (draws : DrawsEndOfCandidates config checks forked count)
    (available : DrawsAvailableAtEnds config checks forked count)
    (sized : StatesSized config checks forked count)
    (limit : EpochLimitBeforeAltair forked count)
    -- Each due upgrade to PQ succeeds in the context of the run:
    --
    -- `PqUpgradesTotal.toOk` or `PqUpgradesOk.of_draws` gives it.
    (pqOk : PqUpgradesOk config checks forked count)
    -- From PQ, each epoch end meets the supply premise at the run's orbit scale.
    (supply : PqEpochsSupply config checks budget orbit
      ((start.chainTop preset (BlockStep.orbitOnly orbit) epochs).orbitScale config) forked
      count) :
    ∃ after, advanceSlotsAcross config checks count forked = .ok after ∧
      RunHolds config start orbit budget (getCurrentEpoch forked.state).toNat after.state :=
  advanceSlotsAcross_run conditions fits delays count holds within signers
    (DrawsEnd.of_available draws available) sized limit pqOk supply

/-- Every slot advance within the horizon succeeds from a bounded state.

The run takes its hypotheses on the states it reaches.

The state that the advance returns keeps the facts of the run. -/
theorem processSlotsAcross_exists_ok_of_run
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {orbit budget epochs lastEpoch : Nat}
    {forked : ForkedBeaconState preset} {slot : Slot}
    -- The conditions hold for some number of epochs, which is within the horizon of the scores.
    --
    -- They are those of a chain with no block, at the step that allows the orbit.
    (conditions : ChainConditions preset config start (BlockStep.orbitOnly orbit) budget epochs
      lastEpoch)
    -- Their last epoch is at least that number of epochs past the epoch of the state.
    (fits : (getCurrentEpoch forked.state).toNat + epochs ≤ lastEpoch)
    -- The state keeps the facts of a run that starts at its own epoch.
    (holds : RunHolds config start orbit budget (getCurrentEpoch forked.state).toNat forked.state)
    (later : forked.state.slot < slot)
    -- The later slot is in an epoch at most that number of epochs past the epoch of the state.
    (within : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
      (getCurrentEpoch forked.state).toNat + epochs)
    -- In its first two epochs, the signers hold at most the active balance.
    (signers : SignersEarly config checks forked (slot.toNat - forked.state.slot.toNat))
    -- An upgrade to PQ needs a positive unregistered delay, at least the withdrawal delay.
    (delays : config.UpgradeDelayFits)
    -- The draws end on lists with entries, and from PQ they have entries.
    (draws : DrawsEndOfCandidates config checks forked (slot.toNat - forked.state.slot.toNat))
    (available : DrawsAvailableAtEnds config checks forked (slot.toNat - forked.state.slot.toNat))
    -- The states it reaches are sized.
    (sized : StatesSized config checks forked (slot.toNat - forked.state.slot.toNat))
    -- Before Altair, the run ends within the epoch limit.
    (limit : EpochLimitBeforeAltair forked (slot.toNat - forked.state.slot.toNat))
    -- Each due upgrade to PQ succeeds in the context of the run:
    --
    -- `PqUpgradesTotal.toOk` or `PqUpgradesOk.of_draws` gives it.
    (pqOk : PqUpgradesOk config checks forked (slot.toNat - forked.state.slot.toNat))
    -- From PQ, each epoch end meets the supply premise at the run's orbit scale.
    (supply : PqEpochsSupply config checks budget orbit
      ((start.chainTop preset (BlockStep.orbitOnly orbit) epochs).orbitScale config) forked
      (slot.toNat - forked.state.slot.toNat)) :
    ∃ after, processSlotsAcross config checks forked slot = .ok after ∧
      RunHolds config start orbit budget (getCurrentEpoch forked.state).toNat after.state := by
  have ahead := UInt64.lt_iff_toNat_lt.mp later
  obtain ⟨after, afterOk, afterHolds⟩ := advanceSlotsAcross_exists_ok_of_run conditions fits
    holds (by rwa [Nat.add_sub_cancel' ahead.le]) signers delays draws available sized limit pqOk
    supply
  refine ⟨after, ?_, afterHolds⟩
  have ensured : ensure (forked.state.slot < slot)
      (TransitionError.slotNotAfter slot forked.state.slot) = .ok () := ensure_ok_iff.mpr later
  simp only [processSlotsAcross, ensured, bind, Except.bind]
  exact afterOk

/-- The top of a run with no block raises the supply by the orbit's allowance of each epoch. -/
theorem RunStart.chainTop_orbitOnly (start : RunStart) (preset : Preset) (orbit epochs : Nat) :
    start.chainTop preset (BlockStep.orbitOnly orbit) epochs =
      { start with supply := start.supply + (epochs + 1 + 1) * orbit } := by
  cases start
  simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks,
    BlockStep.orbitOnly, BlockStep.zero, ChainSpend.add_deposits, ChainSpend.add_load,
    Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  rfl

/-- On mainnet the conditions of a run with no block hold for `2.25 * 10^6` epochs.

The run may issue the orbit up to 7 ETH in each epoch.

More would exceed the budget's ratio over that many epochs.

The room of the supply is about `1.7 * 10^16` Gwei. -/
theorem runChainConditions_mainnet {startEpoch orbit : Nat} (early : startEpoch ≤ 2 ^ 40)
    (orbitLe : orbit ≤ 7 * 10 ^ 9) :
    ChainConditions Preset.mainnet Config.mainnet (RunStart.mainnet startEpoch)
      (BlockStep.orbitOnly orbit) (2 ^ 57) 2250000 (startEpoch + 2250000) := by
  have run := runConditions_mainnet early
  have root : Nat.sqrt (2 ^ 57) = 379625062 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have top := (RunStart.mainnet startEpoch).chainTop_orbitOnly Preset.mainnet orbit 2250000
  have factor : Preset.mainnet.BASE_REWARD_FACTOR.toNat = 64 := by decide
  have quotient : Preset.mainnet.HYSTERESIS_QUOTIENT.toNat = 4 := by decide
  have downward : Preset.mainnet.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat = 1 := by decide
  have supply : (RunStart.mainnet startEpoch).supply = 36 * 10 ^ 15 := rfl
  refine ⟨?_, run.firstStart, consolidationFits_mainnet startEpoch, ?_⟩
  · rw [top]
    refine { run with supplyRatio := ?_, supplyRoom := ?_, pqSupplyRoom := ?_ }
    · simp only [Preset.epochIssuanceBeforeAltair, root, factor, quotient, downward, supply]
      omega
    · simp only [Preset.epochIssuanceBeforeAltair, Preset.epochIssuance, root, factor, supply]
      omega
    · simp only [Preset.epochIssuanceBeforeAltair, root, factor, supply]
      omega
  · rw [top]
    simp only [Preset.epochIssuanceBeforeAltair, root, BlockStep.orbitOnly, factor, supply]
    omega

/-- On mainnet, every slot advance within `2.25 * 10^6` epochs succeeds from a bounded state.

The bounds alone hold for that many epochs, about 27 years.

From PQ each epoch may issue the orbit up to `orbit` Gwei, at most 7 ETH, beyond the issuance.

Each epoch end meets the supply premise at that allowance.

The run takes its hypotheses on the states it reaches. -/
theorem processSlotsAcross_exists_ok_mainnet {forked : ForkedBeaconState Preset.mainnet}
    -- The epoch of the state is at most `2^40`.
    {slot : Slot} {orbit : Nat} (early : (getCurrentEpoch forked.state).toNat ≤ 2 ^ 40)
    -- The orbit's allowance in each epoch is at most 7 ETH.
    (orbitLe : orbit ≤ 7 * 10 ^ 9)
    -- The state keeps the facts of a run from its epoch, with the mainnet bounds at the start.
    --
    -- The budget of effective balances is `2^57` Gwei.
    (holds : RunHolds Config.mainnet (RunStart.mainnet (getCurrentEpoch forked.state).toNat)
      orbit (2 ^ 57) (getCurrentEpoch forked.state).toNat forked.state)
    (later : forked.state.slot < slot)
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      (getCurrentEpoch forked.state).toNat + 2250000)
    (signers : SignersEarly Config.mainnet checks forked (slot.toNat - forked.state.slot.toNat))
    -- From Electra, a run of empty slots leaks.
    --
    -- Within about `7.7 * 10^5` epochs no validator stays at the cap of the draw.
    --
    -- The hypothesis on the draws asks only that each draw ends on a list with entries.
    --
    -- That needs no validator at the cap.
    --
    -- So a leak alone does not break it.
    (draws : DrawsEndOfCandidates Config.mainnet checks forked
      (slot.toNat - forked.state.slot.toNat))
    -- From PQ, the draws have entries.
    (available : DrawsAvailableAtEnds Config.mainnet checks forked
      (slot.toNat - forked.state.slot.toNat))
    (sized : StatesSized Config.mainnet checks forked (slot.toNat - forked.state.slot.toNat))
    (limit : EpochLimitBeforeAltair forked (slot.toNat - forked.state.slot.toNat))
    -- From PQ, each epoch end meets the supply premise at an orbit scale of 2048.
    (supply : PqEpochsSupply Config.mainnet checks (2 ^ 57) orbit 2048 forked
      (slot.toNat - forked.state.slot.toNat)) :
    ∃ after, processSlotsAcross Config.mainnet checks forked slot = .ok after ∧
      RunHolds Config.mainnet (RunStart.mainnet (getCurrentEpoch forked.state).toNat) orbit
        (2 ^ 57) (getCurrentEpoch forked.state).toNat after.state := by
  -- The top of the run has the load of its start, `2^22`, so the scale is 2048.
  have scale : ((RunStart.mainnet (getCurrentEpoch forked.state).toNat).chainTop Preset.mainnet
      (BlockStep.orbitOnly orbit) 2250000).orbitScale Config.mainnet = 2048 := by
    simp only [RunStart.orbitScale, RunStart.chainTop, RunStart.spend, RunStart.afterChain,
      RunStart.afterBlocks, RunStart.mainnet, BlockStep.orbitOnly, BlockStep.zero]
    decide
  exact processSlotsAcross_exists_ok_of_run (runChainConditions_mainnet early orbitLe)
    (Nat.le_refl _) holds later within signers Config.upgradeDelayFits_mainnet draws available
    sized limit (PqUpgradesOk.mainnet checks forked _) (scale ▸ supply)

/-! ## A start that meets the facts -/

/-- The empty state at genesis, before any deposit, keeps the facts of a run from its epoch.

It meets any bounds at the start and any budget, since it has no validator and no balance. -/
theorem runHolds_emptyGenesisState {fork : Fork} (before : fork < .altair) (start : RunStart)
    (orbit budget : Nat) (genesisTime : UInt64) (eth1BlockHash : Hash32) (depositCount : UInt64)
    (bodyRoot : Root) :
    RunHolds config start orbit budget 0 (emptyGenesisState (preset := preset) config before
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
      -- The registry is empty, so nothing has been charged.
      charged := ⟨0, 0, ChainCharge.zero
        (by simp [balanceSum, pendingDepositSum, emptyGenesisState, notElectra])
        (by simp [slashedBalanceSum, emptyGenesisState])
        (emptyGenesisState_invariant before _ _ _ _).balancesMatch
        (by simp [effectiveBalanceSum, emptyGenesisState])⟩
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
      setsSized := .of_lt (Nat.lt_trans before (by decide)) _ }
  · exact ⟨rfl, fun altair => (notAltair altair).elim, fun altair => (notAltair altair).elim,
      fun _ member => by simp [emptyGenesisState] at member,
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
    fun electra => (notElectra electra).elim,
    fun pq => (notElectra (Nat.le_trans (by decide) pq)).elim,
    fun pq => (notElectra (Nat.le_trans (by decide) pq)).elim⟩
  all_goals simp [balanceSum, pendingDepositSum, effectiveBalanceSum, registryLoad,
    slashedBalanceSum, emptyGenesisState, notElectra, RunStart.afterChain, RunStart.afterBlocks]

/-- Before the Altair fork epoch, no upgrade is due from Phase 0. -/
private theorem upgradeDue_phase0 {state : BeaconState preset .phase0}
    (before : state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat < config.ALTAIR_FORK_EPOCH.toNat) :
    upgradeDue config (⟨.phase0, state⟩ : ForkedBeaconState preset) = false := by
  simp only [upgradeDue, Config.nextFork, Option.any_some, Bool.and_eq_false_iff,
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
    before (RunStart.mainnet 0) 0 (2 ^ 57) genesisTime eth1BlockHash depositCount bodyRoot
  obtain ⟨after, computed, -⟩ := processSlotsAcross_exists_ok_mainnet (checks := checks)
    (forked := ⟨.phase0, emptyGenesisState Config.mainnet before genesisTime eth1BlockHash
      depositCount bodyRoot⟩) (slot := slot)
    (by rw [epoch]; exact Nat.zero_le _) (Nat.zero_le _) (by rw [epoch]; exact holds)
    (UInt64.lt_iff_toNat_lt.mpr (by rw [slot0]; exact later))
    (by rw [epoch]; change slot.toNat / 32 ≤ 0 + 2250000; omega)
    (by rw [slot0, Nat.sub_zero]; exact signers)
    (by
      rw [slot0, Nat.sub_zero]
      exact DrawsEndOfCandidates.of_drawsEnd (draws.drawsEnd fun fork => (drawFits_presets fork).1))
    -- The run stays at Phase 0, so it draws nothing from an attesting set.
    (fun steps short reached reachedOk _ _ _ => by
      obtain ⟨ended, rfl, -⟩ := advanceSlotsAcross_phase0 steps (by
        rw [slot0, Nat.zero_add]
        change steps / 32 < 74240
        omega) reachedOk
      exact PqDrawsAvailable.of_lt (by decide : Fork.phase0 < Fork.pq) _)
    (by rw [slot0, Nat.sub_zero]; exact sized)
    (by rw [slot0, Nat.sub_zero]; exact limit)
    -- No epoch end of the run is at PQ.
    (fun steps short reached reachedOk _ _ _ pq => by
      obtain ⟨ended, rfl, -⟩ := advanceSlotsAcross_phase0 steps (by
        rw [slot0, Nat.zero_add]
        change steps / 32 < 74240
        omega) reachedOk
      exact absurd pq (by decide : ¬ Fork.pq ≤ Fork.phase0))
  exact ⟨after, computed⟩

end EthLib.Consensus
