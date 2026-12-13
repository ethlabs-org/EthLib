module

public import EthLib.Consensus.Proofs.Transition.Schedule
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun

/-!
# Proofs: a run of slots across the upgrade to PQ, through the epochs after it

A run of slots of a chain succeeds across the upgrade to PQ and the PQ epoch ends after it.

Its states keep the facts of the chain (`ChainHolds`), the invariants that each later proof reads.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **A run of slots of a chain succeeds across the upgrade to PQ and the epoch ends after it.**

The upgrade succeeds under `PqUpgradesDrawEnd`, which holds `PqUpgradeReady` on the merged state.

Its sets give each slot of its epoch and the next a member when the orbit fills the slots.

Each later epoch end draws for an epoch that the upgrade does not cover (spec 196f71028).

Exits booked before the fork still apply, so the run carries the candidate floor of those epochs.

The draws with lists that are not empty end, an assumption about the hash. -/
theorem ChainHolds.processSlotsAcross_exists_ok_of_candidates
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {step : BlockStep} {budget epochs lastEpoch startEpoch blocks : Nat}
    {forked : ForkedBeaconState preset} {slot : Slot}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch) (delays : config.UpgradeDelayFits)
    (pq : PqUpgradePreset preset config)
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (debt : ForkedBuilderDebtCovered forked)
    (later : forked.state.slot < slot)
    (within : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    (signers : SignersAtEnds config checks forked (slot.toNat - forked.state.slot.toNat))
    -- Each due upgrade to PQ meets its draws, with `PqUpgradeReady` on the merged state.
    (upgrades : PqUpgradesDrawEnd config checks forked (slot.toNat - forked.state.slot.toNat))
    -- At each epoch end, `SLOTS_PER_EPOCH` candidates in the epoch it draws for: liveness.
    (floor : CandidatesFillAtEnds config checks forked (slot.toNat - forked.state.slot.toNat))
    -- The draws end once their lists are not empty: an assumption about the hash.
    (draws : DrawsEndOfCandidates config checks forked (slot.toNat - forked.state.slot.toNat))
    (sized : StatesSized config checks forked (slot.toNat - forked.state.slot.toNat))
    (limit : EpochLimitBeforeAltair forked (slot.toNat - forked.state.slot.toNat))
    (pqEpochs : PqEpochsOpen config checks start step budget epochs forked
      (slot.toNat - forked.state.slot.toNat)) :
    ∃ after, processSlotsAcross config checks forked slot = .ok after ∧
      ChainHolds config start step budget startEpoch blocks after.state := by
  -- The longest seed lookahead exceeds the shortest, and an epoch has slots.
  have lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.MAX_SEED_LOOKAHEAD.toNat := by
    have := conditions.run.ring.seedRoom
    omega
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := conditions.run.slots
    omega
  exact holds.processSlotsAcross_exists_ok conditions fits delays later within signers
    (DrawsEnd.of_candidates lookahead positive pq.orbit floor draws) sized limit
    (PqUpgradesOk.of_draws pq debt upgrades) pqEpochs


/-- **A run from a Heze state through the end of `F + 1`, for the first epoch `F` of PQ.**

Each state that it reaches in `F` or `F + 1`, or at the first slot of `F + 2`, is at PQ.

Each keeps the facts of the chain, so the upgrade and the epoch ends of `F` and `F + 1` succeed.

The inputs are those of `ChainHolds.processSlotsAcross_exists_ok_of_candidates`, to `F + 2`. -/
theorem ChainHolds.processSlotsAcross_upgradeToPq
    [∀ fork, Serialization.Ssz.LawfulSszProjection (BeaconState preset fork)]
    [NeZero preset.SLOTS_PER_HISTORICAL_ROOT.toNat]
    [NeZero preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat]
    [NeZero preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat]
    {start : RunStart} {step : BlockStep} {budget epochs lastEpoch startEpoch blocks : Nat}
    {pre : BeaconState preset .hegota}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch) (delays : config.UpgradeDelayFits)
    (pq : PqUpgradePreset preset config) (ordered : config.ForkEpochsOrdered)
    (on : OnSchedule config (⟨.hegota, pre⟩ : ForkedBeaconState preset))
    (holds : ChainHolds config start step budget startEpoch blocks pre)
    (debt : ForkedBuilderDebtCovered (⟨.hegota, pre⟩ : ForkedBeaconState preset))
    -- The Heze state is before the first slot of `F`, and the chain's epochs reach `F + 2`.
    (before : pre.slot.toNat < config.PQ_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat)
    (within : config.PQ_FORK_EPOCH.toNat + 2 ≤ startEpoch + epochs)
    -- The inputs, over the slots up to the first slot of `F + 2`.
    (signers : SignersAtEnds config checks ⟨.hegota, pre⟩
      ((config.PQ_FORK_EPOCH.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat))
    (upgrades : PqUpgradesDrawEnd config checks ⟨.hegota, pre⟩
      ((config.PQ_FORK_EPOCH.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat))
    (floor : CandidatesFillAtEnds config checks ⟨.hegota, pre⟩
      ((config.PQ_FORK_EPOCH.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat))
    (draws : DrawsEndOfCandidates config checks ⟨.hegota, pre⟩
      ((config.PQ_FORK_EPOCH.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat))
    (sized : StatesSized config checks ⟨.hegota, pre⟩
      ((config.PQ_FORK_EPOCH.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat))
    (pqEpochs : PqEpochsOpen config checks start step budget epochs ⟨.hegota, pre⟩
      ((config.PQ_FORK_EPOCH.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat)) :
    ∀ slot : Slot,
      config.PQ_FORK_EPOCH.toNat * preset.SLOTS_PER_EPOCH.toNat ≤ slot.toNat →
      slot.toNat ≤ (config.PQ_FORK_EPOCH.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat →
      ∃ after, processSlotsAcross config checks ⟨.hegota, pre⟩ slot = .ok after ∧
        after.fork = .pq ∧ ChainHolds config start step budget startEpoch blocks after.state := by
  intro slot first last
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := conditions.run.slots
    omega
  have later : pre.slot < slot := UInt64.lt_iff_toNat_lt.mpr (by omega)
  -- Each input over the longer run holds over the shorter one.
  have shorter : slot.toNat - pre.slot.toNat ≤
      (config.PQ_FORK_EPOCH.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat - pre.slot.toNat := by
    omega
  have slotWithin : slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs := by
    have := (Nat.div_le_div_right (c := preset.SLOTS_PER_EPOCH.toNat) last)
    rw [Nat.mul_div_cancel _ positive] at this
    omega
  obtain ⟨after, ok, afterHolds⟩ := holds.processSlotsAcross_exists_ok_of_candidates
    (forked := ⟨.hegota, pre⟩) conditions fits delays pq debt later slotWithin
    (fun steps lt => signers steps (lt.trans_le shorter))
    (fun steps lt => upgrades steps (lt.trans_le shorter))
    (fun steps lt => floor steps (lt.trans_le shorter))
    (fun steps lt => draws steps (lt.trans_le shorter))
    (fun steps lt => sized steps (lt.trans_le shorter))
    (fun early => absurd (show Fork.hegota < Fork.altair from early) (by decide))
    (fun steps lt => pqEpochs steps (lt.trans_le shorter))
  refine ⟨after, ok, ?_, afterHolds⟩
  -- The run stays on the schedule, and its last slot is in `F` or later.
  have scheduled := processSlotsAcross_onSchedule ordered on ok
  have reached : after.state.slot = slot := by
    simp only [processSlotsAcross, bind_ok_iff, ensure_ok_iff] at ok
    obtain ⟨_, _, advanced⟩ := ok
    apply UInt64.toNat_inj.mp
    rw [advanceSlotsAcross_slot _ advanced]
    simp only
    omega
  rw [scheduled, Config.forkAtEpoch_eq_pq_iff, reached, UInt64.le_iff_toNat_le]
  simp only [computeEpochAtSlot, UInt64.toNat_div]
  exact (Nat.le_div_iff_mul_le positive).mpr first

end EthLib.Consensus
