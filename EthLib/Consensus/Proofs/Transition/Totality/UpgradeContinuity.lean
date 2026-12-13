module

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

end EthLib.Consensus
