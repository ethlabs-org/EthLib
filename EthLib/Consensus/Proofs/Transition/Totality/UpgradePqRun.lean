module

public import EthLib.Consensus.Proofs.Transition.Totality.RunStep
public import EthLib.Consensus.Proofs.Transition.Totality.UpgradeNext
public import EthLib.Consensus.Proofs.Transition.Totality.UpgradeIzar1880Run
import EthLib.Consensus.Proofs.Transition.Totality.Consolidations
import Std.Data.TreeSet.Lemmas

/-!
# The direct Izar upgrade on a run

The run bounds give the arithmetic facts. The chain from Phase 0 supplies the queue indices.

Registration and the end of the weighted draws remain separate inputs.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config}

/-- The index of each registration that the upgrade reads is a registered index. -/
theorem pqRegisteredIndices_contains {pre : BeaconState preset .hegota}
    {r : ValidatorPQRegistration}
    (member : r ∈ getValidatorPqRegistrations pre) :
    (pqRegisteredIndices pre).contains r.validatorIndex.toNat = true := by
  -- A fold of insertions holds its start and the key of each item.
  have grows : ∀ (items : List ValidatorPQRegistration) (start : Std.TreeSet Nat),
      (r.validatorIndex.toNat ∈ start ∨ r ∈ items) →
        r.validatorIndex.toNat ∈
          items.foldl (fun (keys : Std.TreeSet Nat) x => keys.insert x.validatorIndex.toNat)
            start := by
    intro items
    induction items with
    | nil =>
      intro start held
      simpa using held
    | cons x rest ih =>
      intro start held
      apply ih
      rcases held with old | listed
      · exact .inl (Std.TreeSet.mem_insert.mpr (.inr old))
      · rcases List.mem_cons.mp listed with rfl | later
        · exact .inl Std.TreeSet.mem_insert_self
        · exact .inr later
  unfold pqRegisteredIndices
  rw [← Array.foldl_toList]
  exact Std.TreeSet.contains_iff_mem.mpr (grows _ ∅ (.inr (Array.mem_toList_iff.mpr member)))

/-- The cap and orbit bounds used only when a run crosses into Izar. -/
structure IzarUpgradeBounds (preset : Preset) (config : Config) : Prop where
  electra : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR
  small : preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat < 2 ^ 63
  orbit : preset.SLOTS_PER_EPOCH.toNat ≤ config.ORBIT_SIZE.toNat

theorem IzarUpgradeBounds.mainnet : IzarUpgradeBounds Preset.mainnet Config.mainnet :=
  ⟨by decide, by decide, by decide⟩

theorem IzarUpgradeBounds.minimal : IzarUpgradeBounds Preset.minimal Config.minimal :=
  ⟨by decide, by decide, by decide⟩

/-- The facts about the old state and preset that the direct upgrade reads. -/
def IzarUpgradeContext (config : Config) (pre : BeaconState preset .hegota) : Prop :=
  Izar1880RunFacts config pre ∧ Izar1880PresetFacts preset config

/-- A chain from genesis supplies the indices by `upgradeIndicesInside_of_steps`.

A run from an arbitrary checkpoint must establish them separately at the due Heze state. -/
theorem IzarUpgradeContext.of_run {pre : BeaconState preset .hegota}
    {start : RunStart} {budget epochs lastEpoch elapsed : Nat}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed pre) (counted : elapsed ≤ epochs)
    (ended : (getCurrentEpoch pre).toNat ≤ lastEpoch) (shaped : Shaped pre)
    (finalized : PqFinalizedNotAhead pre) (indices : UpgradeIndicesInside pre)
    (bounds : IzarUpgradeBounds preset config) : IzarUpgradeContext config pre := by
  have load : pre.validators.data.size + (pre.pendingDeposits (by decide)).data.size ≤
      start.load := by
    have := holds.load
    simpa [registryLoadFactor, registryLoad] using! this
  have slotRoom := conditions.slotRoom
  have epochRoom := conditions.epochRoom
  have delayRoom := conditions.pqDelayRoom
  have slots := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat
    (show (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤
      lastEpoch + preset.MIN_SEED_LOOKAHEAD.toNat + 2 by omega)
  refine ⟨{
    finalized := finalized.finalizedSlot_lt
    few := load.trans conditions.load.2.2
    room := load.trans conditions.load.1
    supply := by
      have := holds.supply
      have := conditions.supplyRoom
      have := Nat.mul_le_mul_right (preset.epochIssuanceBeforeAltair budget) counted
      have : pendingDepositSum pre = pendingAmount (pre.pendingDeposits (by decide)).data.toList :=
        rfl
      omega
    flags := shaped.participationMatches
    scores := shaped.inactivityScoresMatch
    leftoverDelay := by
      have := conditions.exitRoom
      have := conditions.firstStart
      -- The exit ceiling grows by at least one for each epoch.
      have := Nat.le_mul_of_pos_right epochs
        (show 0 < start.exitStep preset budget from Nat.succ_pos _)
      unfold RunStart.ceilingAt at *
      omega
    effective := by
      change effectiveBalanceSum pre < _
      have := holds.effective_le conditions counted
      have := conditions.tripled
      omega
    capped := by
      intro v member
      have cap : v.effectiveBalance ≤ getMaxEffectiveBalance preset v := shaped.capped v member
      unfold getMaxEffectiveBalance at cap
      split at cap
      · exact cap
      · exact UInt64.le_trans cap conditions.caps.compounding
    balances := shaped.balancesMatch
    registrations := indices.registrations (by decide)
    payments := indices.payments (by decide)
    pairs := shaped.inside (by decide)
    partials := indices.partials (by decide)
    locked := indices.locked (by decide)
    delay := by omega
    seed := by omega
    slots := by omega
    committees := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ load))
      conditions.loadRoom.2.2 }, ?_⟩
  exact ⟨conditions.slots, conditions.ptcPq, conditions.caps.compounding, bounds.electra,
    bounds.small, conditions.positive.increment, conditions.positive.hysteresis,
    conditions.bands.1, conditions.bands.2, conditions.lookahead, conditions.ring.lookahead,
    conditions.ring.three, conditions.rounds, conditions.setFits, bounds.orbit⟩

end EthLib.Consensus
