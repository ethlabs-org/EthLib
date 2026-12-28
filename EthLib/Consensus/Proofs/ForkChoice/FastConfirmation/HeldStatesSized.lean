module

public import EthLib.Consensus.Proofs.Transition.Totality.BuilderRegistrations
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun
public import EthLib.Consensus.Proofs.Transition.Totality.StatesSized

/-!
# Proofs: the states that a held honest state reaches are sized

`ChainHolds.sized` proves `SszType.Sized` for a PQ state of a chain, from its run bounds.

`ChainHolds.statesSized` gives `StatesSized` along a run of slots, which `advance` reads.

`Run.blockCount_le_headerSlot` bounds the blocks of a run by the rise of the header slot.
-/

-- From Gloas, EIP-7688 makes ten lists of the state progressive, with no limit in their type.
--
-- A root mixes in the count of each one as a 256-bit word, so `Sized` asks each below `2^256`.

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}

/-- **From PQ, a state of a chain is sized.**

Each of its ten progressive lists has a count below `2^256`.

Its other fields have types that bound their counts. -/
theorem ChainHolds.sized [LawfulSszProjection (BeaconState preset fork)] {start : RunStart}
    {step : BlockStep} {budget epochs lastEpoch startEpoch blocks : Nat}
    {state : BeaconState preset fork}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (holds : ChainHolds config start step budget startEpoch blocks state)
    (counted : (getCurrentEpoch state).toNat ≤ startEpoch + epochs) (pq : .pq ≤ fork) :
    SszType.Sized state :=
  holds.sized_of_gloas conditions counted (Nat.le_trans (by decide) pq)
    -- From Izar a state holds no registration.
    fun heze => absurd (Nat.le_trans (by decide) pq) (Nat.not_le_of_lt heze.2)

/-- From PQ, the slot advances of a state of a chain keep the facts of the chain.

The advances stay within the chain's epochs, and each epoch end meets the open supply input. -/
theorem ChainHolds.of_advanceSlotsAcross_pq {checks : SignatureChecks} {start : RunStart}
    {step : BlockStep} {budget epochs lastEpoch startEpoch blocks : Nat}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch) (delays : config.UpgradeDelayFits)
    -- Each epoch end from Izar needs Izar's largest effective balance in whole increments.
    (izarAligned : IzarAlignment preset .pq) :
    ∀ (count : Nat) {forked : ForkedBeaconState preset}, .pq ≤ forked.fork →
      ChainHolds config start step budget startEpoch blocks forked.state →
      (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs →
      PqEpochSupplyOpen config checks budget step.epochOrbit forked count →
      ∀ reached, advanceSlotsAcross config checks count forked = .ok reached →
        .pq ≤ reached.fork ∧ ChainHolds config start step budget startEpoch blocks reached.state
  | 0, _, pq, holds, _, _, _, computed => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨pq, holds⟩
  | count + 1, forked, pq, holds, within, supply, reached, computed => by
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp computed
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp nextOk
    have nextSlot : next.state.slot.toNat = forked.state.slot.toNat + 1 := by
      rw [processUpgrades_slot upgraded]
      exact advanceSlot_slot advancedOk
    have nextPq : .pq ≤ next.fork :=
      Nat.le_trans pq (processUpgrades_fork_le (forked := ⟨forked.fork, advanced⟩) upgraded)
    -- From PQ the signers say nothing, and the epoch end reads the open supply input.
    have nextHolds := ChainHolds.of_advanceSlotAcross conditions fits holds
      ((Nat.div_le_div_right (by omega)).trans within)
      (fun _ _ _ early => absurd pq (Nat.not_le_of_lt early))
      (fun boundary cached cachedOk pq' =>
        supply 0 (Nat.succ_pos _) forked rfl boundary cached cachedOk pq')
      (fun _ _ => izarAligned (by decide)) (fun _ => delays)
      -- A slot from PQ starts past the upgrade that crosses Izar.
      (fun early => absurd (Nat.le_trans (by decide) pq) (Nat.not_le_of_lt early)) nextOk
    refine ChainHolds.of_advanceSlotsAcross_pq conditions fits delays izarAligned count nextPq
      nextHolds (by rw [nextSlot, Nat.add_assoc, Nat.add_comm 1 count]; exact within) ?_ reached
      rest
    intro steps below later laterOk
    refine supply (steps + 1) (by omega) later ?_
    simp only [advanceSlotsAcross, nextOk, bind, Except.bind]
    exact laterOk

/-- **From PQ, the states that a run of slots from a state of a chain reaches are sized.**

The run stays within the chain's epochs, and each epoch end meets the open supply input. -/
theorem ChainHolds.statesSized [∀ fork, LawfulSszProjection (BeaconState preset fork)]
    {checks : SignatureChecks} {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch startEpoch blocks count : Nat} {state : BeaconState preset fork}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch) (delays : config.UpgradeDelayFits)
    -- Each epoch end from Izar needs Izar's largest effective balance in whole increments.
    (izarAligned : IzarAlignment preset .pq)
    (holds : ChainHolds config start step budget startEpoch blocks state) (pq : .pq ≤ fork)
    (within : (state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    (supply : PqEpochSupplyOpen config checks budget step.epochOrbit ⟨fork, state⟩ count) :
    StatesSized config checks ⟨fork, state⟩ count := by
  intro steps below reached reachedOk _
  have reachedSlot := advanceSlotsAcross_slot steps reachedOk
  simp only at reachedSlot
  obtain ⟨reachedPq, reachedHolds⟩ := ChainHolds.of_advanceSlotsAcross_pq conditions fits delays
    izarAligned steps pq holds ((Nat.div_le_div_right
      (show state.slot.toNat + steps ≤ state.slot.toNat + count by omega)).trans within)
    (fun later lower => supply later (by omega)) reached reachedOk
  refine reachedHolds.sized conditions ?_ reachedPq
  rw [getCurrentEpoch_toNat, reachedSlot]
  exact (Nat.div_le_div_right (by omega)).trans within

/-- **From Gloas, the blocks of a run are at most the rise of the slot of the latest header.**

Each block raises that slot by at least one, and each slot keeps it.

So the header slot at the start plus the blocks is at most the header slot at the end. -/
theorem Run.blockCount_le_headerSlot {checks : SignatureChecks}
    {first last : ForkedBeaconState preset} (gloas : .glamsterdam ≤ first.fork)
    (run : Run config checks first last) :
    first.state.latestBlockHeader.slot.toNat + run.blockCount ≤
      last.state.latestBlockHeader.slot.toNat := by
  suffices both : .glamsterdam ≤ last.fork ∧
      first.state.latestBlockHeader.slot.toNat + run.blockCount ≤
        last.state.latestBlockHeader.slot.toNat from both.2
  induction run with
  | nil => exact ⟨gloas, by simp [Run.blockCount]⟩
  | snoc pre step held =>
    obtain ⟨middleGloas, counted⟩ := held
    cases step with
    | slot ok =>
      obtain ⟨nextGloas, same⟩ := advanceSlotAcross_headerSlot middleGloas ok
      refine ⟨nextGloas, ?_⟩
      simp only [Run.blockCount, same]
      exact counted
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have rise := (processBlock_lists middleGloas blockRun.processedOk).2
      refine ⟨middleGloas, ?_⟩
      simp only [Run.blockCount, ApplySignedBlockRun.result] at counted ⊢
      omega

end EthLib.Consensus
