module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreWindow

/-!
# Proofs: the core turnover of a window up to a horizon

From PQ the direct-safety drift reads the core.

`CoreWindow` bounds what the updates of a near window remove from the source's voters.

This file reads the same run reserves up to any horizon.

Each update spends the entry budget it opens with, so the budget left at its end opens the next.

So one update's bound keeps both budgets, and their sum over a window telescopes.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork}

/-- An update input that a run from the source reaches by the epoch `high`.

`UpdateInputWithin` is the near window, `high = epoch source + 2`. -/
def UpdateInputUpTo (config : Config) (checks : SignatureChecks)
    (source update : BeaconState preset fork) (high : ℕ) : Prop :=
  ∃ (state : BeaconState preset fork) (slotRun : AdvanceSlotRun config checks state) (next : _),
    Nonempty (Run config checks ⟨fork, source⟩ ⟨fork, state⟩) ∧
    (getCurrentEpoch state).toNat ≤ high ∧
    processEpoch config checks slotRun.cached = .ok slotRun.epoched ∧
    EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesBefore .attestingSetUpdate) slotRun.cached update ∧
    EpochStage.action config checks .attestingSetUpdate update = .ok next

/-- An assumption on the runs from a source: each update by `high` has at most `churn` churn. -/
def RunCoreChurnUpTo (config : Config) (checks : SignatureChecks)
    (source : BeaconState preset fork) (high churn : ℕ) : Prop :=
  ∀ update, UpdateInputUpTo config checks source update high →
    ∀ limit, getCoreEntryChurnLimit config update = .ok limit → limit.toNat ≤ churn

/-- An assumption on the runs from a source: core stake leaving the candidates at each update.

At an update by `high` it is at most the update's `departed` share.

The share is a function of the update's epoch, so the window sums it.

It asks only of an update where no honest validator is slashed, as `RunCoreDepartedWithin` does. -/
def RunCoreDepartedUpTo (config : Config) (checks : SignatureChecks) (J : Set ValidatorIndex)
    (source : BeaconState preset fork) (high : ℕ) (departed : ℕ → ℕ) : Prop :=
  ∀ update, UpdateInputUpTo config checks source update high →
    (∀ v ∈ J, (slashedFlagAt update v.toNat).getD false = false) →
    ∀ (pq : .pq ≤ fork) (previous : AttestingSet preset),
      getAttestingSet update pq (getCurrentEpoch update + 1) = .ok previous →
      stake (effectiveBalanceNat update)
          (previous.core.data.toList.toFinset.filter
            (leftCandidates update (getCurrentEpoch update + 2) · = true)) ≤
        departed (getCurrentEpoch update).toNat

/-- An assumption on the runs from a source: its window voters lose at most `fall` by each update.

It reads the update inputs up to `high` where no honest validator is slashed. -/
def RunUpdateFallUpTo (config : Config) (checks : SignatureChecks) (J : Set ValidatorIndex)
    (source : BeaconState preset fork) (high fall : ℕ) : Prop :=
  ∀ update, UpdateInputUpTo config checks source update high →
    (∀ v ∈ J, (slashedFlagAt update v.toNat).getD false = false) →
    balanceDrift source update (windowVoters source) ≤ fall

/-- An update input of a run from a source with sized sets reads sized sets. -/
theorem UpdateInputUpTo.sized {config : Config} {checks : SignatureChecks}
    {source update : BeaconState preset fork} {high : ℕ}
    (input : UpdateInputUpTo config checks source update high)
    (sized : AttestingSetsSized config source) : AttestingSetsSized config update := by
  obtain ⟨_, slotRun, _, ⟨run⟩, -, -, head, -⟩ := input
  exact (run.attestingSetsSized sized).of_stagesBefore slotRun head

/-- An update input of a run from a source whose sets repeat no member reads such sets. -/
theorem UpdateInputUpTo.nodup {config : Config} {checks : SignatureChecks}
    {source update : BeaconState preset fork} {high : ℕ}
    (input : UpdateInputUpTo config checks source update high)
    (nodup : AttestingSetsNodup source) : AttestingSetsNodup update := by
  obtain ⟨_, slotRun, _, ⟨run⟩, -, -, head, -⟩ := input
  exact (run.attestingSetsNodup nodup).of_stagesBefore slotRun head

/-- One update up to the horizon removes from the source's voters at most what its budget allows.

The bound keeps the entry budget it opens with and the one it leaves.

Its share is that opening, its churn, twice its departed stake and the fall. -/
theorem UpdateInputUpTo.removed_carry_le {config : Config} {checks : SignatureChecks}
    -- Seeds are fixed one epoch ahead, and the fork is PQ.
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (pq : .pq ≤ fork)
    {source update : BeaconState preset fork} {high : ℕ}
    -- A run from the source reaches the update by `high`.
    (input : UpdateInputUpTo config checks source update high)
    {churn fall : ℕ} {departed : ℕ → ℕ} {J : Set ValidatorIndex}
    -- Each update by `high` has a churn of at most `churn`.
    (churns : RunCoreChurnUpTo config checks source high churn)
    -- At each of them, the core stake that left the candidates is at most its share.
    (departs : RunCoreDepartedUpTo config checks J source high departed)
    -- At each of them, the source's window voters have lost at most `fall`.
    (falls : RunUpdateFallUpTo config checks J source high fall)
    -- No honest validator is slashed at the update.
    (clean : ∀ v ∈ J, (slashedFlagAt update v.toNat).getD false = false)
    -- The source's attesting sets are within their sizes and repeat no member.
    (sized : AttestingSetsSized config source) (nodup : AttestingSetsNodup source) :
    -- The update writes the set of two epochs later, and removes at most the bound from the voters.
    ∃ (after : BeaconState preset fork) (previous written : AttestingSet preset),
      EpochStage.action config checks .attestingSetUpdate update = .ok after ∧
      getAttestingSet update pq (getCurrentEpoch update + 1) = .ok previous ∧
      getAttestingSet after pq (getCurrentEpoch update + 2) = .ok written ∧
      (getCurrentEpoch update).toNat + 2 < 2 ^ 64 ∧
      ∀ S : Finset ValidatorIndex, S ⊆ windowVoters source →
        (∀ v ∈ S, v ∈ previous.core.data.toList) →
        stake (fun v => balanceAt source v.toNat) (S.filter (· ∉ written.core.data.toList)) +
            (after.coreEntryBalance pq).toNat ≤
          (update.coreEntryBalance pq).toNat + churn +
            2 * departed (getCurrentEpoch update).toNat + fall := by
  have kept := input
  obtain ⟨-, -, next, -, -, -, -, actionOk⟩ := kept
  have edge := EpochStage.action_cases.mp actionOk
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  obtain ⟨previousEpoch, epoch, previous, written, previousNat, epochNat, previousOk, writtenOk,
    -, removed⟩ := processAttestingSetUpdate_removed lookahead edge (churns update input)
      (input.sized sized) (input.nodup nodup)
  have fits : (getCurrentEpoch update).toNat + 2 < 2 ^ 64 := by
    have := epoch.toNat_lt
    omega
  -- The epochs it reads and writes are the current one plus one and plus two.
  have previousEq : previousEpoch = getCurrentEpoch update + 1 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_one, previousNat, Nat.mod_eq_of_lt (by omega)]
  have epochEq : epoch = getCurrentEpoch update + 2 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, epochNat, show (2 : UInt64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  subst previousEq epochEq
  refine ⟨next, previous, written, actionOk, previousOk, writtenOk, fits,
    fun S voters inside => ?_⟩
  have bound := removed S inside
  have gone := departs update input clean pq previous previousOk
  -- The voters of `S` that left the candidates are departed core stake.
  have leftLe : stake (effectiveBalanceNat update)
      (S.filter (leftCandidates update (getCurrentEpoch update + 2) · = true)) ≤
      stake (effectiveBalanceNat update) (previous.core.data.toList.toFinset.filter
        (leftCandidates update (getCurrentEpoch update + 2) · = true)) :=
    Finset.sum_le_sum_of_subset fun v member => by
      obtain ⟨inS, gone⟩ := Finset.mem_filter.mp member
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (inside v inS), gone⟩
  have carried := stake_le_add_drift source update (S.filter (· ∉ written.core.data.toList))
  have dropped := (balanceDrift_mono source update
    ((Finset.filter_subset (· ∉ written.core.data.toList) S).trans voters)).trans
      (falls update input clean)
  have weights : stake (effectiveBalanceNat source) (S.filter (· ∉ written.core.data.toList)) =
      stake (fun v => balanceAt source v.toNat) (S.filter (· ∉ written.core.data.toList)) := by
    unfold stake
    exact Finset.sum_congr rfl fun v _ => effectiveBalanceNat_eq_balanceAt source v
  omega

end EthLib.Consensus.Models.Network
