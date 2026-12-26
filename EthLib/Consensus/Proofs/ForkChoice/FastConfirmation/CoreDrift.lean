module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreChain

/-!
# Proofs: the core turnover of a window up to a horizon

From PQ the direct-safety drift reads the core.

`CoreWindow` bounds what the updates of a near window remove from the source's voters.

This file bounds what each update displaces up to any horizon, from the core's spend.

A slashing alone does not remove a member, and a departure frees no budget.

So no term here charges the stake that departs.

The bound leaves out the members inactive at the epoch written.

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

/-- One update up to the horizon displaces of the source's voters at most half its budget.

The budget is the entry balance that it opens with and its churn, less the balance that it keeps.

A core member that the update drops was displaced, or is inactive at the epoch written.

The bound counts the displaced ones, slashed or not.

A departure frees no budget, and the statement leaves the inactive members out.

Carrying the stake to the source's weights costs the fall. -/
theorem UpdateInputUpTo.removed_carry_le {config : Config} {checks : SignatureChecks}
    -- Seeds are fixed one epoch ahead.
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (pq : .pq ≤ fork)
    {source update : BeaconState preset fork} {high : ℕ}
    -- A run from the source reaches the update by `high`.
    (input : UpdateInputUpTo config checks source update high)
    {churn fall : ℕ} {J : Set ValidatorIndex}
    -- Each update by `high` has a churn of at most `churn`.
    (churns : RunCoreChurnUpTo config checks source high churn)
    -- At each of them, the source's window voters have lost at most `fall`.
    (falls : RunUpdateFallUpTo config checks J source high fall)
    -- No honest validator is slashed at the update.
    (clean : ∀ v ∈ J, (slashedFlagAt update v.toNat).getD false = false)
    -- The source's attesting sets are within their sizes and repeat no member.
    (sized : AttestingSetsSized config source) (nodup : AttestingSetsNodup source) :
    -- The update succeeds, and writes the core of two epochs later.
    ∃ after : BeaconState preset fork,
      EpochStage.action config checks .attestingSetUpdate update = .ok after ∧
      updateWritten config pq update = heldCore pq after (getCurrentEpoch update + 2) ∧
      (getCurrentEpoch update).toNat + 2 < 2 ^ 64 ∧
      -- Take voters of the source in the core that it reads.
      ∀ S : Finset ValidatorIndex, S ⊆ windowVoters source → S ⊆ updateRead pq update →
        -- Twice the stake of those that it drops while active fits the budget and the fall.
        2 * stake (fun v => balanceAt source v.toNat) (S.filter fun v =>
              v ∉ updateWritten config pq update ∧
                isActiveAt update (getCurrentEpoch update + 2) v.toNat = true) +
            (after.coreEntryBalance pq).toNat ≤
          (update.coreEntryBalance pq).toNat + churn + 2 * fall := by
  obtain ⟨-, -, after, -, -, -, -, actionOk⟩ := id input
  have edge := EpochStage.action_cases.mp actionOk
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  obtain ⟨fits, writtenEq, -, -, spent, -⟩ := processAttestingSetUpdate_ledger lookahead edge
    (churns update input) (input.sized sized) (input.nodup nodup)
  refine ⟨after, actionOk, writtenEq, fits, fun S voters inside => ?_⟩
  set dropped := S.filter fun v => v ∉ updateWritten config pq update ∧
    isActiveAt update (getCurrentEpoch update + 2) v.toNat = true
  -- The walk displaced each of them.
  have popped : stake (effectiveBalanceNat update) dropped ≤ corePoppedAt config pq update :=
    stake_mono fun v member => by
      obtain ⟨inS, gone, active⟩ := Finset.mem_filter.mp member
      unfold updatePopped
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨inside inS, gone⟩, isActiveAt_eq_true_iff.mp active⟩
  have carried := stake_le_add_drift source update dropped
  have lost : balanceDrift source update dropped ≤ fall :=
    (balanceDrift_mono source update ((Finset.filter_subset _ S).trans voters)).trans
      (falls update input clean)
  have weights : stake (effectiveBalanceNat source) dropped =
      stake (fun v => balanceAt source v.toNat) dropped := by
    unfold stake
    exact Finset.sum_congr rfl fun v _ => effectiveBalanceNat_eq_balanceAt source v
  omega

end EthLib.Consensus.Models.Network
