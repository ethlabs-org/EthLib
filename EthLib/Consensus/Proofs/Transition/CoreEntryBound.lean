module

public import EthLib.Consensus.Proofs.AttestingSetUpdate
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Proofs.Transition.ValidatorStep
public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
public import EthLib.Consensus.Proofs.Transition.SetsKeptBlock
import EthLib.Consensus.Proofs.Transition.AttestingSetsCounted

/-!
# Proofs: the core entry budget stays within the largest PQ effective balance

From PQ the attesting-set update writes `core_entry_balance` (pq-cl `update_core`, spec
56c37e91b). This module proves that every step keeps it at most `MAX_EFFECTIVE_BALANCE_PQ`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Internal

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- From PQ, the core entry budget is at most the largest PQ effective balance. -/
def CoreEntryWithin (state : BeaconState preset fork) : Prop :=
  ∀ pq : .pq ≤ fork, (state.coreEntryBalance pq).toNat ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat

/-- Before PQ no budget is read. -/
theorem CoreEntryWithin.of_lt (before : fork < .pq) (state : BeaconState preset fork) :
    CoreEntryWithin state :=
  fun pq => absurd pq (Nat.not_le_of_lt before)

/-- From PQ, a read effective balance is at most the largest PQ one, when each is within its cap.
-/
theorem effectiveBalanceAt_le_pq (caps : CapOrder preset) (pq : .pq ≤ fork)
    {state : BeaconState preset fork} (capped : EffectiveBalancesCapped state)
    {index : ValidatorIndex} {balance : Gwei} (read : effectiveBalanceAt state index = .ok balance) :
    balance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := by
  unfold effectiveBalanceAt getValidator at read
  split at read
  · rename_i validator found
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at read
    subst read
    have top := (UInt64.le_iff_toNat_le.mp (capped validator (Array.mem_of_getElem? found))).trans
      (UInt64.le_iff_toNat_le.mp (capBoundAt_le_capMaxAt caps fork validator))
    simpa only [capMaxAt, pq, ↓reduceIte] using top
  · cases read

/-- The update of the core keeps a budget of at most the largest PQ effective balance, when each
effective balance it reads is.

In a leak the budget stops at that balance. Otherwise the entry loop keeps 0, or less than the
effective balance of the first entrant it does not admit. -/
theorem updateCore_coreEntry_le {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {candidates core : List ValidatorIndex}
    (computed : updateCore config state pq epoch candidates = .ok (after, core))
    (bounded : ∀ index balance, effectiveBalanceAt state index = .ok balance →
      balance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat) :
    (after.coreEntryBalance pq).toNat ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := by
  obtain ⟨previousEpoch, previousSet, left, -, -, -, -, cases⟩ := updateCore_budget computed
  rcases cases with ⟨-, -, leak⟩ | ⟨-, churn, budget, entrants, admitted, -, -, -, admittedOk, -⟩
  · rw [leak]
    exact Nat.min_le_right _ _
  · have admitted := admittedOk
    obtain ⟨entered, remaining, taken, steps, stopped⟩ := admitEntrants_budget admitted
    rcases stopped with ⟨-, zero⟩ | ⟨-, -, -, zero⟩ | ⟨head, balance, -, -, read, below, kept⟩
    · rw [zero]
      exact Nat.zero_le _
    · rw [zero]
      exact Nat.zero_le _
    · rw [kept]
      exact Nat.le_of_lt (Nat.lt_of_lt_of_le below (bounded head balance read))

/-- The attesting-set update keeps the budget within the largest PQ effective balance, when each
effective balance of the state is within its cap. -/
theorem processAttestingSetUpdate_coreEntry_le (caps : CapOrder preset)
    {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    (computed : processAttestingSetUpdate config state pq = .ok after)
    (capped : EffectiveBalancesCapped state) :
    (after.coreEntryBalance pq).toNat ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := by
  unfold processAttestingSetUpdate at computed
  obtain ⟨epoch, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, -, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  have bound := updateCore_coreEntry_le coreOk fun _ _ read =>
    effectiveBalanceAt_le_pq caps pq capped read
  exact bound

/-- The two stages after the update, the PTC window and the expiry of preregistrations, keep the
budget. -/
private theorem coreEntryBalance_of_tail {stage : EpochStage}
    (member : stage ∈ EpochStage.stagesAfter .attestingSetUpdate) {state after : BeaconState preset fork}
    (computed : EpochStage.action config checks stage state = .ok after) :
    after.coreEntryBalance = state.coreEntryBalance := by
  have edge := EpochStage.action_cases.mp computed
  cases stage <;> first
    | exact absurd member (by decide)
    | simp only [EpochStage.Edge] at edge
  · split at edge
    · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      rfl
    · rw [edge]
  · split at edge
    · rw [← edge]
      rfl
    · rw [edge]

/-- An epoch keeps the budget within the largest PQ effective balance, when each effective balance
is within its cap.

From PQ the update writes it from the effective balances alone, and the stages after it keep it. -/
theorem CoreEntryWithin.of_processEpoch (caps : CapOrder preset)
    {state after : BeaconState preset fork}
    (computed : processEpoch config checks state = .ok after)
    (capped : EffectiveBalancesCapped state) : CoreEntryWithin after := by
  intro pq
  obtain ⟨before, next, head, updated, tail⟩ := processEpoch_cut .attestingSetUpdate computed
  have cappedBefore : EffectiveBalancesCapped before := (CapStep.epochTrace head).capped capped
  have edge := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  have written := processAttestingSetUpdate_coreEntry_le caps edge cappedBefore
  have same : after.coreEntryBalance = next.coreEntryBalance :=
    tail.transport (fun a b => b.coreEntryBalance = a.coreEntryBalance) (fun _ => rfl)
      (fun {a b c : BeaconState preset fork} (one : b.coreEntryBalance = a.coreEntryBalance)
        (two : c.coreEntryBalance = b.coreEntryBalance) => two.trans one)
      (fun _ member _ _ ok => coreEntryBalance_of_tail member ok)
  rw [same]
  exact written

/-- A block keeps the budget. -/
theorem CoreEntryWithin.of_processBlock {engine : ExecutionEngine preset fork}
    {state after : BeaconState preset fork} {block : BeaconBlock preset fork}
    (computed : processBlock config checks engine state block = .ok after)
    (within : CoreEntryWithin state) : CoreEntryWithin after := by
  intro pq
  rw [processBlock_coreEntryBalance computed]
  exact within pq

/-- A slot keeps the budget within the largest PQ effective balance, when each effective balance
is within its cap. -/
theorem CoreEntryWithin.of_advanceSlot (caps : CapOrder preset)
    {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after)
    (capped : EffectiveBalancesCapped state) (within : CoreEntryWithin state) :
    CoreEntryWithin after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  -- Caching the slot writes roots, the header and the availability bits.
  have cached : CoreEntryWithin run.cached := by
    rw [cachedEq]
    exact within
  have cappedCached : EffectiveBalancesCapped run.cached := by
    rw [cachedEq]
    exact capped
  have epoched : CoreEntryWithin run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · exact CoreEntryWithin.of_processEpoch caps epochedOk cappedCached
    · exact same ▸ cached
  exact epoched

/-- The upgrade to PQ writes a zero budget, and its writes of the attesting sets keep it. -/
theorem upgradeToPq_coreEntryWithin {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    CoreEntryWithin post := by
  unfold upgradeToPq at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨merged, -, mid, upgraded, restarted⟩ := ok
  have held : CoreEntryWithin mid := by
    unfold upgradeToPqMerged at upgraded
    obtain ⟨validators, -, upgraded⟩ := bind_ok_iff.mp upgraded
    obtain ⟨payments, -, upgraded⟩ := bind_ok_iff.mp upgraded
    obtain ⟨withdrawals, -, upgraded⟩ := bind_ok_iff.mp upgraded
    dsimp only at upgraded
    split at upgraded
    case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at upgraded
    simp only [pure, Except.pure, bind, Except.bind] at upgraded
    split at upgraded
    · cases upgraded
    rename_i sets setsOk
    split at upgraded
    · cases upgraded
    simp only [Except.ok.injEq] at upgraded
    subst upgraded
    rw [liftAccessor, mapError_ok_iff] at setsOk
    -- The writes of the sets keep the budget that the upgrade set to zero.
    unfold upgradeAttestingSets at setsOk
    obtain ⟨middle, middleOk, setsOk⟩ := bind_ok_iff.mp setsOk
    obtain ⟨next, -, folded⟩ := bind_ok_iff.mp setsOk
    have start : middle.coreEntryBalance = fun _ => 0 := by
      unfold writeUpgradePreviousSet at middleOk
      dsimp only at middleOk
      split at middleOk
      · obtain ⟨ring, -, middleOk⟩ := bind_ok_iff.mp middleOk
        simp only [pure, Except.pure, Except.ok.injEq] at middleOk
        rw [← middleOk]
      · cases middleOk
        rfl
    have kept := foldlM_ok_invariant
      (fun s : BeaconState preset .pq => s.coreEntryBalance = fun _ => 0)
      (fun s epoch t zero step => by
        obtain ⟨attestingSet, -, step⟩ := bind_ok_iff.mp step
        obtain ⟨ring, -, step⟩ := bind_ok_iff.mp step
        simp only [pure, Except.pure, Except.ok.injEq] at step
        rw [← step]
        exact zero) start folded
    intro pq
    show (sets.coreEntryBalance pq).toNat ≤ _
    rw [kept]
    exact Nat.zero_le _
  unfold restartDepartureQueues at restarted
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at restarted
  obtain ⟨_, -, _, -, _, -, rfl⟩ := restarted
  exact held

end EthLib.Consensus
