module

public import EthLib.Consensus.Proofs.AttestingSetUpdate
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Proofs.Transition.ValidatorStep
public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
public import EthLib.Consensus.Proofs.Transition.SetsKeptBlock
public import EthLib.Consensus.Proofs.Transition.SetsKeptEpoch
public import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.AttestingSetsCounted

/-!
# Proofs: the core entry budget stays below three times the largest PQ effective balance

From PQ the attesting-set update writes `core_entry_balance`.

That is `compute_core_indices_and_update_churn`, at pq-orbit 5f07d0fe8.

It keeps the budget left only while an entrant waits, and that entrant's cost exceeds it.

A cost is an effective balance, plus twice another for a displacement.

During a leak with a nonempty core the budget is unchanged.

This module proves that every step keeps it below `3 * MAX_EFFECTIVE_BALANCE_IZAR`, or at 0.

The bound reads only the largest effective balance, as a symbolic `B`.

That is `computeCoreIndicesFrom_bounds`; here `B` is `MAX_EFFECTIVE_BALANCE_IZAR`.

Each effective balance is at most it, since `capMaxAt` is the Izar cap from Izar.

On mainnet the carry is then below 24,576 ETH.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Internal

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- From PQ, the core entry budget is below three times the largest PQ effective balance, or 0.

The 0 case matters only for a preset whose largest effective balance is 0. -/
def CoreEntryWithin (state : BeaconState preset fork) : Prop :=
  ∀ pq : .pq ≤ fork, (state.coreEntryBalance pq).toNat <
    3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat ∨
    (state.coreEntryBalance pq).toNat = 0

/-- The budget is at most three times the largest PQ effective balance. -/
theorem CoreEntryWithin.le {state : BeaconState preset fork} (within : CoreEntryWithin state)
    (pq : .pq ≤ fork) :
    (state.coreEntryBalance pq).toNat ≤ 3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
  rcases within pq with below | zero <;> omega

/-- The budget is below three times the largest PQ effective balance, when that is positive. -/
theorem CoreEntryWithin.lt {state : BeaconState preset fork} (within : CoreEntryWithin state)
    (pq : .pq ≤ fork) (positive : 0 < preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) :
    (state.coreEntryBalance pq).toNat < 3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
  rcases within pq with below | zero <;> omega

/-- Before PQ no budget is read. -/
theorem CoreEntryWithin.of_lt (before : fork < .pq) (state : BeaconState preset fork) :
    CoreEntryWithin state :=
  fun pq => absurd pq (Nat.not_le_of_lt before)

/-- From PQ, a read effective balance is at most the largest PQ one, when each is within its cap. -/
theorem effectiveBalanceAt_le_pq (caps : CapOrder preset)
    (pq : .pq ≤ fork)
    {state : BeaconState preset fork} (capped : EffectiveBalancesCapped state)
    {index : ValidatorIndex} {balance : Gwei}
    (read : effectiveBalanceAt state index = .ok balance) :
    balance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
  unfold effectiveBalanceAt getValidator at read
  split at read
  · rename_i validator found
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at read
    subst read
    have top := (UInt64.le_iff_toNat_le.mp (capped validator (Array.mem_of_getElem? found))).trans
      (UInt64.le_iff_toNat_le.mp (capBoundAt_le_capMaxAt caps fork validator))
    -- From Izar the largest cap is the Izar one.
    have izar : Fork.izar ≤ fork := Nat.le_trans (by decide) pq
    simpa only [capMaxAt, izar, ↓reduceIte] using top
  · cases read

/-- The legacy update of the core keeps a budget of at most `MAX_EFFECTIVE_BALANCE_ELECTRA`.

That holds when each effective balance it reads is at most that cap.

In a leak the budget stops at that cap.

Otherwise the entry loop keeps 0, or less than an effective balance.

That is the effective balance of the first entrant it does not admit. -/
theorem updateCore_coreEntry_le {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {candidates core : List ValidatorIndex}
    (computed : updateCore config state pq epoch candidates = .ok (after, core))
    (bounded : ∀ index balance, effectiveBalanceAt state index = .ok balance →
      balance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) :
    (after.coreEntryBalance pq).toNat ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat := by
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

/-- The attesting-set update keeps the budget below three PQ caps, or at 0.

That holds when each effective balance of the state is within its cap. -/
theorem processAttestingSetUpdate_coreEntry_lt (caps : CapOrder preset)
    {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    (computed : processAttestingSetUpdate config state pq = .ok after)
    (capped : EffectiveBalancesCapped state) (within : CoreEntryWithin state) :
    (after.coreEntryBalance pq).toNat < 3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat ∨
      (after.coreEntryBalance pq).toNat = 0 := by
  rw [processAttestingSetUpdate_eq] at computed
  obtain ⟨epoch, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, -, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨-, -, -, -, -, bound⟩ := computeCoreIndicesFrom_bounds coreOk
  exact bound _ (fun _ _ read => effectiveBalanceAt_le_pq caps pq capped read) (within pq)

/-! ## The stages before the update keep the budget -/

/-- A step keeps the core entry budget. -/
def CoreKept (state after : BeaconState preset fork) : Prop :=
  after.coreEntryBalance = state.coreEntryBalance

/-- Starting an exit keeps the budget. -/
private theorem coreKept_initiateValidatorExit {state after : BeaconState preset fork}
    {index : ValidatorIndex} (computed : initiateValidatorExit config state index = .ok after) :
    CoreKept state after := by
  obtain ⟨validator, -, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, -, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · rfl
  · obtain ⟨_, rfl⟩ := setValidator_ok set
    unfold exitEpochAndUpdateChurnAtFork at queue
    split at queue
    · obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps queue
      rfl
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at queue
      obtain ⟨_, _, rfl, _⟩ := queue
      rfl

/-- `CoreKept` meets the core laws of the epoch steps, with the frame writes of deposits. -/
theorem coreKeptFrameCoreLaws : EpochFrameCoreLaws (@CoreKept preset fork) where
  refl _ := rfl
  trans one two := two.trans one
  setValidatorAt set _ _ _ _ _ := by
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    rfl
  increaseBalance computed := by
    obtain ⟨_, set⟩ := increaseBalance_ok computed
    obtain ⟨_, rfl⟩ := setBalance_ok set
    rfl
  decreaseBalance computed := by
    obtain ⟨_, set⟩ := decreaseBalance_ok computed
    obtain ⟨_, rfl⟩ := setBalance_ok set
    rfl
  initiateValidatorExit computed := coreKept_initiateValidatorExit computed
  bookConsolidation _ _ _ _ _ _ _ _ _ := rfl
  eth1DataVotes _ _ := rfl
  inactivityScores _ _ := rfl
  slashings _ _ := rfl
  historicalRoots _ _ := rfl
  historicalSummaries _ _ := rfl
  participationRecords _ := rfl
  pendingConsolidations _ _ := rfl
  syncCommittees _ _ _ := rfl
  ptcWindow _ _ := rfl
  addValidatorToRegistry added _ := by
    unfold addValidatorToRegistry at added
    split at added
    · simp only [addValidatorToRegistryAltair, bind_ok_iff, liftAccessor_ok,
        pure, Except.pure, Except.ok.injEq] at added
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := added
      rfl
    · split at added <;> cases added
      rfl
  pendingDeposits _ _ _ := rfl

/-- Every epoch stage other than the attesting set update keeps the budget. -/
theorem coreKept_epochStage {stage : EpochStage} (other : stage ≠ .attestingSetUpdate)
    {state after : BeaconState preset fork}
    (computed : EpochStage.action config checks stage state = .ok after) :
    CoreKept state after := by
  have laws := coreKeptFrameCoreLaws (preset := preset) (fork := fork)
  have edge := EpochStage.action_cases.mp computed
  cases stage <;> simp only [EpochStage.Edge] at edge
  case attestingSetUpdate => exact absurd rfl other
  case justification =>
    rcases processJustificationAndFinalization_ok edge with rfl | ⟨_, _, _, weighed⟩
    · rfl
    · simp only [weighJustificationAndFinalization, bind_ok_iff, liftAccessor_ok,
        pure, Except.pure, Except.ok.injEq] at weighed
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := weighed
      rfl
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    rfl
  all_goals first
    | exact laws.processRewardsAndPenalties edge
    | exact laws.processRegistryUpdates edge
    | exact laws.processSlashings edge
    | exact laws.processEffectiveBalanceUpdates edge
    | exact laws.processSlashingsReset edge
    | (split at edge
       · first
         | exact laws.processInactivityUpdates edge
         | exact laws.processEth1DataReset edge
         | exact laws.processPendingConsolidations edge
         | exact laws.processHistoricalSummariesUpdate edge
         | exact laws.processSyncCommitteeUpdates edge
         | exact laws.processPtcWindow edge
         | exact laws.processPendingDepositsAtFork edge
         | (rw [processBuilderPendingPayments_eq edge]; rfl)
         | (simp only [Consensus.processProposerLookahead, bind_ok_iff, pure, Except.pure,
              Except.ok.injEq] at edge
            obtain ⟨_, _, _, _, rfl⟩ := edge
            rfl)
         | (subst edge; rfl)
       · first
         | exact laws.processHistoricalRootsUpdate edge
         | exact laws.processParticipationRecordUpdates edge
         | (subst edge; rfl))

/-- A trace of epoch stages without the update keeps the budget. -/
theorem coreKept_epochTrace {stages : List EpochStage}
    (without : .attestingSetUpdate ∉ stages) {state after : BeaconState preset fork}
    (trace : EpochTrace (EpochStage.action config checks) stages state after) :
    CoreKept state after :=
  trace.transport CoreKept (fun _ => rfl) (fun one two => coreKeptFrameCoreLaws.trans one two)
    fun _ member _ _ ok => coreKept_epochStage (fun same => without (same ▸ member)) ok

/-- The stage after the update keeps the budget.

It is the PTC window. -/
theorem coreEntryBalance_of_tail {stage : EpochStage}
    (member : stage ∈ EpochStage.stagesAfter .attestingSetUpdate)
    {state after : BeaconState preset fork}
    (computed : EpochStage.action config checks stage state = .ok after) :
    after.coreEntryBalance = state.coreEntryBalance := by
  have edge := EpochStage.action_cases.mp computed
  cases stage <;> first
    | exact absurd member (by decide)
    | simp only [EpochStage.Edge] at edge
  split at edge
  · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
    obtain ⟨_, _, _, _, rfl⟩ := edge
    rfl
  · rw [edge]

/-- An epoch keeps the budget within the largest PQ effective balance.

That holds when each effective balance is within its cap.

From Izar the stored maxima must be within Izar's.

From PQ the update writes it from the effective balances alone, and the stages after it keep it. -/
theorem CoreEntryWithin.of_processEpoch (caps : CapOrder preset)
    {state after : BeaconState preset fork}
    (computed : processEpoch config checks state = .ok after)
    (stored : .izar ≤ fork → ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (capped : EffectiveBalancesCapped state) (within : CoreEntryWithin state) :
    CoreEntryWithin after := by
  intro pq
  obtain ⟨before, next, head, updated, tail⟩ := processEpoch_cut .attestingSetUpdate computed
  have cappedBefore : EffectiveBalancesCapped before :=
    (CapStep.epochTrace head).capped stored capped
  have edge := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  have withinBefore : CoreEntryWithin before := fun pq' => by
    rw [coreKept_epochTrace (by decide) head]
    exact within pq'
  have written := processAttestingSetUpdate_coreEntry_lt caps edge cappedBefore withinBefore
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

/-- A slot keeps the budget within the largest PQ effective balance.

That holds when each effective balance is within its cap.

From Izar the stored maxima must be within Izar's. -/
theorem CoreEntryWithin.of_advanceSlot (caps : CapOrder preset)
    {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after)
    (stored : .izar ≤ fork → ∀ v ∈ state.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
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
  have storedCached : .izar ≤ fork → ∀ v ∈ run.cached.validators.data,
      v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR := by
    rw [cachedEq]
    exact stored
  have epoched : CoreEntryWithin run.epoched := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
    · exact CoreEntryWithin.of_processEpoch caps epochedOk storedCached cappedCached cached
    · exact same ▸ cached
  exact epoched

/-- The upgrade from Izar to PQ writes a zero budget, and its writes of the sets keep it. -/
theorem upgradeToPq_coreEntryWithin {pre : BeaconState preset .izar}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    CoreEntryWithin post := by
  obtain ⟨mid, _, midOk, -, rfl⟩ := upgradeToPq_redraw ok
  unfold upgradeToPqLookahead at midOk
  obtain ⟨sets, setsOk, midOk⟩ := bind_ok_iff.mp midOk
  obtain ⟨lookahead, -, midOk⟩ := bind_ok_iff.mp midOk
  simp only [pure, Except.pure, Except.ok.injEq] at midOk
  subst midOk
  rw [liftAccessor, mapError_ok_iff] at setsOk
  -- The writes of the sets keep the budget that the upgrade set to zero.
  rw [upgradeAttestingSets_frame setsOk]
  intro _
  exact .inr rfl

/-- The consolidations of the direct upgrade change only the balances. -/
private theorem processConsolidations_coreEntryBalance {pre : BeaconState preset .hegota}
    {epoch : Epoch}
    {party : BeaconState preset .pq → ValidatorIndex → Except AccessorError ConsolidationParty}
    {cap : BeaconState preset .pq → ValidatorIndex → Except AccessorError Gwei}
    {s t : BeaconState preset .pq} (ok : processConsolidations pre epoch party cap s = .ok t) :
    t.coreEntryBalance = s.coreEntryBalance := by
  unfold processConsolidations at ok
  obtain ⟨_, -, fold⟩ := bind_ok_iff.mp ok
  unfold processConsolidationsWith at fold
  refine foldlM_ok_invariant (fun a : BeaconState preset .pq =>
    a.coreEntryBalance = s.coreEntryBalance) ?_ rfl fold
  rintro a ⟨source, target⟩ b same step
  simp only [bind_ok_iff] at step
  obtain ⟨_, -, _, -, applied⟩ := step
  split at applied
  · simp only [applyConsolidation, bind_ok_iff] at applied
    obtain ⟨_, -, _, -, _, -, _, -, _, lowered, raised⟩ := applied
    obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
    obtain ⟨_, -, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    exact same
  · cases applied
    exact same

/-- The direct upgrade from Heze to Izar writes a zero budget, and its later writes keep it. -/
theorem upgradeToIzar1880_coreEntryWithin {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) :
    CoreEntryWithin post := by
  unfold upgradeToIzar1880 at ok
  obtain ⟨epoch, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨vs, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨⟨builders, payments, withdrawals⟩, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨start, built, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨moved, transfers, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨partials, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨out, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨updated, balances, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨sets, drawn, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, result⟩ := bind_ok_iff.mp ok
  cases result
  -- The first state holds a zero budget.
  have zero : start.coreEntryBalance = fun _ => 0 := by
    unfold IzarUpgrade.initial at built
    dsimp only at built
    split at built
    · cases built
      rfl
    · cases built
  have afterMoves := processConsolidations_coreEntryBalance (liftAccessor_ok.mp transfers)
  have afterUpdate := congrArg BeaconState.coreEntryBalance
    (processEffectiveBalanceUpdates_frame balances)
  have afterSets := congrArg BeaconState.coreEntryBalance
    (upgradeAttestingSets_frame (liftAccessor_ok.mp drawn))
  intro pq
  simp only [] at afterUpdate afterSets ⊢
  rw [afterSets, afterUpdate, afterMoves, zero]
  exact .inr rfl

end EthLib.Consensus
