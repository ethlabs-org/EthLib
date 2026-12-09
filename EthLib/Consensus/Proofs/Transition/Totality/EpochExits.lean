module

public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.Transition.PendingDepositActivity
import EthLib.Consensus.Proofs.Transition.PqDeposits
import EthLib.Consensus.Proofs.Transition.PqSeatWrites
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.ActiveTotal
import EthLib.Consensus.Proofs.Transition.AttestingKept
import EthLib.Consensus.Proofs.Transition.AttesterRecordsEpoch
import EthLib.Consensus.Proofs.Transition.Totality.Bound
import EthLib.Consensus.Proofs.Transition.Totality.PqDepositCreditFrame
public import EthLib.Consensus.Proofs.Transition.AttesterRecords

/-!
# Proofs: the exit queue after one epoch

One epoch carries a ceiling on the exit queue into the next, both before and from Electra.

From Electra the ceiling rises by the cost owed by the exits not yet started.

Before Electra it rises by at most the registry size.

At PQ the same ceiling holds.

The refill moves no exit, and a new validator that wins no seat exits at the current epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 EpochStage EpochTrace

variable {preset : Preset} {fork : Base.Fork} {state after : BeaconState preset fork}

/-- The end of the exit queue, and each exit epoch that is set, are at most a bound. -/
def ExitsAtMost (electra : .pectra ≤ fork) (bound : Nat) (state : BeaconState preset fork) :
    Prop :=
  (state.earliestExitEpoch electra).toNat ≤ bound ∧
    ∀ validator ∈ state.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ bound

/-- A larger bound holds whenever a smaller one does. -/
theorem ExitsAtMost.mono {electra : .pectra ≤ fork} {low high : Nat}
    (bounded : ExitsAtMost electra low state) (le : low ≤ high) :
    ExitsAtMost electra high state :=
  ⟨Nat.le_trans bounded.1 le, fun validator member set =>
    Nat.le_trans (bounded.2 validator member set) le⟩

/-- The cost owed by the exits not yet started is at most a sum.

That sum is the effective balances in increments, plus the registry size. -/
theorem exitCost_le (state : BeaconState preset fork) :
    exitCost preset state ≤
      effectiveBalanceSum state / preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
        state.validators.data.size := by
  unfold exitCost effectiveBalanceSum
  refine Nat.le_trans Base.sum_map_filter_le ?_
  rw [List.sum_map_add, ← Array.length_toList]
  simp only [List.map_const', List.sum_replicate, Nat.nsmul_eq_mul, Nat.mul_one]
  refine Nat.add_le_add_right ?_ _
  exact sum_map_div_le (fun v : Validator => v.effectiveBalance.toNat)
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat _

private abbrev ConsolidationKept (s t : BeaconState preset fork) : Prop :=
  t.earliestConsolidationEpoch = s.earliestConsolidationEpoch

private theorem consolidationKept_setValidatorAt {s t : BeaconState preset fork} {index : Nat}
    {v : Validator} (ok : s.setValidatorAt index v = .ok t) : ConsolidationKept s t := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok ok
  rfl

private theorem consolidationKept_setBalance {s t : BeaconState preset fork}
    {index : ValidatorIndex} {balance : Gwei} (ok : s.setBalance index balance = .ok t) :
    ConsolidationKept s t := by
  obtain ⟨_, rfl⟩ := setBalance_ok ok
  rfl

private theorem consolidationKept_exitQueue {config : Config} {s t : BeaconState preset fork}
    {amount : Gwei} {epoch : Epoch} (ok : exitQueue config s amount = .ok (t, epoch)) :
    ConsolidationKept s t := by
  unfold exitQueue at ok
  split at ok
  · -- The result is a pair, so the equation is taken apart by its components.
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps ok
    rfl
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨_, _, rfl, _⟩ := ok
    rfl

private theorem consolidationKept_exit {config : Config} {s t : BeaconState preset fork}
    {index : ValidatorIndex} (ok : initiateValidatorExit config s index = .ok t) :
    ConsolidationKept s t := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok ok
  · rfl
  · exact ((consolidationKept_setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])).trans
      (consolidationKept_exitQueue queue) :)

private theorem consolidationKept_addValidator {s t : BeaconState preset fork}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry s pubkey credentials amount = .ok t) :
    ConsolidationKept s t := by
  unfold addValidatorToRegistry at computed
  split at computed
  · simp only [addValidatorToRegistryAltair, bind_ok_iff, liftAccessor_ok,
      pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := computed
    rfl
  · split at computed <;> cases computed
    rfl

/-- Before PQ, every write that an epoch step makes keeps the end of the consolidation queue.

From PQ the refill and the admission of deposits book consolidation churn. -/
private theorem consolidationLaws (beforePq : fork < .pq) :
    EpochFrameLaws (fork := fork) (preset := preset) ConsolidationKept where
  refl _ := rfl
  trans one two := two.trans one
  setValidatorAt set _ _ _ _ _ := consolidationKept_setValidatorAt set
  increaseBalance ok := by
    obtain ⟨_, set⟩ := increaseBalance_ok ok
    exact consolidationKept_setBalance set
  decreaseBalance ok := by
    obtain ⟨_, set⟩ := decreaseBalance_ok ok
    exact consolidationKept_setBalance set
  initiateValidatorExit := consolidationKept_exit
  addValidatorToRegistry added _ := consolidationKept_addValidator added
  eth1DataVotes _ _ := rfl
  inactivityScores _ _ := rfl
  slashings _ _ := rfl
  randaoMixes _ _ := rfl
  historicalRoots _ _ := rfl
  historicalSummaries _ _ := rfl
  participationRecords _ := rfl
  pendingDeposits _ _ _ := rfl
  pendingConsolidations _ _ := rfl
  syncCommittees _ _ _ := rfl
  proposerLookahead _ _ := rfl
  ptcWindow _ _ := rfl
  registerDepositIdentity _ _ _ _ _ _ _ := rfl
  preregistrationExpiry _ _ := rfl
  bookConsolidation _ pq := absurd pq (Nat.not_le_of_lt beforePq)
  recordsPush _ _ _ := rfl
  recordsPrune _ _ _ _ := rfl
  recordsSet _ _ _ _ := rfl

/-- Before PQ, no step of an epoch moves the end of the consolidation queue.

From PQ the refill and the admission of deposits book consolidation churn, which can move it. -/
theorem processEpoch_earliestConsolidationEpoch {config : Config} {checks : SignatureChecks}
    (beforePq : fork < .pq) (computed : processEpoch config checks state = .ok after) :
    after.earliestConsolidationEpoch = state.earliestConsolidationEpoch := by
  refine (processEpoch_trace computed).transport ConsolidationKept (fun _ => rfl)
    (fun one two => two.trans one) fun stage _ _ _ ok => ?_
  by_cases ordinary : stage ≠ .justification ∧ stage ≠ .payments ∧ stage ≠ .participation ∧
      stage ≠ .pendingDeposits
  · exact (consolidationLaws beforePq).toEpochStepLaws.epochEdge ordinary ok
  have edge := action_cases.mp ok
  cases stage <;> simp only [Edge] at edge
  case justification =>
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
    · rfl
    · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
      rw [← rest]
  case payments =>
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
    · exact edge ▸ rfl
  case participation =>
    split at edge
    · subst edge
      rfl
    · rename_i early
      obtain ⟨u, computed, _, _, restored⟩ :=
        processParticipationRecordUpdates_eq (state := _) (Nat.lt_of_not_le early)
      obtain rfl := Except.ok.inj (computed.symm.trans edge)
      exact congrArg (·.earliestConsolidationEpoch) restored
  case pendingDeposits =>
    split at edge
    · exact (consolidationLaws beforePq).processPendingDepositsAtFork edge
    · exact edge ▸ rfl
  all_goals exact absurd ⟨nofun, nofun, nofun, nofun⟩ ordinary

/-- A pass over the pending consolidations keeps the end of the consolidation queue. -/
private theorem passPendingConsolidations_earliestConsolidationEpoch {nextEpoch : Epoch} :
    ∀ {consolidations : List PendingConsolidation} {state : BeaconState preset fork}
      {result : BeaconState preset fork × Nat},
      passPendingConsolidations nextEpoch state consolidations = .ok result →
      result.1.earliestConsolidationEpoch = state.earliestConsolidationEpoch
  | [], _, _, computed => by
    cases computed
    rfl
  | consolidation :: rest, state, result, computed => by
    simp only [passPendingConsolidations, bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · obtain ⟨⟨passed, read⟩, passedOk, computed⟩ := bind_ok_iff.mp computed
      cases computed
      exact passPendingConsolidations_earliestConsolidationEpoch (result := (passed, read))
        passedOk
    split at computed
    · cases computed
      rfl
    obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨lowered, loweredOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨raised, raisedOk, computed⟩ := bind_ok_iff.mp computed
    -- From PQ the frozen raise writes only a validator.
    obtain ⟨frozen, frozenSame, passed, passedOk, rfl⟩ : ∃ frozen : BeaconState preset fork,
        frozen.earliestConsolidationEpoch = raised.earliestConsolidationEpoch ∧
        ∃ passed, passPendingConsolidations nextEpoch frozen rest = .ok passed ∧
          result = (passed.1, passed.2 + 1) := by
      split at computed
      · obtain ⟨frozen, frozenOk, computed⟩ := bind_ok_iff.mp computed
        obtain ⟨passed, passedOk, done⟩ := bind_ok_iff.mp computed
        cases done
        refine ⟨frozen, ?_, passed, passedOk, rfl⟩
        rcases increaseFrozenEffectiveBalance_cases (liftAccessor_ok.mp frozenOk) with
          rfl | ⟨_, _, _, set⟩
        · rfl
        · obtain ⟨_, rfl⟩ := setValidator_ok set
          rfl
      · obtain ⟨frozen, frozenOk, computed⟩ := bind_ok_iff.mp computed
        cases frozenOk
        obtain ⟨passed, passedOk, done⟩ := bind_ok_iff.mp computed
        cases done
        exact ⟨_, rfl, passed, passedOk, rfl⟩
    obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp (liftAccessor_ok.mp loweredOk)
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp (liftAccessor_ok.mp raisedOk)
    exact (passPendingConsolidations_earliestConsolidationEpoch passedOk).trans frozenSame

/-- Every epoch stage keeps the slot and the end of the consolidation queue, at every fork.

The registry updates, the pending deposits and, from PQ, the seat pass are the exceptions.

From PQ the seat pass books consolidation churn. -/
theorem EpochStage.Edge.earliestConsolidationEpoch_eq {config : Config}
    {checks : SignatureChecks} {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : Edge config checks stage s t)
    (other : stage ≠ .registry ∧ stage ≠ .pendingDeposits)
    (seats : .pq ≤ fork → stage ≠ .seats := by intro _; decide) :
    t.slot = s.slot ∧ t.earliestConsolidationEpoch = s.earliestConsolidationEpoch := by
  refine ⟨edge.slot_eq, ?_⟩
  cases stage <;> simp only [Edge] at edge
  case registry | pendingDeposits => simp at other
  -- From PQ the seat pass books consolidation churn; before PQ it is the identity.
  case seats =>
    split at edge
    · exact absurd rfl (seats ‹_›)
    · subst edge
      rfl
  case justification =>
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
    · rfl
    · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
      rw [← rest]
  case rewards => rw [processRewardsAndPenalties_frame edge]
  case slashings => rw [processSlashings_frame edge]
  case effectiveBalances => rw [processEffectiveBalanceUpdates_frame edge]
  case slashingsReset =>
    obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    rfl
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    rfl
  case participation =>
    split at edge
    · subst edge
      rfl
    · rename_i early
      obtain ⟨u, computed, _, _, restored⟩ :=
        processParticipationRecordUpdates_eq (state := s) (Nat.lt_of_not_le early)
      obtain rfl := Except.ok.inj (computed.symm.trans edge)
      exact congrArg (·.earliestConsolidationEpoch) restored
  case reserveRewards =>
    split at edge
    · exact processReserveRewards_rel
        (fun a b => b.earliestConsolidationEpoch = a.earliestConsolidationEpoch) (fun _ => rfl)
        (fun one two => two.trans one)
        (fun ok => by obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp ok; rfl) edge
    · subst edge
      rfl
  case preregistrationExpiry =>
    split at edge
    · subst edge
      rfl
    · subst edge
      rfl
  case pendingConsolidations =>
    split at edge
    · simp only [processPendingConsolidations, bind, Except.bind, pure, Except.pure] at edge
      split at edge
      · cases edge
      split at edge
      · cases edge
      rename_i passed
      cases edge
      exact passPendingConsolidations_earliestConsolidationEpoch passed
    · subst edge
      rfl
  case history =>
    split at edge
    · unfold processHistoricalSummariesUpdate at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals rfl
    · unfold processHistoricalRootsUpdate at edge
      simp only [bind_ok_iff, liftAccessor_ok] at edge
      obtain ⟨_, _, edge⟩ := edge
      split at edge
      · simp only [bind_ok_iff, liftSsz_ok, pure, Except.pure, Except.ok.injEq] at edge
        obtain ⟨_, _, _, _, rfl⟩ := edge
        rfl
      · cases edge; rfl
  case syncCommittees =>
    split at edge
    · unfold processSyncCommitteeUpdates at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals rfl
    · subst edge
      rfl
  all_goals
    split at edge
    · first
        | rw [processInactivityUpdates_frame edge]
        | rw [processEth1DataReset_frame edge]
        | rw [processBuilderPendingPayments_eq edge]
        | (simp only [processProposerLookahead, processPtcWindow, bind_ok_iff, pure,
            Except.pure, Except.ok.injEq] at edge
           obtain ⟨_, _, _, _, rfl⟩ := edge
           rfl)
    · subst edge
      rfl

/-! ## The consolidation churn carried through the stages -/

private abbrev CarryKept (s t : BeaconState preset fork) : Prop :=
  t.consolidationBalanceToConsume = s.consolidationBalanceToConsume

private theorem carryKept_setValidatorAt {s t : BeaconState preset fork} {index : Nat}
    {v : Validator} (ok : s.setValidatorAt index v = .ok t) : CarryKept s t := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok ok
  rfl

private theorem carryKept_setBalance {s t : BeaconState preset fork}
    {index : ValidatorIndex} {balance : Gwei} (ok : s.setBalance index balance = .ok t) :
    CarryKept s t := by
  obtain ⟨_, rfl⟩ := setBalance_ok ok
  rfl

private theorem carryKept_exitQueue {config : Config} {s t : BeaconState preset fork}
    {amount : Gwei} {epoch : Epoch} (ok : exitQueue config s amount = .ok (t, epoch)) :
    CarryKept s t := by
  unfold exitQueue at ok
  split at ok
  · -- The result is a pair, so the equation is taken apart by its components.
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps ok
    rfl
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨_, _, rfl, _⟩ := ok
    rfl

private theorem carryKept_exit {config : Config} {s t : BeaconState preset fork}
    {index : ValidatorIndex} (ok : initiateValidatorExit config s index = .ok t) :
    CarryKept s t := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok ok
  · rfl
  · exact ((carryKept_setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])).trans
      (carryKept_exitQueue queue) :)

private theorem carryKept_addValidator {s t : BeaconState preset fork}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry s pubkey credentials amount = .ok t) :
    CarryKept s t := by
  unfold addValidatorToRegistry at computed
  split at computed
  · simp only [addValidatorToRegistryAltair, bind_ok_iff, liftAccessor_ok,
      pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := computed
    rfl
  · split at computed <;> cases computed
    rfl

/-- Before PQ, every write that an epoch step makes keeps the consolidation churn carried.

From PQ the refill and the admission of deposits book consolidation churn. -/
private theorem carryLaws (beforePq : fork < .pq) :
    EpochFrameLaws (fork := fork) (preset := preset) CarryKept where
  refl _ := rfl
  trans one two := two.trans one
  setValidatorAt set _ _ _ _ _ := carryKept_setValidatorAt set
  increaseBalance ok := by
    obtain ⟨_, set⟩ := increaseBalance_ok ok
    exact carryKept_setBalance set
  decreaseBalance ok := by
    obtain ⟨_, set⟩ := decreaseBalance_ok ok
    exact carryKept_setBalance set
  initiateValidatorExit := carryKept_exit
  addValidatorToRegistry added _ := carryKept_addValidator added
  eth1DataVotes _ _ := rfl
  inactivityScores _ _ := rfl
  slashings _ _ := rfl
  randaoMixes _ _ := rfl
  historicalRoots _ _ := rfl
  historicalSummaries _ _ := rfl
  participationRecords _ := rfl
  pendingDeposits _ _ _ := rfl
  pendingConsolidations _ _ := rfl
  syncCommittees _ _ _ := rfl
  proposerLookahead _ _ := rfl
  ptcWindow _ _ := rfl
  registerDepositIdentity _ _ _ _ _ _ _ := rfl
  preregistrationExpiry _ _ := rfl
  bookConsolidation _ pq := absurd pq (Nat.not_le_of_lt beforePq)
  recordsPush _ _ _ := rfl
  recordsPrune _ _ _ _ := rfl
  recordsSet _ _ _ _ := rfl

/-- Before PQ, no step of an epoch moves the consolidation churn carried.

From PQ the refill and the admission of deposits book consolidation churn, which can move it. -/
theorem processEpoch_consolidationBalanceToConsume_of_lt_pq {config : Config}
    {checks : SignatureChecks}
    (beforePq : fork < .pq) (computed : processEpoch config checks state = .ok after) :
    after.consolidationBalanceToConsume = state.consolidationBalanceToConsume := by
  refine (processEpoch_trace computed).transport CarryKept (fun _ => rfl)
    (fun one two => two.trans one) fun stage _ _ _ ok => ?_
  by_cases ordinary : stage ≠ .justification ∧ stage ≠ .payments ∧ stage ≠ .participation ∧
      stage ≠ .pendingDeposits
  · exact (carryLaws beforePq).toEpochStepLaws.epochEdge ordinary ok
  have edge := action_cases.mp ok
  cases stage <;> simp only [Edge] at edge
  case justification =>
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
    · rfl
    · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
      rw [← rest]
  case payments =>
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
    · exact edge ▸ rfl
  case participation =>
    split at edge
    · subst edge
      rfl
    · rename_i early
      obtain ⟨u, computed, _, _, restored⟩ :=
        processParticipationRecordUpdates_eq (state := _) (Nat.lt_of_not_le early)
      obtain rfl := Except.ok.inj (computed.symm.trans edge)
      exact congrArg (·.consolidationBalanceToConsume) restored
  case pendingDeposits =>
    split at edge
    · exact (carryLaws beforePq).processPendingDepositsAtFork edge
    · exact edge ▸ rfl
  all_goals exact absurd ⟨nofun, nofun, nofun, nofun⟩ ordinary

/-- A pass over the pending consolidations keeps the consolidation churn carried. -/
private theorem passPendingConsolidations_carry {nextEpoch : Epoch} :
    ∀ {consolidations : List PendingConsolidation} {state : BeaconState preset fork}
      {result : BeaconState preset fork × Nat},
      passPendingConsolidations nextEpoch state consolidations = .ok result →
      result.1.consolidationBalanceToConsume = state.consolidationBalanceToConsume
  | [], _, _, computed => by
    cases computed
    rfl
  | consolidation :: rest, state, result, computed => by
    simp only [passPendingConsolidations, bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, computed⟩ := computed
    split at computed
    · obtain ⟨⟨passed, read⟩, passedOk, computed⟩ := bind_ok_iff.mp computed
      cases computed
      exact passPendingConsolidations_carry (result := (passed, read))
        passedOk
    split at computed
    · cases computed
      rfl
    obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨lowered, loweredOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨raised, raisedOk, computed⟩ := bind_ok_iff.mp computed
    -- From PQ the frozen raise writes only a validator.
    obtain ⟨frozen, frozenSame, passed, passedOk, rfl⟩ : ∃ frozen : BeaconState preset fork,
        frozen.consolidationBalanceToConsume = raised.consolidationBalanceToConsume ∧
        ∃ passed, passPendingConsolidations nextEpoch frozen rest = .ok passed ∧
          result = (passed.1, passed.2 + 1) := by
      split at computed
      · obtain ⟨frozen, frozenOk, computed⟩ := bind_ok_iff.mp computed
        obtain ⟨passed, passedOk, done⟩ := bind_ok_iff.mp computed
        cases done
        refine ⟨frozen, ?_, passed, passedOk, rfl⟩
        rcases increaseFrozenEffectiveBalance_cases (liftAccessor_ok.mp frozenOk) with
          rfl | ⟨_, _, _, set⟩
        · rfl
        · obtain ⟨_, rfl⟩ := setValidator_ok set
          rfl
      · obtain ⟨frozen, frozenOk, computed⟩ := bind_ok_iff.mp computed
        cases frozenOk
        obtain ⟨passed, passedOk, done⟩ := bind_ok_iff.mp computed
        cases done
        exact ⟨_, rfl, passed, passedOk, rfl⟩
    obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp (liftAccessor_ok.mp loweredOk)
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp (liftAccessor_ok.mp raisedOk)
    exact (passPendingConsolidations_carry passedOk).trans frozenSame

/-- Every epoch stage keeps the slot and the consolidation churn carried, at every fork.

The registry updates, the pending deposits and, from PQ, the seat pass are the exceptions.

From PQ the seat pass books consolidation churn. -/
theorem EpochStage.Edge.consolidationBalanceToConsume_eq {config : Config}
    {checks : SignatureChecks} {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : Edge config checks stage s t)
    (other : stage ≠ .registry ∧ stage ≠ .pendingDeposits)
    (seats : .pq ≤ fork → stage ≠ .seats := by intro _; decide) :
    t.slot = s.slot ∧ t.consolidationBalanceToConsume = s.consolidationBalanceToConsume := by
  refine ⟨edge.slot_eq, ?_⟩
  cases stage <;> simp only [Edge] at edge
  case registry | pendingDeposits => simp at other
  -- From PQ the seat pass books consolidation churn; before PQ it is the identity.
  case seats =>
    split at edge
    · exact absurd rfl (seats ‹_›)
    · subst edge
      rfl
  case justification =>
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
    · rfl
    · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
      rw [← rest]
  case rewards => rw [processRewardsAndPenalties_frame edge]
  case slashings => rw [processSlashings_frame edge]
  case effectiveBalances => rw [processEffectiveBalanceUpdates_frame edge]
  case slashingsReset =>
    obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    rfl
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    rfl
  case participation =>
    split at edge
    · subst edge
      rfl
    · rename_i early
      obtain ⟨u, computed, _, _, restored⟩ :=
        processParticipationRecordUpdates_eq (state := s) (Nat.lt_of_not_le early)
      obtain rfl := Except.ok.inj (computed.symm.trans edge)
      exact congrArg (·.consolidationBalanceToConsume) restored
  case reserveRewards =>
    split at edge
    · exact processReserveRewards_rel
        (fun a b => b.consolidationBalanceToConsume = a.consolidationBalanceToConsume)
        (fun _ => rfl)
        (fun one two => two.trans one)
        (fun ok => by obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp ok; rfl) edge
    · subst edge
      rfl
  case preregistrationExpiry =>
    split at edge
    · subst edge
      rfl
    · subst edge
      rfl
  case pendingConsolidations =>
    split at edge
    · simp only [processPendingConsolidations, bind, Except.bind, pure, Except.pure] at edge
      split at edge
      · cases edge
      split at edge
      · cases edge
      rename_i passed
      cases edge
      exact passPendingConsolidations_carry passed
    · subst edge
      rfl
  case history =>
    split at edge
    · unfold processHistoricalSummariesUpdate at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals rfl
    · unfold processHistoricalRootsUpdate at edge
      simp only [bind_ok_iff, liftAccessor_ok] at edge
      obtain ⟨_, _, edge⟩ := edge
      split at edge
      · simp only [bind_ok_iff, liftSsz_ok, pure, Except.pure, Except.ok.injEq] at edge
        obtain ⟨_, _, _, _, rfl⟩ := edge
        rfl
      · cases edge; rfl
  case syncCommittees =>
    split at edge
    · unfold processSyncCommitteeUpdates at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals rfl
    · subst edge
      rfl
  all_goals
    split at edge
    · first
        | rw [processInactivityUpdates_frame edge]
        | rw [processEth1DataReset_frame edge]
        | rw [processBuilderPendingPayments_eq edge]
        | (simp only [processProposerLookahead, processPtcWindow, bind_ok_iff, pure,
            Except.pure, Except.ok.injEq] at edge
           obtain ⟨_, _, _, _, rfl⟩ := edge
           rfl)
    · subst edge
      rfl

/-- Each exit epoch that a later state sets is one set before, or at most a given epoch.

At PQ a new validator that wins no seat exits at once, at the current epoch. -/
private def ExitEpochsKept (epoch : Nat) (state after : BeaconState preset fork) : Prop :=
  ∀ validator ∈ after.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
    (∃ old ∈ state.validators.data, old.exitEpoch = validator.exitEpoch) ∨
      validator.exitEpoch.toNat ≤ epoch

private theorem ExitEpochsKept.refl (epoch : Nat) (state : BeaconState preset fork) :
    ExitEpochsKept epoch state state :=
  fun validator member _ => .inl ⟨validator, member, rfl⟩

private theorem ExitEpochsKept.trans {epoch : Nat} {first second third : BeaconState preset fork}
    (one : ExitEpochsKept epoch first second) (two : ExitEpochsKept epoch second third) :
    ExitEpochsKept epoch first third := fun validator member set => by
  rcases two validator member set with ⟨middle, middleMember, same⟩ | low
  · rcases one middle middleMember (by rw [same]; exact set) with ⟨old, oldMember, same'⟩ | low
    · exact .inl ⟨old, oldMember, same'.trans same⟩
    · exact .inr (same ▸ low)
  · exact .inr low

/-- Two steps compose when the first keeps the slot, so both read the same current epoch. -/
private theorem ExitEpochsKept.trans_of_slot {first second third : BeaconState preset fork}
    (slot : second.slot = first.slot)
    (one : ExitEpochsKept (getCurrentEpoch first).toNat first second)
    (two : ExitEpochsKept (getCurrentEpoch second).toNat second third) :
    ExitEpochsKept (getCurrentEpoch first).toNat first third := by
  have epoch : getCurrentEpoch second = getCurrentEpoch first := by
    simp only [getCurrentEpoch, slot]
  rw [epoch] at two
  exact one.trans two

/-- A step that keeps the registry size and the exit epoch at each position sets no new exit. -/
private theorem ExitEpochsKept.of_frame {epoch : Nat} {state after : BeaconState preset fork}
    (size : after.validators.data.size = state.validators.data.size)
    (frame : ∀ (i : Nat) (old : Validator), state.validators.data[i]? = some old → ∃ next,
      after.validators.data[i]? = some next ∧ next.exitEpoch = old.exitEpoch) :
    ExitEpochsKept epoch state after := fun validator member _ => by
  obtain ⟨i, found⟩ := Array.getElem?_of_mem member
  have inside : i < state.validators.data.size :=
    size ▸ (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨next, read, same⟩ := frame i _ (Array.getElem?_eq_getElem inside)
  obtain rfl := Option.some.inj (read.symm.trans found)
  exact .inl ⟨_, Array.getElem_mem inside, same.symm⟩

/-- A later state keeps the slot and the exit queue.

Each exit epoch that it sets was set before, or is at most the current epoch. -/
private def ExitsKept (state after : BeaconState preset fork) : Prop :=
  after.slot = state.slot ∧ after.earliestExitEpoch = state.earliestExitEpoch ∧
    after.exitBalanceToConsume = state.exitBalanceToConsume ∧
    ExitEpochsKept (getCurrentEpoch state).toNat state after

private theorem ExitsKept.refl (state : BeaconState preset fork) : ExitsKept state state :=
  ⟨rfl, rfl, rfl, .refl _ state⟩

private theorem ExitsKept.trans {first second third : BeaconState preset fork}
    (one : ExitsKept first second) (two : ExitsKept second third) : ExitsKept first third :=
  ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
    .trans_of_slot one.1 one.2.2.2 two.2.2.2⟩

/-- A ceiling on the exit queue carries over to a later state that keeps the relation.

The ceiling must be at least the current epoch. -/
private theorem ExitsAtMost.of_kept {electra : .pectra ≤ fork} {bound : Nat}
    (kept : ExitsKept state after) (bounded : ExitsAtMost electra bound state)
    (current : (getCurrentEpoch state).toNat ≤ bound) :
    ExitsAtMost electra bound after := by
  refine ⟨by rw [kept.2.1]; exact bounded.1, fun validator member set => ?_⟩
  rcases kept.2.2.2 validator member set with ⟨old, oldMember, same⟩ | low
  · rw [← same] at set ⊢
    exact bounded.2 old oldMember set
  · omega

/-- A validator that a pending deposit adds has no exit epoch. -/
private theorem ExitEpochsKept.of_applyPendingDeposit {config : Config}
    {checks : SignatureChecks} {deposit : PendingDeposit} {epoch : Nat}
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    ExitEpochsKept epoch state after := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨-, added, add, same⟩
  · exact .refl _ _
  · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    exact .refl _ _
  -- The new validator has no exit epoch.
  have pushed : ExitEpochsKept epoch state added := by
    intro validator member set
    rw [addValidatorToRegistry_validators_eq_push add, Array.mem_push] at member
    rcases member with old | rfl
    · exact .inl ⟨validator, old, rfl⟩
    · exact absurd rfl set
  -- A registration writes no validator.
  rcases same with rfl | ⟨_, _, _, rfl⟩
  · exact pushed
  · exact pushed

/-- From PQ, a seat booking keeps the exit queue. -/
private theorem queueKept_moveToAttestingSet {config : Config} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} {index : ValidatorIndex} {balance : Gwei} {epoch : Epoch}
    (computed : moveToAttestingSet config s pq index balance = .ok (t, epoch)) :
    t.earliestExitEpoch = s.earliestExitEpoch ∧
      t.exitBalanceToConsume = s.exitBalanceToConsume := by
  unfold moveToAttestingSet at computed
  obtain ⟨⟨churned, booked⟩, churnOk, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨run, same⟩ := computeConsolidationEpochAndUpdateChurn_steps churnOk
  simp only [ConsolidationChurnRun.result, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨v, found, rest⟩ := bind_ok_iff.mp rest
  split at rest
  · obtain ⟨u, set, done⟩ := bind_ok_iff.mp rest
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at done
    obtain ⟨rfl, rfl⟩ := done
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    exact ⟨rfl, rfl⟩
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨rfl, rfl⟩ := rest
    exact ⟨rfl, rfl⟩

/-- From PQ, a replacement keeps the exit queue: it books a seat and dates a record. -/
private theorem queueKept_replaceAttestingValidator {config : Config} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} {replaced index : ValidatorIndex} {balance : Gwei}
    (computed : replaceAttestingValidator config s pq replaced index balance = .ok t) :
    t.earliestExitEpoch = s.earliestExitEpoch ∧
      t.exitBalanceToConsume = s.exitBalanceToConsume := by
  unfold replaceAttestingValidator at computed
  obtain ⟨⟨moved, _⟩, movedOk, rest⟩ := bind_ok_iff.mp computed
  have first := queueKept_moveToAttestingSet movedOk
  dsimp only at rest
  split at rest
  · split at rest
    · simp only [pure, Except.pure, Except.ok.injEq] at rest
      subst rest
      exact first
    · cases rest
  · cases rest

/-- From PQ, the seat updates keep the exit queue. -/
private theorem processSeatUpdates_queueKept {config : Config} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} (computed : processSeatUpdates config s pq = .ok t) :
    t.earliestExitEpoch = s.earliestExitEpoch ∧
      t.exitBalanceToConsume = s.exitBalanceToConsume := by
  unfold processSeatUpdates at computed
  obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · cases computed
    exact ⟨rfl, rfl⟩
  obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨seated, seatedOk, replacedOk⟩ := bind_ok_iff.mp computed
  let R := fun a b : BeaconState preset fork =>
    b.earliestExitEpoch = a.earliestExitEpoch ∧ b.exitBalanceToConsume = a.exitBalanceToConsume
  have lawRefl : ∀ a, R a a := fun _ => ⟨rfl, rfl⟩
  have lawTrans : ∀ {a b c}, R a b → R b c → R a c :=
    fun one two => ⟨two.1.trans one.1, two.2.trans one.2⟩
  have moves := foldlM_ok_rel R lawRefl lawTrans (fun a _ b step => by
      obtain ⟨_, _, step⟩ := bind_ok_iff.mp step
      obtain ⟨⟨b', _⟩, moved, done⟩ := bind_ok_iff.mp step
      simp only [pure, Except.pure, Except.ok.injEq] at done
      subst done
      exact queueKept_moveToAttestingSet moved) seatedOk
  have replaces := foldlM_ok_rel R lawRefl lawTrans (fun a _ b step => by
      obtain ⟨_, _, step⟩ := bind_ok_iff.mp step
      exact queueKept_replaceAttestingValidator step) replacedOk
  exact lawTrans moves replaces

/-- A seat booking changes a validator at most in its activation epoch, so it sets no exit. -/
private theorem ExitEpochsKept.of_seatBooked {bound epoch : Nat} {s t : BeaconState preset fork}
    (booked : SeatBooked bound s t) : ExitEpochsKept epoch s t :=
  .of_frame booked.2.1 fun i old found => by
    obtain ⟨w, later, rest, -⟩ := booked.2.2 i old found
    exact ⟨w, later, (congrArg Validator.exitEpoch rest :)⟩

/-- The unseated entrants exit at the current epoch, without exit churn.

So the step keeps the slot and the exit queue, and each exit it sets is at the current epoch. -/
private theorem exitUnseatedEntrants_kept {config : Config} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} (computed : exitUnseatedEntrants config s pq = .ok t) :
    ExitsKept s t := by
  -- Each exit writes one validator, with the exit epoch at the current epoch of `s`.
  obtain ⟨slot, queue, left, exits⟩ := exitUnseatedEntrants_of
    (fun a b : BeaconState preset fork => b.slot = a.slot ∧
      b.earliestExitEpoch = a.earliestExitEpoch ∧
      b.exitBalanceToConsume = a.exitBalanceToConsume ∧
      ExitEpochsKept (getCurrentEpoch s).toNat a b)
    (fun a => ⟨rfl, rfl, rfl, .refl _ a⟩)
    (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
      one.2.2.2.trans two.2.2.2⟩)
    (fun _ _ _ _ set => by
      obtain ⟨_, rfl⟩ := setValidatorAt_ok set
      refine ⟨rfl, rfl, rfl, fun validator member _ => ?_⟩
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
      rcases Array.mem_or_eq_of_mem_set member with old | rfl
      · exact .inl ⟨validator, old, rfl⟩
      · exact .inr (Nat.le_refl _))
    computed
  exact ⟨slot, queue, left, exits⟩

/-- An update of one effective balance keeps every exit epoch. -/
private theorem ExitEpochsKept.of_updateEffectiveBalance {index : Nat} {epoch : Nat}
    (computed : updateEffectiveBalance state index = .ok after) :
    ExitEpochsKept epoch state after := by
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨old, found, _, _, _, _, set⟩ := computed
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have read : state.validators.data[index] = old := by
    simpa [getValidatorAt, inside] using found
  intro validator member _
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set member with kept | rfl
  · exact .inl ⟨validator, kept, rfl⟩
  · exact .inl ⟨old, read ▸ Array.getElem_mem inside, rfl⟩

/-- From Electra, the pending deposits succeed only when the churn of deposits does. -/
private theorem depositChurnLimit_of_atFork {config : Config} {checks : SignatureChecks}
    {electra : .pectra ≤ fork}
    (computed : processPendingDepositsAtFork config checks state electra = .ok after) :
    ∃ churn, depositChurnLimit config state = .ok churn := by
  unfold processPendingDepositsAtFork at computed
  simp only [processPendingDeposits, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, _, churn, churnOk, -⟩ := computed
  exact ⟨churn, churnOk⟩

/-- Every epoch stage other than the registry updates keeps the slot and the exit queue.

Each exit epoch it sets was set before, or is at most the current epoch. -/
private theorem ExitsKept.of_edge {config : Config} {checks : SignatureChecks}
    {stage : EpochStage} {s t : BeaconState preset fork} (edge : Edge config checks stage s t)
    (other : stage ≠ .registry) : ExitsKept s t := by
  obtain ⟨epoch, carry⟩ := edge.exitQueue other
  refine ⟨edge.slot_eq, epoch, carry, ?_⟩
  by_cases plain : stage ≠ .pendingDeposits ∧ stage ≠ .effectiveBalances ∧
      (.pq ≤ fork → stage ≠ .pendingConsolidations) ∧ (.pq ≤ fork → stage ≠ .seats)
  · rw [ExitEpochsKept, edge.validators_eq ⟨other, plain.1, plain.2.1, plain.2.2.1⟩
      plain.2.2.2]
    exact ExitEpochsKept.refl _ s
  cases stage
  case seats =>
    -- From PQ the prune writes no validator, and the seat updates book only activations.
    --
    -- The unseated entrants exit at the current epoch.
    simp only [Edge] at edge
    split at edge
    · obtain ⟨pruned, seated, prunedOk, seatedOk, exitedOk⟩ := edge
      obtain ⟨-, -, -, prunedSlot, prunedValidators⟩ := pruneAttesterRecords_records prunedOk
      have booked := processSeatUpdates_seatBooked seatedOk
      have entrants := exitUnseatedEntrants_kept exitedOk
      have epoch : getCurrentEpoch seated = getCurrentEpoch s := by
        simp only [getCurrentEpoch, booked.1, prunedSlot]
      have last := entrants.2.2.2
      rw [epoch] at last
      have first : ExitEpochsKept (getCurrentEpoch s).toNat s pruned :=
        fun validator member _ => .inl ⟨validator, prunedValidators ▸ member, rfl⟩
      exact (first.trans (.of_seatBooked booked)).trans last
    · subst edge
      exact .refl _ _
  case pendingConsolidations =>
    -- From PQ the pass may raise an effective balance, but it keeps every other field.
    simp only [Edge] at edge
    split at edge
    · have kept := (processPendingConsolidations_kept edge).1
      intro validator member _
      obtain ⟨i, found⟩ := Array.getElem?_of_mem member
      have same := kept.2.2 i
      rw [found] at same
      cases read : s.validators.data[i]? with
      | none => simp [read] at same
      | some old =>
        simp only [read, Option.map_some, Option.some.injEq] at same
        refine .inl ⟨old, Array.mem_of_getElem? read, ?_⟩
        exact (congrArg Validator.exitEpoch same :).symm
    · subst edge
      exact .refl _ _
  case pendingDeposits =>
    simp only [Edge] at edge
    split at edge
    · unfold processPendingDepositsAtFork at edge
      obtain ⟨run, rfl⟩ := processPendingDeposits_applied edge
      -- The final write sets only the queue and the churn, so it keeps every validator.
      have kept := foldlM_ok_rel (g := applyPendingDeposit config checks)
        (ExitEpochsKept (getCurrentEpoch s).toNat) (ExitEpochsKept.refl _) ExitEpochsKept.trans
        (fun _ _ _ step => .of_applyPendingDeposit step) run.applies
      exact kept
    · subst edge
      exact .refl _ _
  case effectiveBalances =>
    simp only [Edge] at edge
    exact processEffectiveBalanceUpdates_induction (ExitEpochsKept _ s)
      (fun _ _ _ prior step => prior.trans (.of_updateEffectiveBalance step)) (.refl _ s) edge
  all_goals exact absurd ⟨nofun, nofun, fun _ => nofun, fun _ => nofun⟩ plain

/-- From Electra, one epoch keeps a ceiling on the exit queue, raised by the cost owed.

After the epoch, the end of the exit queue and each exit epoch that is set are at most a sum.

That sum is the ceiling plus the cost of the exits not yet started before the epoch.

To apply this again at the next epoch, the ceiling must grow by one more epoch. -/
theorem processEpoch_exits_of_electra {config : Config} {checks : SignatureChecks}
    -- The epoch must succeed.
    (electra : .pectra ≤ fork) (computed : processEpoch config checks state = .ok after)
    -- The registry stays within its limit, and its effective balances sum below 2^64.
    (within : state.RegistryWithinLimit) (summed : effectiveBalanceSum state < 2 ^ 64)
    -- The increment must be positive.
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT)
    -- The least churn and the largest exit churn must each be at least one increment.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    {ceiling : Nat}
    -- These and the bounds below on the exit queue are those that the registry updates need.
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    (bounded : ExitsAtMost electra ceiling state)
    (room : ceiling + exitCost preset state + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64 - 1)
    (carried : (state.exitBalanceToConsume electra).toNat + 3 * exitChurnCeiling config state <
      2 ^ 64) :
    ExitsAtMost electra (ceiling + exitCost preset state) after ∧
      -- The churn carried for exits is at most the larger of the one before and one churn bound.
      (after.exitBalanceToConsume electra).toNat ≤
        max (state.exitBalanceToConsume electra).toNat (exitChurnCeiling config state) := by
  obtain ⟨before, next, head, registryOk, tail⟩ := processEpoch_registryCut computed
  -- The steps before the registry updates keep the validators, the slot and the exit queue.
  obtain ⟨validators, slot, epoch, carry⟩ := head.transport
    (fun (first second : BeaconState preset fork) =>
      second.validators = first.validators ∧ second.slot = first.slot ∧
        second.earliestExitEpoch = first.earliestExitEpoch ∧
        second.exitBalanceToConsume = first.exitBalanceToConsume)
    (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
    (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
      two.2.2.2.trans one.2.2.2⟩)
    fun stage member _ _ ok => by
      have edge := action_cases.mp ok
      have queue := edge.exitQueue (by rintro rfl; simp at member)
      refine ⟨edge.validators_eq ⟨by rintro rfl; simp at member,
        by rintro rfl; simp at member, by rintro rfl; simp at member,
        fun _ => by rintro rfl; simp at member⟩
        (fun _ => by rintro rfl; simp at member), ?_, queue.1, queue.2⟩
      -- Every epoch stage keeps the slot, the reserve rewards included.
      exact edge.slot_eq
  -- The pending deposits after the registry updates succeed.
  --
  -- So the churn quotient of deposits, which is that of exits, is not 0.
  have quotient : (if .glamsterdam ≤ fork then config.CHURN_LIMIT_QUOTIENT_GLOAS
      else config.CHURN_LIMIT_QUOTIENT) ≠ 0 := by
    simp only [List.cons_append, List.nil_append] at tail
    obtain _ | ⟨_, rest⟩ := tail
    obtain _ | ⟨_, rest⟩ := rest
    obtain _ | ⟨deposits, -⟩ := rest
    simp only [action, electra, ↓reduceDIte] at deposits
    obtain ⟨_, churnOk⟩ := depositChurnLimit_of_atFork deposits
    exact churnQuotient_ne_zero_of_depositChurnLimit churnOk
  have costSame : exitCost preset before = exitCost preset state := by
    unfold exitCost
    rw [validators]
  have sumSame : effectiveBalanceSum before = effectiveBalanceSum state := by
    unfold effectiveBalanceSum
    rw [validators]
  have churnSame : exitChurnCeiling config before = exitChurnCeiling config state := by
    unfold exitChurnCeiling
    rw [sumSame]
  have epochSame : getCurrentEpoch before = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  -- From Electra, the registry updates bound the queue end and each exit epoch.
  --
  -- The bound is a ceiling plus the cost owed.
  --
  -- That cost counts each validator that has not started to exit.
  --
  -- Each one owes its effective balance in increments, plus one.
  --
  -- The cost is at most the sum of the effective balances in increments, plus the registry size.
  --
  -- So the ceiling rises by at most that amount in each epoch.
  --
  -- The registry updates move the exit queue by at most the cost owed.
  --
  -- From PQ they run the same pass with no activation.
  --
  -- The seat pass runs later, at `.seats`, and exits only at the current epoch.
  have withinBefore : before.RegistryWithinLimit := by
    unfold BeaconState.RegistryWithinLimit; rw [validators]; exact within
  have summedBefore : effectiveBalanceSum before < 2 ^ 64 := by rw [sumSame]; exact summed
  have firstBefore : (getCurrentEpoch before).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
      ceiling := by rw [epochSame]; exact first
  have queuedBefore : (before.earliestExitEpoch electra).toNat ≤ ceiling := by
    rw [epoch]; exact bounded.1
  have exitsBefore : ∀ validator ∈ before.validators.data,
      validator.exitEpoch ≠ FAR_FUTURE_EPOCH → validator.exitEpoch.toNat ≤ ceiling := by
    rw [validators]; exact bounded.2
  have roomBefore : ceiling + exitCost preset before +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64 - 1 := by
    rw [costSame]; exact room
  have carriedBefore : (before.exitBalanceToConsume electra).toNat +
      3 * exitChurnCeiling config before < 2 ^ 64 := by
    rw [churnSame, carry]; exact carried
  obtain ⟨middle, churned⟩ : ExitsAtMost electra (ceiling + exitCost preset state) next ∧
      (next.exitBalanceToConsume electra).toNat ≤
        max (state.exitBalanceToConsume electra).toNat (exitChurnCeiling config state) := by
    by_cases pq : .pq ≤ fork
    · -- From PQ the registry updates are the pass alone, with no activation.
      obtain ⟨queued, exits, carried'⟩ := foldlM_updateRegistryEntryElectra_exits
        (state := before) electra quotient withinBefore summedBefore increment minimum maximum
        ceiling firstBefore queuedBefore exitsBefore roomBefore carriedBefore
        (processRegistryUpdates_ok_of_pq pq registryOk)
      rw [costSame] at queued exits
      rw [churnSame, carry] at carried'
      exact ⟨⟨by omega, fun validator member set => by have := exits validator member set; omega⟩,
        carried'⟩
    · obtain ⟨registered, registeredOk, queued, exits, carried', -⟩ :=
        processRegistryUpdates_total_of_electra (config := config) before electra
          (Nat.lt_of_not_le pq) quotient withinBefore summedBefore increment minimum maximum
          ceiling firstBefore queuedBefore exitsBefore roomBefore carriedBefore
      obtain rfl : registered = _ :=
        Except.ok.inj (registeredOk.symm.trans registryOk)
      rw [costSame] at queued exits
      rw [churnSame, carry] at carried'
      exact ⟨⟨by omega, fun validator member set => by have := exits validator member set; omega⟩,
        carried'⟩
  -- The steps after the registry updates keep the exit queue and each exit epoch that is set.
  --
  -- A deposit adds a validator with no exit epoch, so it raises only the cost owed.
  --
  -- From PQ the seat pass exits the unseated entrants at once, at the current epoch.
  --
  -- The registry updates keep the slot, so that epoch is below the ceiling.
  have kept := tail.transport ExitsKept ExitsKept.refl (fun one two => one.trans two)
    fun stage member _ _ ok =>
      ExitsKept.of_edge (action_cases.mp ok)
          (by rintro rfl; simp [middleStages, tailStages] at member)
  have current : getCurrentEpoch next = getCurrentEpoch state := by
    have registrySlot := (show Edge config checks .registry before next from registryOk).slot_eq
    simp only [getCurrentEpoch, registrySlot, slot]
  refine ⟨middle.of_kept kept (by rw [current]; omega), ?_⟩
  rw [kept.2.2.1]
  exact churned

/-- Before Electra, one epoch keeps a ceiling on the exit epochs, raised by the registry size.

After the epoch, each exit epoch that is set is at most the ceiling plus the registry size.

At the next epoch, take this ceiling plus one, since the current epoch has risen by one. -/
theorem processEpoch_exits_of_lt_electra {config : Config} {checks : SignatureChecks}
    -- The epoch must succeed.
    (before : fork < .pectra) (computed : processEpoch config checks state = .ok after)
    {ceiling : Nat}
    -- The ceiling must be at least the first epoch at which a new exit can take effect.
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    -- Each exit epoch that is set must be at most the ceiling.
    (exits : ∀ validator ∈ state.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ ceiling)
    -- The ceiling plus the registry size and the withdrawal delay must stay below 2^64.
    --
    -- These are the bounds that the registry updates need.
    (room : ceiling + state.validators.data.size +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64) :
    ∀ validator ∈ after.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ ceiling + state.validators.data.size := by
  obtain ⟨middle, next, head, registryOk, tail⟩ := processEpoch_registryCut computed
  -- The steps before the registry updates keep the validators and the slot.
  obtain ⟨validators, slot⟩ := head.transport
    (fun (first second : BeaconState preset fork) =>
      second.validators = first.validators ∧ second.slot = first.slot)
    (fun _ => ⟨rfl, rfl⟩)
    (fun one two => ⟨two.1.trans one.1, two.2.trans one.2⟩)
    fun stage member _ _ ok => by
      have edge := action_cases.mp ok
      refine ⟨edge.validators_eq ⟨by rintro rfl; simp at member,
        by rintro rfl; simp at member, by rintro rfl; simp at member,
        fun _ => by rintro rfl; simp at member⟩
        (fun _ => by rintro rfl; simp at member), ?_⟩
      -- Every epoch stage keeps the slot, the reserve rewards included.
      exact edge.slot_eq
  have sizeSame : middle.validators.data.size = state.validators.data.size := by
    rw [validators]
  have epochSame : getCurrentEpoch middle = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  -- The registry updates succeed, so the churn quotient that they read is not 0.
  obtain ⟨_, _, _, _, churnOk, -⟩ := processRegistryUpdates_activationEpochs before registryOk
  -- They set each exit epoch to at most the ceiling plus the registry size.
  obtain ⟨registered, registeredOk, bounded⟩ :=
    processRegistryUpdates_total_of_lt_electra (config := config) middle before
      (getValidatorChurnLimit_ok_iff.mp churnOk).1 ceiling
      (by rw [epochSame]; exact first) (by rw [validators]; exact exits)
      (by rw [sizeSame]; exact room)
  obtain rfl : registered = _ :=
    Except.ok.inj (registeredOk.symm.trans registryOk)
  rw [sizeSame] at bounded
  -- The steps after the registry updates set no exit epoch above the current epoch.
  --
  -- So the ceiling rises by at most the registry size.
  have kept := tail.transport ExitsKept ExitsKept.refl (fun one two => one.trans two)
    fun stage member _ _ ok =>
      ExitsKept.of_edge (action_cases.mp ok)
          (by rintro rfl; simp [middleStages, tailStages] at member)
  have registrySlot := (show Edge config checks .registry middle _ from registryOk).slot_eq
  intro validator member set
  rcases kept.2.2.2 validator member set with ⟨old, oldMember, same⟩ | low
  · rw [← same] at set ⊢
    exact bounded old oldMember set
  · have current : getCurrentEpoch registered = getCurrentEpoch state := by
      simp only [getCurrentEpoch, registrySlot, slot]
    rw [current] at low
    omega

/-! ## The consolidation queue at PQ -/

/-- The later of the end of the consolidation queue and the first epoch an activation may take.

A booking of consolidation churn places its amount no earlier than this epoch. -/
def consolidationCursor (electra : .pectra ≤ fork) (state : BeaconState preset fork) : Nat :=
  max (state.earliestConsolidationEpoch electra).toNat
    ((getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)

/-- The epochs that bookings move the consolidation queue by: each its amount in churns, plus one.

Each booking is an amount and the positive churn it is booked at. -/
def bookingCost (bookings : List (Nat × Nat)) : Nat :=
  (bookings.map fun booking => booking.1 / booking.2 + 1).sum

theorem bookingCost_append (one two : List (Nat × Nat)) :
    bookingCost (one ++ two) = bookingCost one + bookingCost two := by
  simp [bookingCost]

/-- The churn a queue leaves is at most the larger of the churn it carried and its churn. -/
private theorem churnQueue_left_le {earliest first churn carried amount epoch left : UInt64}
    (computed : churnQueue earliest first churn carried amount = .ok (epoch, left)) :
    left.toNat ≤ max carried.toNat churn.toNat := by
  obtain ⟨-, spent, last⟩ := churnQueue_spend computed
  have available : (if earliest < max earliest first then churn else carried).toNat ≤
      max carried.toNat churn.toNat := by
    split <;> omega
  rcases last with same | below
  · rw [same, Nat.sub_self, Nat.zero_mul] at spent
    omega
  · omega

/-- From PQ, a seat booking leaves the carried consolidation churn within a bound.

The bound is the larger of the carried churn and the churn of the state it books on.

It needs a live epoch, since the booked epoch lies after the seed lookahead. -/
private theorem moveToAttestingSet_carry {config : Config} {pq : .pq ≤ fork}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {amount churn : Gwei} {epoch : Epoch}
    (moved : moveToAttestingSet config state pq index amount = .ok (after, epoch))
    (churnOk : getConsolidationChurnLimit config state = .ok churn) :
    (after.consolidationBalanceToConsume electra).toNat ≤
        max (state.consolidationBalanceToConsume electra).toNat churn.toNat ∧
      getCurrentEpoch state < FAR_FUTURE_EPOCH := by
  have low := (moveToAttestingSet_activation moved).1
  refine ⟨?_, UInt64.lt_iff_toNat_lt.mpr (by
    have := epoch.toNat_lt; change _ < 18446744073709551615; omega)⟩
  unfold moveToAttestingSet at moved
  obtain ⟨⟨churned, booked⟩, churnedOk, rest⟩ := bind_ok_iff.mp moved
  obtain ⟨run, same⟩ := computeConsolidationEpochAndUpdateChurn_steps churnedOk
  simp only [ConsolidationChurnRun.result, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  have perEq : run.perEpochChurn = churn := Except.ok.inj (run.perEpochChurnOk.symm.trans churnOk)
  subst perEq
  -- After the churn, the booking writes only the records and an activation epoch.
  have tail : after.consolidationBalanceToConsume electra = run.left := by
    obtain ⟨v, found, rest⟩ := bind_ok_iff.mp rest
    split at rest
    · obtain ⟨u, set, done⟩ := bind_ok_iff.mp rest
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at done
      obtain ⟨rfl, rfl⟩ := done
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      rfl
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨rfl, rfl⟩ := rest
      rfl
  rw [tail]
  exact churnQueue_left_le run.placed

/-- From PQ, a seat booking moves the queue by at most its amount in churns plus one epoch.

The churn is the consolidation churn limit of the state, which must be positive.

It keeps the slot. -/
theorem moveToAttestingSet_consolidationCursor {config : Config} {pq : .pq ≤ fork}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {amount churn : Gwei} {epoch : Epoch}
    (moved : moveToAttestingSet config state pq index amount = .ok (after, epoch))
    (churnOk : getConsolidationChurnLimit config state = .ok churn) (positive : 0 < churn.toNat) :
    after.slot = state.slot ∧ consolidationCursor electra after ≤
      consolidationCursor electra state + bookingCost [(amount.toNat, churn.toNat)] := by
  unfold moveToAttestingSet at moved
  obtain ⟨⟨churned, booked⟩, churnedOk, rest⟩ := bind_ok_iff.mp moved
  obtain ⟨run, same⟩ := computeConsolidationEpochAndUpdateChurn_steps churnedOk
  simp only [ConsolidationChurnRun.result, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  have perEq : run.perEpochChurn = churn := Except.ok.inj (run.perEpochChurnOk.symm.trans churnOk)
  subst perEq
  -- After the churn, the booking writes only the records and an activation epoch.
  have tail : after.slot = state.slot ∧
      after.earliestConsolidationEpoch electra = run.epoch := by
    obtain ⟨v, found, rest⟩ := bind_ok_iff.mp rest
    split at rest
    · obtain ⟨u, set, done⟩ := bind_ok_iff.mp rest
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at done
      obtain ⟨rfl, rfl⟩ := done
      obtain ⟨inside, rfl⟩ := setValidator_ok set
      exact ⟨rfl, rfl⟩
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨rfl, rfl⟩ := rest
      exact ⟨rfl, rfl⟩
  have firstValue := (computeActivationExitEpoch_ok_iff.mp run.firstEpochOk).2
  obtain ⟨placed, spent, last⟩ := churnQueue_spend run.placed
  have placedNat := UInt64.le_iff_toNat_le.mp placed
  have maxNat := UInt64.toNat_max (state.earliestConsolidationEpoch
    (Nat.le_trans (by decide) pq)) run.firstEpoch
  refine ⟨tail.1, ?_⟩
  have slotEpoch : getCurrentEpoch after = getCurrentEpoch state := by
    simp only [getCurrentEpoch, tail.1]
  simp only [consolidationCursor, bookingCost, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, tail.2, slotEpoch]
  rcases last with same | below
  · have := congrArg UInt64.toNat same
    rw [maxNat] at this
    have := Nat.zero_le (amount.toNat / run.perEpochChurn.toNat)
    omega
  · have step := epochs_le_div_add_one positive (Nat.le_refl run.perEpochChurn.toNat)
      (epochs := run.epoch.toNat - (state.earliestConsolidationEpoch
        (Nat.le_trans (by decide) pq) ⊔ run.firstEpoch).toNat)
      (amount := amount.toNat) (by omega) below
    rw [maxNat] at step placedNat
    have := Nat.zero_le (amount.toNat / run.perEpochChurn.toNat)
    omega

/-- From PQ, a replacement books one amount, at the churn of the state it starts from.

It keeps the slot. -/
private theorem replaceAttestingValidator_consolidationCursor {config : Config}
    {pq : .pq ≤ fork} {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    {replaced index : ValidatorIndex} {amount limit : Gwei}
    (run : replaceAttestingValidator config state pq replaced index amount = .ok after)
    (limitOk : getConsolidationChurnLimit config state = .ok limit)
    (above : preset.MIN_ACTIVATION_BALANCE.toNat < limit.toNat) :
    after.slot = state.slot ∧ ∃ bookings : List (Nat × Nat), bookings.length ≤ 1 ∧
      (∀ booking ∈ bookings, preset.MIN_ACTIVATION_BALANCE.toNat < booking.2 ∧
        booking.1 = amount.toNat) ∧
      consolidationCursor electra after ≤ consolidationCursor electra state + bookingCost bookings
    := by
  unfold replaceAttestingValidator at run
  obtain ⟨⟨moved, _⟩, movedOk, rest⟩ := bind_ok_iff.mp run
  obtain ⟨slot, cursor⟩ :=
    moveToAttestingSet_consolidationCursor (electra := electra) movedOk limitOk (by omega)
  have done : moved.slot = state.slot ∧ ∃ bookings : List (Nat × Nat), bookings.length ≤ 1 ∧
      (∀ booking ∈ bookings, preset.MIN_ACTIVATION_BALANCE.toNat < booking.2 ∧
        booking.1 = amount.toNat) ∧
      consolidationCursor electra moved ≤
        consolidationCursor electra state + bookingCost bookings :=
    ⟨slot, [(amount.toNat, limit.toNat)], by simp, by simp [above], cursor⟩
  -- Dating the leaving record writes only the attester records.
  dsimp only at rest
  split at rest
  · split at rest
    · simp only [pure, Except.pure, Except.ok.injEq] at rest
      subst rest
      exact done
    · cases rest
  · cases rest

/-- From PQ, a write of a balance keeps the consolidation churn, which reads effective balances. -/
private theorem churn_putBalance {config : Config} {state : BeaconState preset fork}
    (pq : .pq ≤ fork) (index : Nat) (inside : index < state.balances.data.size) (balance : Gwei) :
    getConsolidationChurnLimit config (state.putBalance index inside balance) =
      getConsolidationChurnLimit config state := by
  have total := getTotalActiveBalance_eq_of_attesting pq (s := state)
    (t := state.putBalance index inside balance) rfl
    (fun i => isAttestingValidator_eq_of_view (s := state)
      (t := state.putBalance index inside balance) rfl (fun _ => rfl) i _) (fun _ _ => rfl)
  simp only [getConsolidationChurnLimit, getBalanceChurnLimit, getActivationExitChurnLimit, total]

/-- At the far-future epoch no validator attests, since none is active then. -/
private theorem not_attesting_far' {pq : .pq ≤ fork} {s : BeaconState preset fork}
    {epoch : Epoch} (far : ¬ epoch < FAR_FUTURE_EPOCH) (i : ValidatorIndex) :
    isAttestingValidator s pq i epoch = false := by
  apply Bool.eq_false_iff.mpr
  intro attesting
  obtain ⟨-, active⟩ := AttestingKept.isAttestingValidator_iff.mp attesting
  obtain ⟨v, -, activeV⟩ := isActiveAt_eq_true_iff.mp active
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeV
  apply far
  refine UInt64.lt_of_lt_of_le activeV.2 (UInt64.le_iff_toNat_le.mpr ?_)
  have := v.exitEpoch.toNat_lt
  change _ ≤ 18446744073709551615
  omega

/-- The largest bid of a PQ admission: the larger of the two largest effective balances. -/
def bidCap (preset : Preset) : Nat :=
  max preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat preset.MIN_ACTIVATION_BALANCE.toNat

/-- The largest bid of an admission at a fork: `bidCap` before PQ.

From PQ compounding credentials can store a cap up to `MAX_EFFECTIVE_BALANCE_PQ`. -/
def bidCapAt (preset : Preset) (fork : Base.Fork) : Nat :=
  if .pq ≤ fork then max preset.MAX_EFFECTIVE_BALANCE_PQ.toNat (bidCap preset) else bidCap preset

private theorem getMaxEffectiveBalance_le_bidCap (validator : Validator) :
    (getMaxEffectiveBalance preset validator).toNat ≤ bidCap preset := by
  unfold getMaxEffectiveBalance bidCap
  split <;> omega

/-- From Electra, the cap of a validator is at most the largest bid of its fork.

From PQ a stored cap is at most `MAX_EFFECTIVE_BALANCE_PQ`. -/
theorem withdrawalMaxEffectiveBalance_le_bidCapAt (electra : .pectra ≤ fork)
    (validator : Validator) :
    (withdrawalMaxEffectiveBalance preset fork validator).toNat ≤ bidCapAt preset fork := by
  have old := getMaxEffectiveBalance_le_bidCap (preset := preset) validator
  unfold withdrawalMaxEffectiveBalance bidCapAt
  by_cases pq : Fork.pq ≤ fork
  · by_cases compounding : hasCompoundingWithdrawalCredential validator <;>
      simp only [pq, electra, compounding, decide_true, Bool.true_and, Bool.false_eq_true,
        ↓reduceIte]
    · split
      · rename_i within
        have fits := Nat.lt_of_le_of_lt within.2 (UInt64.toNat_lt _)
        simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]
        exact Nat.le_trans within.2 (Nat.le_max_left _ _)
      · unfold bidCap
        omega
    · exact Nat.le_trans old (Nat.le_max_right _ _)
  · simp only [pq, decide_false, Bool.false_and, Bool.false_eq_true, electra, ↓reduceIte]
    exact old

/-- The largest bid of a fork is at most that of PQ, the largest at any fork. -/
theorem bidCapAt_le_largest (fork : Base.Fork) :
    bidCapAt preset fork ≤ bidCapAt preset .pq := by
  unfold bidCapAt
  split <;> simp only [show Fork.pq ≤ Fork.pq from Nat.le_refl _, ↓reduceIte] <;> omega

/-- Every effective balance of a state is at most `bidCapAt`. -/
private def EffectiveBelow (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data, v.effectiveBalance.toNat ≤ bidCapAt preset fork

/-- From Electra, the bound of a validator's effective balance is at most its fork's largest bid.

From PQ a compounding bound also covers `MAX_EFFECTIVE_BALANCE_ELECTRA`, within `bidCap`. -/
theorem capBoundAt_le_bidCapAt (electra : .pectra ≤ fork) (v : Validator) :
    (capBoundAt preset fork v).toNat ≤ bidCapAt preset fork := by
  have within := withdrawalMaxEffectiveBalance_le_bidCapAt (preset := preset) electra v
  unfold capBoundAt
  split
  · rename_i pq
    have electraCap : preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ≤ bidCapAt preset fork := by
      unfold bidCapAt bidCap
      simp only [pq.1, ↓reduceIte]
      omega
    simp only [max]
    split <;> assumption
  · exact within

/-- From Electra, effective balances within their credential caps are at most `bidCapAt`. -/
private theorem EffectiveBelow.of_capped {s : BeaconState preset fork} (electra : .pectra ≤ fork)
    (capped : EffectiveBalancesCapped s) : EffectiveBelow s := by
  intro v member
  exact Nat.le_trans (UInt64.le_iff_toNat_le.mp (capped v member))
    (capBoundAt_le_bidCapAt electra v)

/-- A state with the same effective balances keeps them at most `bidCapAt`. -/
private theorem EffectiveBelow.of_effective {s t : BeaconState preset fork}
    (below : EffectiveBelow s)
    (same : t.validators.data.map (·.effectiveBalance) =
      s.validators.data.map (·.effectiveBalance)) : EffectiveBelow t := by
  intro w member
  have : w.effectiveBalance ∈ s.validators.data.map (·.effectiveBalance) :=
    same ▸ Array.mem_map_of_mem member
  obtain ⟨v, inS, eq⟩ := Array.mem_map.mp this
  exact eq ▸ below v inS

/-- A state whose validators change at most their activation epochs keeps the bound. -/
private theorem EffectiveBelow.of_seatBooked {bound : Nat} {s t : BeaconState preset fork}
    (below : EffectiveBelow s) (booked : SeatBooked bound s t) : EffectiveBelow t := by
  intro w member
  obtain ⟨i, read⟩ := Array.getElem?_of_mem member
  have inside : i < s.validators.data.size := by
    have := (Array.getElem?_eq_some_iff.mp read).1
    have := booked.2.1
    omega
  obtain ⟨v, readS⟩ : ∃ v, s.validators.data[i]? = some v :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  obtain ⟨w', readT, rest, -⟩ := booked.2.2 i v readS
  rw [read, Option.some.injEq] at readT
  subst readT
  have same : w.effectiveBalance = v.effectiveBalance :=
    (congrArg Validator.effectiveBalance rest :)
  rw [same]
  exact below v (Array.mem_of_getElem? readS)

/-- The seat balance of a validator is at most `bidCapAt` when its effective balance is. -/
private theorem getSeatEffectiveBalance_le_bidCapAt {s : BeaconState preset fork}
    {index : ValidatorIndex} {seat : Gwei} (pq : .pq ≤ fork) (below : EffectiveBelow s)
    (computed : getSeatEffectiveBalance s index = .ok seat) :
    seat.toNat ≤ bidCapAt preset fork := by
  unfold getSeatEffectiveBalance at computed
  obtain ⟨v, found, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, rest⟩ := bind_ok_iff.mp rest
  simp only [pure, Except.pure, Except.ok.injEq] at rest
  subst rest
  have own := below v (Array.mem_of_getElem? (getValidator_eq_ok_iff.mp found))
  have cap := withdrawalMaxEffectiveBalance_le_bidCapAt (preset := preset)
    (Nat.le_trans (by decide) pq) v
  rw [UInt64.toNat_max, UInt64.toNat_min]
  omega

/-- From PQ, what a seat booking keeps of a state `s`.

The slot stays. The records agree at its current epoch. Each validator changes at most its
activation epoch, from `FAR_FUTURE_EPOCH` to after the seed lookahead. -/
private def SeatHeld (pq : .pq ≤ fork) (s u : BeaconState preset fork) : Prop :=
  u.slot = s.slot ∧
    AttestingKept.Agree (getCurrentEpoch s) (records s pq) (records u pq) ∧
    SeatBooked ((getCurrentEpoch s).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) s u

/-- A seat booking keeps the consolidation churn limit.

The attesting set and the effective balance of each of its validators stay. -/
private theorem churn_of_seatHeld {config : Config} {pq : .pq ≤ fork}
    {s u : BeaconState preset fork} (held : SeatHeld pq s u) :
    getConsolidationChurnLimit config u = getConsolidationChurnLimit config s := by
  obtain ⟨slot, agree, booked⟩ := held
  -- A booked validator was not active and is not active yet at the current epoch.
  have active : ∀ p, isActiveAt u (getCurrentEpoch s) p = isActiveAt s (getCurrentEpoch s) p := by
    intro p
    cases read : s.validators.data[p]? with
    | none =>
      have missing : u.validators.data[p]? = none := by
        have size := booked.2.1
        rw [Array.getElem?_eq_none_iff] at read ⊢
        omega
      simp [isActiveAt, read, missing]
    | some v =>
      obtain ⟨w, later, rest, change⟩ := booked.2.2 p v read
      rcases change with same | ⟨far, low⟩
      · have : w = v := by rw [← rest, ← same]
        simp [isActiveAt, read, later, this]
      · have notW : isActiveValidator w (getCurrentEpoch s) = false := by
          simp only [isActiveValidator, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          left
          intro le
          have := UInt64.le_iff_toNat_le.mp le
          omega
        have notV : isActiveValidator v (getCurrentEpoch s) = false := by
          simp only [isActiveValidator, far, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases le : FAR_FUTURE_EPOCH ≤ getCurrentEpoch s
          · right
            intro lt
            have h1 := UInt64.le_iff_toNat_le.mp le
            have h2 := UInt64.lt_iff_toNat_lt.mp lt
            have := v.exitEpoch.toNat_lt
            change 18446744073709551615 ≤ _ at h1
            omega
          · exact .inl le
        simp [isActiveAt, read, later, notW, notV]
  have attesting : ∀ i, isAttestingValidator u pq i (getCurrentEpoch s) =
      isAttestingValidator s pq i (getCurrentEpoch s) := by
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [AttestingKept.isAttestingValidator_iff, AttestingKept.isAttestingValidator_iff,
      active, AttestingKept.RecordAt, AttestingKept.RecordAt, agree.covers_iff i]
  have effective : ∀ i, isAttestingValidator s pq i (getCurrentEpoch s) = true →
      balanceAt u i.toNat = balanceAt s i.toNat := by
    intro i _
    cases read : s.validators.data[i.toNat]? with
    | none =>
      have missing : u.validators.data[i.toNat]? = none := by
        have size := booked.2.1
        rw [Array.getElem?_eq_none_iff] at read ⊢
        omega
      simp [balanceAt, read, missing]
    | some v =>
      obtain ⟨w, later, rest, -⟩ := booked.2.2 _ v read
      have eff : w.effectiveBalance = v.effectiveBalance :=
        (congrArg Validator.effectiveBalance rest :)
      simp [balanceAt, read, later, eff]
  have total := getTotalActiveBalance_eq_of_attesting pq slot attesting effective
  have epoch : getCurrentEpoch u = getCurrentEpoch s := by simp only [getCurrentEpoch, slot]
  simp only [getConsolidationChurnLimit, getBalanceChurnLimit, getActivationExitChurnLimit, total]

/-- A booking that keeps what a seat booking keeps, read against `s`. -/
private theorem SeatHeld.trans {pq : .pq ≤ fork} {s u v : BeaconState preset fork}
    (one : SeatHeld pq s u) (two : SeatHeld pq u v) : SeatHeld pq s v := by
  have epoch : getCurrentEpoch u = getCurrentEpoch s := by simp only [getCurrentEpoch, one.1]
  obtain ⟨slot2, agree2, booked2⟩ := two
  rw [epoch] at agree2 booked2
  exact ⟨slot2.trans one.1, one.2.1.trans agree2, one.2.2.trans booked2⟩

/-- Bookings along a fold: each step books one amount at a churn above the least activation
balance, so the fold books one amount per item. -/
private theorem foldlM_bookings {α : Type} {electra : .pectra ≤ fork}
    {g : BeaconState preset fork → α → Except AccessorError (BeaconState preset fork)}
    (P : BeaconState preset fork → Prop) (Q : Nat × Nat → Prop) :
    ∀ {xs : List α}, (∀ b x b', x ∈ xs → P b → g b x = .ok b' → P b' ∧ b'.slot = b.slot ∧
      ∃ booking : Nat × Nat, Q booking ∧
        consolidationCursor electra b' ≤ consolidationCursor electra b + bookingCost [booking]) →
    ∀ {b b' : BeaconState preset fork}, P b → xs.foldlM g b = .ok b' →
      P b' ∧ b'.slot = b.slot ∧ ∃ bookings : List (Nat × Nat), bookings.length = xs.length ∧
        (∀ booking ∈ bookings, Q booking) ∧
        consolidationCursor electra b' ≤ consolidationCursor electra b + bookingCost bookings
  | [], _, _, _, holds, computed => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨holds, rfl, [], rfl, by simp, by simp [bookingCost]⟩
  | x :: rest, step, b, b', holds, computed => by
    simp only [List.foldlM_cons, bind, Except.bind] at computed
    split at computed
    · cases computed
    rename_i m stepOk
    obtain ⟨heldM, slotM, booking, good, cursorM⟩ :=
      step b x m List.mem_cons_self holds stepOk
    obtain ⟨heldB, slotB, bookings, length, each, cursorB⟩ :=
      foldlM_bookings P Q (fun b x b' member => step b x b' (List.mem_cons_of_mem _ member))
        heldM computed
    refine ⟨heldB, slotB.trans slotM, booking :: bookings, by simp [length], ?_, ?_⟩
    · intro entry member
      rcases List.mem_cons.mp member with rfl | later
      · exact good
      · exact each entry later
    · have split : bookingCost (booking :: bookings) = bookingCost [booking] + bookingCost bookings :=
        bookingCost_append [booking] bookings
      omega

/-- What a seat or deposit booking satisfies, read against the state `s` it starts from. -/
private def SeatQ (s : BeaconState preset fork) (booking : Nat × Nat) : Prop :=
  preset.MIN_ACTIVATION_BALANCE.toNat < booking.2 ∧ booking.1 < 2 ^ 64 ∧
    (EffectiveBelow s → booking.1 ≤ bidCapAt preset fork)

/-- A seat booking writes only activation epochs, so it keeps every effective balance. -/
private theorem effective_of_seatBooked {bound : Nat} {s t : BeaconState preset fork}
    (booked : SeatBooked bound s t) :
    t.validators.data.map (·.effectiveBalance) = s.validators.data.map (·.effectiveBalance) := by
  apply Array.ext (by simp only [Array.size_map]; exact booked.2.1)
  intro j inT inS
  simp only [Array.size_map] at inT inS
  obtain ⟨w, read, wv, -⟩ := booked.2.2 j _ (Array.getElem?_eq_getElem inS)
  rw [Array.getElem?_eq_getElem inT, Option.some.injEq] at read
  rw [Array.getElem_map, Array.getElem_map, read]
  conv => rhs; rw [← wv]

/-- The seat updates, with the carried consolidation churn.

Each booking is at the churn of `s`.

So the carried churn after them is at most the larger of the one before and that churn. -/
private theorem processSeatUpdates_cursorCarry {config : Config} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    (follow : RecordsFollowActivation s pq)
    (computed : processSeatUpdates config s pq = .ok t) :
    t.slot = s.slot ∧
    ((∀ v ∈ s.validators.data, v.effectiveBalance.toNat ≤ bidCapAt preset fork) →
      ∀ v ∈ t.validators.data, v.effectiveBalance.toNat ≤ bidCapAt preset fork) ∧
    (∃ bookings : List (Nat × Nat),
      bookings.length ≤ min config.MAX_ACTIVE_VALIDATORS.toNat s.validators.data.size ∧
      (∀ booking ∈ bookings, preset.MIN_ACTIVATION_BALANCE.toNat < booking.2 ∧
        booking.1 < 2 ^ 64 ∧
        ((∀ v ∈ s.validators.data, v.effectiveBalance.toNat ≤ bidCapAt preset fork) →
          booking.1 ≤ bidCapAt preset fork)) ∧
      consolidationCursor electra t ≤ consolidationCursor electra s + bookingCost bookings) ∧
    (t.validators.data.map (·.effectiveBalance) = s.validators.data.map (·.effectiveBalance)) ∧
    ∀ churn : Gwei, getConsolidationChurnLimit config s = .ok churn →
      (t.consolidationBalanceToConsume electra).toNat ≤
        max (s.consolidationBalanceToConsume electra).toNat churn.toNat := by
  unfold processSeatUpdates at computed
  obtain ⟨limit, limitOk, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · cases computed
    exact ⟨rfl, id, ⟨[], by simp, by simp, by simp [bookingCost]⟩, rfl,
      fun _ _ => le_max_left _ _⟩
  rename_i enabled
  have above : preset.MIN_ACTIVATION_BALANCE.toNat < limit.toNat :=
    UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp enabled)
  dsimp only at computed
  obtain ⟨outside, outsideOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨seated, seatedOk, replacedOk⟩ := bind_ok_iff.mp computed
  have fixed : (getCurrentEpoch s).toNat ≤
      (getCurrentEpoch s).toNat + preset.MAX_SEED_LOOKAHEAD.toNat := Nat.le_add_right _ _
  -- A booking from a held state is at the churn of `s`.
  have book {u u' : BeaconState preset fork} {index : ValidatorIndex} {balance : Gwei}
      {b : Epoch} (held : SeatHeld pq s u)
      (moved : moveToAttestingSet config u pq index balance = .ok (u', b)) :
      SeatHeld pq u u' ∧ u'.slot = u.slot ∧
        consolidationCursor electra u' ≤
          consolidationCursor electra u + bookingCost [(balance.toNat, limit.toNat)] ∧
        (u'.consolidationBalanceToConsume electra).toNat ≤
          max (u.consolidationBalanceToConsume electra).toNat limit.toNat := by
    have epoch : getCurrentEpoch u = getCurrentEpoch s := by simp only [getCurrentEpoch, held.1]
    have churn : getConsolidationChurnLimit config u = .ok limit :=
      (churn_of_seatHeld held).trans limitOk
    obtain ⟨slot, cursor⟩ := moveToAttestingSet_consolidationCursor (electra := electra) moved
      churn (by omega)
    obtain ⟨-, agree⟩ := AttestingKept.agree_moveToAttestingSet
      (Nat.le_add_right (getCurrentEpoch u).toNat _) moved
    obtain ⟨low, -, size, each⟩ := moveToAttestingSet_activation moved
    refine ⟨⟨slot, agree, slot, size, fun i v read => ?_⟩, slot, cursor,
      (moveToAttestingSet_carry moved churn).1⟩
    obtain ⟨w, later, rest, change⟩ := each i v read
    exact ⟨w, later, rest, change.imp_right fun ⟨isFar, eq⟩ => ⟨isFar, eq ▸ low⟩⟩
  -- The newcomers take the free seats first.
  obtain ⟨heldS, slotS, moves, movesLength, movesEach, movesCursor⟩ :=
    foldlM_bookings (electra := electra) (fun u => SeatHeld pq s u ∧
        (u.consolidationBalanceToConsume electra).toNat ≤
          max (s.consolidationBalanceToConsume electra).toNat limit.toNat) (SeatQ s)
      (fun u index u' _ held step => by
        obtain ⟨seat, seatOk, step⟩ := bind_ok_iff.mp step
        obtain ⟨⟨w, b⟩, moved, done⟩ := bind_ok_iff.mp step
        simp only [pure, Except.pure, Except.ok.injEq] at done
        subst done
        obtain ⟨heldStep, slot, cursor, carry⟩ := book held.1 moved
        exact ⟨⟨held.1.trans heldStep, by have := held.2; omega⟩, slot, (seat.toNat, limit.toNat),
          ⟨above, seat.toNat_lt, fun below =>
            getSeatEffectiveBalance_le_bidCapAt pq (EffectiveBelow.of_seatBooked below held.1.2.2)
              seatOk⟩, cursor⟩)
      (show _ from ⟨⟨rfl, .refl _ _, .refl _ _⟩, le_max_left _ _⟩) seatedOk
  -- Each remaining newcomer replaces the next displaced holder.
  obtain ⟨heldT, slotT, replaces, replacesLength, replacesEach, replacesCursor⟩ :=
    foldlM_bookings (electra := electra) (fun u => SeatHeld pq s u ∧
        (u.consolidationBalanceToConsume electra).toNat ≤
          max (s.consolidationBalanceToConsume electra).toNat limit.toNat) (SeatQ s)
      (fun u pair u' member heldBoth step => by
        have held := heldBoth.1
        obtain ⟨seat, seatOk, step⟩ := bind_ok_iff.mp step
        have epochU : getCurrentEpoch u = getCurrentEpoch s := by
          simp only [getCurrentEpoch, held.1]
        obtain ⟨newcomer, displaced⟩ := List.of_mem_zip member
        -- A booking succeeds only before the far future.
        have far : getCurrentEpoch s < FAR_FUTURE_EPOCH := by
          have peek := step
          unfold replaceAttestingValidator at peek
          obtain ⟨⟨_, b⟩, moved, -⟩ := bind_ok_iff.mp peek
          obtain ⟨low, -⟩ := moveToAttestingSet_activation moved
          rw [epochU] at low
          have := b.toNat_lt
          exact UInt64.lt_iff_toNat_lt.mpr (by change _ < 18446744073709551615; omega)
        -- The newcomer's records start after the epoch.
        have entrant := held.2.1.starts (by
          have member := List.mem_of_mem_drop newcomer
          rw [List.mem_filter] at member
          have candidate : isSeatCandidate s pq pair.1 = true := by
            have := List.mem_of_mem_take member.1
            rw [List.mem_mergeSort, List.mem_filter] at this
            exact this.2
          exact AttestingKept.starts_of_newcomer follow far candidate (by simpa using member.2))
        -- The displaced holder's first record ends after the epoch.
        have holder : ∀ k (h : k < (records u pq).length),
            (records u pq).findIdx? (·.validatorIndex == pair.2) = some k →
              getCurrentEpoch s < (records u pq)[k].attesterExitEpoch := by
          intro k h position
          rw [List.mem_map] at displaced
          obtain ⟨entry, listed, named⟩ := displaced
          have holding := AttestingKept.mem_holders_of_outside outsideOk
            (List.mem_mergeSort.mp listed)
          rw [named, List.mem_filter] at holding
          have seatHeld : hasSeat s pq pair.2 = true := (List.mem_filter.mp holding.1).2
          obtain ⟨r, found, noExit⟩ := AttestingKept.find?_of_hasSeat seatHeld
          obtain ⟨k', h', position', late⟩ := held.2.1.ends found (by rw [noExit]; exact far)
          rw [position] at position'
          cases position'
          exact late
        obtain ⟨slotR, agreeR⟩ := AttestingKept.agree_replaceAttestingValidator
          (by rw [epochU]; exact fixed) entrant holder step
        -- The replacement books the newcomer, then dates a record.
        unfold replaceAttestingValidator at step
        obtain ⟨⟨m, b⟩, moved, rest⟩ := bind_ok_iff.mp step
        obtain ⟨heldM, slotM, cursor, carry⟩ := book held moved
        have finish : u'.slot = m.slot ∧
            consolidationCursor electra u' = consolidationCursor electra m ∧
            u'.validators = m.validators ∧
            u'.consolidationBalanceToConsume = m.consolidationBalanceToConsume := by
          dsimp only at rest
          split at rest
          · split at rest
            · simp only [pure, Except.pure, Except.ok.injEq] at rest
              subst rest
              exact ⟨rfl, rfl, rfl, rfl⟩
            · cases rest
          · cases rest
        have booked : SeatBooked ((getCurrentEpoch s).toNat + 1 +
            preset.MAX_SEED_LOOKAHEAD.toNat) u u' := by
          have bookedM := heldM.2.2
          rw [epochU] at bookedM
          refine ⟨finish.1.trans bookedM.1, by rw [finish.2.2.1]; exact bookedM.2.1,
            fun i v read => ?_⟩
          rw [finish.2.2.1]
          exact bookedM.2.2 i v read
        have heldStep : SeatHeld pq u u' := ⟨slotR, epochU ▸ agreeR, epochU ▸ booked⟩
        refine ⟨⟨held.trans heldStep, by
            rw [finish.2.2.2]; have := heldBoth.2; omega⟩, slotR, (seat.toNat, limit.toNat),
          ⟨above, seat.toNat_lt, fun below =>
            getSeatEffectiveBalance_le_bidCapAt pq (EffectiveBelow.of_seatBooked below held.2.2)
              seatOk⟩, ?_⟩
        rw [finish.2.1]
        exact cursor)
      heldS replacedOk
  -- At most one booking per newcomer, and the newcomers are among the top candidates.
  have topLength : (getTopSeatCandidates config s pq).length ≤
      min config.MAX_ACTIVE_VALIDATORS.toNat s.validators.data.size := by
    unfold getTopSeatCandidates
    simp only [List.length_take, List.length_mergeSort]
    have := List.length_filter_le (isSeatCandidate s pq)
      ((List.range s.validators.data.size).map (·.toUInt64))
    simp only [List.length_map, List.length_range] at this
    omega
  have newcomersLength := List.length_filter_le (fun index =>
    !(getSeatHolders s pq).contains index) (getTopSeatCandidates config s pq)
  refine ⟨slotT.trans slotS, fun below => EffectiveBelow.of_seatBooked below heldT.1.2.2,
    ⟨moves ++ replaces, ?_, ?_, ?_⟩, effective_of_seatBooked heldT.1.2.2,
    fun churn churnOk => ?_⟩
  · simp only [List.length_append, movesLength, replacesLength, List.length_take,
      List.length_zip, List.length_drop]
    omega
  · intro booking member
    rcases List.mem_append.mp member with early | late
    · exact movesEach booking early
    · exact replacesEach booking late
  · rw [bookingCost_append]
    omega
  · obtain rfl := Except.ok.inj (churnOk.symm.trans limitOk)
    exact heldT.2

/-- From PQ, the seat updates book at most one amount per seat they can fill.

Each booking is at a churn above the least activation balance.

It is at most `bidCapAt` when every effective balance is.

The records must follow activation. -/
theorem processSeatUpdates_consolidationCursor {config : Config} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    (follow : RecordsFollowActivation s pq)
    (computed : processSeatUpdates config s pq = .ok t) :
    t.slot = s.slot ∧
    ((∀ v ∈ s.validators.data, v.effectiveBalance.toNat ≤ bidCapAt preset fork) →
      ∀ v ∈ t.validators.data, v.effectiveBalance.toNat ≤ bidCapAt preset fork) ∧
    ∃ bookings : List (Nat × Nat),
      bookings.length ≤ min config.MAX_ACTIVE_VALIDATORS.toNat s.validators.data.size ∧
      (∀ booking ∈ bookings, preset.MIN_ACTIVATION_BALANCE.toNat < booking.2 ∧
        booking.1 < 2 ^ 64 ∧
        ((∀ v ∈ s.validators.data, v.effectiveBalance.toNat ≤ bidCapAt preset fork) →
          booking.1 ≤ bidCapAt preset fork)) ∧
      consolidationCursor electra t ≤ consolidationCursor electra s + bookingCost bookings := by
  obtain ⟨slot, below, cursor, -⟩ := processSeatUpdates_cursorCarry (electra := electra) follow
    computed
  exact ⟨slot, below, cursor⟩

/-- A write of a validator with the same effective balance keeps the effective balances. -/
private theorem effectiveBalances_putValidator {state : BeaconState preset fork} {index : Nat}
    (inside : index < state.validators.data.size) {validator : Validator}
    (same : validator.effectiveBalance = state.validators.data[index].effectiveBalance) :
    (state.putValidator index inside validator).validators.data.map (·.effectiveBalance) =
      state.validators.data.map (·.effectiveBalance) := by
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set]
  apply Array.ext (by simp)
  intro position _ _
  simp only [Array.getElem_map, Array.getElem_set]
  split
  · subst_vars
    exact same
  · rfl

/-- One registry update from Electra keeps the slot, the consolidation queue and each effective
balance. -/
private def RegistryPassKept (s t : BeaconState preset fork) : Prop :=
  t.slot = s.slot ∧ t.earliestConsolidationEpoch = s.earliestConsolidationEpoch ∧
    t.validators.data.map (·.effectiveBalance) = s.validators.data.map (·.effectiveBalance) ∧
    t.consolidationBalanceToConsume = s.consolidationBalanceToConsume

private theorem registryPassKept_setValidatorAt {s t : BeaconState preset fork} {index : Nat}
    {old validator : Validator} (found : getValidatorAt s index = .ok old)
    (set : s.setValidatorAt index validator = .ok t)
    (same : validator.effectiveBalance = old.effectiveBalance) : RegistryPassKept s t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have read : s.validators.data[index] = old := by
    simpa [getValidatorAt, inside] using found
  exact ⟨rfl, rfl, effectiveBalances_putValidator inside (read ▸ same), rfl⟩

private theorem registryPassKept_exit {config : Config} {s t : BeaconState preset fork}
    {index : ValidatorIndex} (computed : initiateValidatorExit config s index = .ok t) :
    RegistryPassKept s t := by
  refine ⟨(frame_initiateValidatorExit computed).slot, consolidationKept_exit computed, ?_,
    carryKept_exit computed⟩
  obtain ⟨validator, found, ⟨_, rfl⟩ | ⟨_, queued, _, _, queue, _, set⟩⟩ :=
    initiateValidatorExit_ok computed
  · rfl
  · have same := (exitQueue_validators_removed queue).1
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    have read : queued.validators.data[index.toNat] = validator := by
      have := getValidator_eq_ok_iff.mp found
      simp only [← same] at this
      exact Option.some.inj ((Array.getElem?_eq_getElem inside).symm.trans this)
    rw [effectiveBalances_putValidator inside (by rw [read]), same]

/-- From Electra, the pass of the registry updates keeps the slot, the consolidation queue and
each effective balance. -/
private theorem registryPassKept_foldlM {config : Config} {activationEpoch : Epoch}
    {indices : List Nat} {s t : BeaconState preset fork}
    (folded : indices.foldlM (updateRegistryEntryElectra config activationEpoch) s = .ok t) :
    RegistryPassKept s t := by
  refine foldlM_ok_rel RegistryPassKept (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
    (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
      two.2.2.2.trans one.2.2.2⟩)
    (fun a index b ok => ?_) folded
  simp only [updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, found, ok⟩ := ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, set⟩ := ok
    exact registryPassKept_setValidatorAt found set rfl
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨_, _, exited⟩ := ok
    exact registryPassKept_exit exited
  split at ok
  · exact registryPassKept_setValidatorAt found (liftAccessor_ok.mp ok) rfl
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    exact ok ▸ ⟨rfl, rfl, rfl, rfl⟩

/-- A new validator keeps the slot and the consolidation cursor. -/
private theorem consolidationCursor_addValidator {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} {pubkey : Cryptography.Bls.BLSPubkey}
    {credentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry s pubkey credentials amount = .ok t) :
    t.slot = s.slot ∧ consolidationCursor electra t = consolidationCursor electra s := by
  unfold addValidatorToRegistry at computed
  split at computed
  · simp only [addValidatorToRegistryAltair, bind_ok_iff, liftAccessor_ok,
      pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := computed
    exact ⟨rfl, rfl⟩
  · split at computed <;> cases computed
    exact ⟨rfl, rfl⟩

/-- A write of a validator with an effective balance at most `bidCapAt` keeps the bound. -/
private theorem EffectiveBelow.of_putValidator {s : BeaconState preset fork} {i : Nat}
    {inside : i < s.validators.data.size} {v : Validator} (below : EffectiveBelow s)
    (small : v.effectiveBalance.toNat ≤ bidCapAt preset fork) :
    EffectiveBelow (s.putValidator i inside v) := by
  intro w member
  simp only [BeaconState.putValidator] at member
  rcases Array.mem_or_eq_of_mem_set (by simpa using member) with old | rfl
  · exact below w old
  · exact small

/-- From PQ, a seat booking keeps every effective balance at most `bidCapAt`. -/
private theorem EffectiveBelow.of_moveToAttestingSet {config : Config} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} {index : ValidatorIndex} {amount : Gwei} {epoch : Epoch}
    (below : EffectiveBelow s)
    (moved : moveToAttestingSet config s pq index amount = .ok (t, epoch)) :
    EffectiveBelow t := by
  obtain ⟨-, slot, size, each⟩ := moveToAttestingSet_activation moved
  refine EffectiveBelow.of_seatBooked (bound := 0) below ⟨slot, size, fun i v read => ?_⟩
  obtain ⟨w, later, rest, change⟩ := each i v read
  exact ⟨w, later, rest, change.imp_right fun ⟨isFar, _⟩ => ⟨isFar, Nat.zero_le _⟩⟩

/-- Every write that an epoch step makes keeps or raises the end of the consolidation queue.

A PQ booking places its amount no earlier than that end. -/
private theorem consolidationRaisedLaws : EpochFrameLaws (fork := fork) (preset := preset)
    fun s t => ∀ electra,
      s.earliestConsolidationEpoch electra ≤ t.earliestConsolidationEpoch electra where
  refl _ _ := UInt64.le_refl _
  trans one two electra := UInt64.le_trans (one electra) (two electra)
  setValidatorAt set _ _ _ _ _ electra :=
    UInt64.le_of_eq (congrFun (consolidationKept_setValidatorAt set) electra).symm
  increaseBalance ok electra := by
    obtain ⟨_, set⟩ := increaseBalance_ok ok
    exact UInt64.le_of_eq (congrFun (consolidationKept_setBalance set) electra).symm
  decreaseBalance ok electra := by
    obtain ⟨_, set⟩ := decreaseBalance_ok ok
    exact UInt64.le_of_eq (congrFun (consolidationKept_setBalance set) electra).symm
  initiateValidatorExit ok electra :=
    UInt64.le_of_eq (congrFun (consolidationKept_exit ok) electra).symm
  addValidatorToRegistry added _ electra :=
    UInt64.le_of_eq (congrFun (consolidationKept_addValidator added) electra).symm
  bookConsolidation _ _ _ _ _ _ _ _ booked _ := by
    have placed := (churnQueue_spend booked).1
    rw [UInt64.max_def] at placed
    split at placed
    · exact UInt64.le_trans (by assumption) placed
    · exact placed
  registerDepositIdentity _ _ _ _ _ _ _ _ := UInt64.le_refl _
  eth1DataVotes _ _ _ := UInt64.le_refl _
  inactivityScores _ _ _ := UInt64.le_refl _
  slashings _ _ _ := UInt64.le_refl _
  randaoMixes _ _ _ := UInt64.le_refl _
  historicalRoots _ _ _ := UInt64.le_refl _
  historicalSummaries _ _ _ := UInt64.le_refl _
  participationRecords _ _ := UInt64.le_refl _
  pendingConsolidations _ _ _ := UInt64.le_refl _
  syncCommittees _ _ _ _ := UInt64.le_refl _
  proposerLookahead _ _ _ := UInt64.le_refl _
  ptcWindow _ _ _ := UInt64.le_refl _
  preregistrationExpiry _ _ _ := UInt64.le_refl _
  pendingDeposits _ _ _ _ := UInt64.le_refl _
  recordsPush _ _ _ _ := UInt64.le_refl _
  recordsPrune _ _ _ _ _ := UInt64.le_refl _
  recordsSet _ _ _ _ _ := UInt64.le_refl _

/-- No step of an epoch lowers the end of the consolidation queue, at every fork. -/
theorem processEpoch_earliestConsolidationEpoch_le {config : Config} {checks : SignatureChecks}
    (computed : processEpoch config checks state = .ok after) (electra : .pectra ≤ fork) :
    state.earliestConsolidationEpoch electra ≤ after.earliestConsolidationEpoch electra := by
  refine (processEpoch_trace computed).transport
    (fun s t => ∀ electra,
      s.earliestConsolidationEpoch electra ≤ t.earliestConsolidationEpoch electra)
    consolidationRaisedLaws.refl (fun one two => consolidationRaisedLaws.trans one two)
    (fun stage _ s t ok => ?_) electra
  have edge := action_cases.mp ok
  by_cases deposits : stage = .pendingDeposits
  · subst deposits
    simp only [Edge, electra, ↓reduceDIte] at edge
    exact consolidationRaisedLaws.processPendingDepositsAtFork edge
  by_cases registry : stage = .registry
  · subst registry
    exact consolidationRaisedLaws.toEpochStepLaws.epochEdge (stage := .registry)
      ⟨nofun, nofun, nofun, nofun⟩ ok
  by_cases seats : stage = .seats
  · subst seats
    exact consolidationRaisedLaws.toEpochStepLaws.epochEdge (stage := .seats)
      ⟨nofun, nofun, nofun, nofun⟩ ok
  intro electra
  exact UInt64.le_of_eq
    (congrFun (edge.earliestConsolidationEpoch_eq ⟨registry, deposits⟩ fun _ => seats).2
      electra).symm

/-- Stages keep the cursor, except the registry updates, the pending deposits and the seat pass. -/
private theorem EpochTrace.consolidationCursor_eq {config : Config} {checks : SignatureChecks}
    {stages : List EpochStage} {s t : BeaconState preset fork} (electra : .pectra ≤ fork)
    (other : ∀ stage ∈ stages, stage ≠ .registry ∧ stage ≠ .pendingDeposits ∧ stage ≠ .seats)
    (trace : EpochTrace (action config checks) stages s t) :
    consolidationCursor electra t = consolidationCursor electra s := by
  obtain ⟨slot, cursor⟩ := trace.transport
    (fun (a b : BeaconState preset fork) =>
      b.slot = a.slot ∧ b.earliestConsolidationEpoch = a.earliestConsolidationEpoch)
    (fun _ => ⟨rfl, rfl⟩) (fun one two => ⟨two.1.trans one.1, two.2.trans one.2⟩)
    fun stage member _ _ ok =>
      (action_cases.mp ok).earliestConsolidationEpoch_eq ⟨(other stage member).1,
        (other stage member).2.1⟩ fun _ => (other stage member).2.2
  simp only [consolidationCursor, getCurrentEpoch, slot, cursor]

/-- A state with the same validators keeps every effective balance at most `bidCapAt`. -/
private theorem EffectiveBelow.of_validators {s t : BeaconState preset fork}
    (below : EffectiveBelow s) (same : t.validators = s.validators) : EffectiveBelow t := by
  intro w member
  rw [same] at member
  exact below w member

/-- The exits of the unseated entrants keep every effective balance at most `bidCapAt`. -/
private theorem EffectiveBelow.of_exitUnseatedEntrants {config : Config} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} (below : EffectiveBelow s)
    (computed : exitUnseatedEntrants config s pq = .ok t) : EffectiveBelow t :=
  exitUnseatedEntrants_of (fun a b : BeaconState preset fork => EffectiveBelow a → EffectiveBelow b)
    (fun _ => id) (fun one two => two ∘ one)
    (fun {_ _ _ v _} found _ _ _ set held => by
      obtain ⟨_, rfl⟩ := setValidatorAt_ok set
      exact held.of_putValidator
        (held v (Array.mem_of_getElem? (getValidatorAt_eq_ok_iff.mp found))))
    computed below

/-- From PQ, the unseated entrants exit without exit churn, so the consolidation queue stays. -/
private theorem exitUnseatedEntrants_cursor {config : Config} {electra : .pectra ≤ fork}
    {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    (computed : exitUnseatedEntrants config s pq = .ok t) :
    consolidationCursor electra t = consolidationCursor electra s := by
  have kept : t.slot = s.slot ∧ t.earliestConsolidationEpoch = s.earliestConsolidationEpoch :=
    exitUnseatedEntrants_of (fun a b : BeaconState preset fork =>
        b.slot = a.slot ∧ b.earliestConsolidationEpoch = a.earliestConsolidationEpoch)
      (fun _ => ⟨rfl, rfl⟩) (fun one two => ⟨two.1.trans one.1, two.2.trans one.2⟩)
      (fun _ _ _ _ set => by
        obtain ⟨_, rfl⟩ := setValidatorAt_ok set
        exact ⟨rfl, rfl⟩)
      computed
  simp only [consolidationCursor, getCurrentEpoch, kept.1, kept.2]

/-- A pending deposit adds at most one validator.

It keeps the slot and the end of the consolidation queue.

From Electra it keeps every effective balance at most `bidCapAt`.

A new validator's effective balance is within its credential cap. -/
private theorem applyPendingDeposit_cursorStep {config : Config} {checks : SignatureChecks}
    {s t : BeaconState preset fork} {deposit : PendingDeposit} (electra : .pectra ≤ fork)
    (computed : applyPendingDeposit config checks s deposit = .ok t) :
    t.validators.data.size ≤ s.validators.data.size + 1 ∧ t.slot = s.slot ∧
      t.earliestConsolidationEpoch = s.earliestConsolidationEpoch ∧
      t.consolidationBalanceToConsume = s.consolidationBalanceToConsume ∧
      (EffectiveBelow s → EffectiveBelow t) := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨-, added, add, same⟩
  · exact ⟨Nat.le_succ _, rfl, rfl, rfl, id⟩
  · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    exact ⟨Nat.le_succ _, rfl, rfl, rfl, id⟩
  have pushed := addValidatorToRegistry_validators_eq_push add
  have kept : added.validators.data.size ≤ s.validators.data.size + 1 ∧ added.slot = s.slot ∧
      added.earliestConsolidationEpoch = s.earliestConsolidationEpoch ∧
      added.consolidationBalanceToConsume = s.consolidationBalanceToConsume ∧
      (EffectiveBelow s → EffectiveBelow added) := by
    refine ⟨by rw [pushed, Array.size_push], (AttestingKept.addValidatorToRegistry_records add).2,
      consolidationKept_addValidator add, carryKept_addValidator add, fun below w member => ?_⟩
    rw [pushed] at member
    rcases Array.mem_push.mp member with old | rfl
    · exact below w old
    · simp only [getValidatorFromDeposit, UInt64.toNat_min]
      exact Nat.le_trans (Nat.min_le_right _ _)
        (withdrawalMaxEffectiveBalance_le_bidCapAt electra _)
  -- A registration writes only the registrations.
  rcases same with rfl | ⟨_, _, _, rfl⟩
  · exact kept
  · exact kept

/-- From Electra, the pending deposits of an epoch keep the slot.

They add at most `MAX_PENDING_DEPOSITS_PER_EPOCH` validators.

They keep the end of the consolidation queue, and every effective balance at most `bidCapAt`.

From PQ they keep the records unique and following activation. -/
private theorem pendingDeposits_cursorStep {config : Config} {checks : SignatureChecks}
    {s t : BeaconState preset fork} {electra : .pectra ≤ fork}
    (computed : processPendingDepositsAtFork config checks s electra = .ok t) :
    t.validators.data.size ≤ s.validators.data.size + preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
      t.slot = s.slot ∧ t.earliestConsolidationEpoch = s.earliestConsolidationEpoch ∧
      t.consolidationBalanceToConsume = s.consolidationBalanceToConsume ∧
      (EffectiveBelow s → EffectiveBelow t) ∧
      ∀ pq : .pq ≤ fork, AttesterRecords.Unique (records s pq) → RecordsFollowActivation s pq →
        AttesterRecords.Unique (records t pq) ∧ RecordsFollowActivation t pq := by
  unfold processPendingDepositsAtFork at computed
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied computed
  have size : ∀ {deposits : List PendingDeposit} {a b : BeaconState preset fork},
      deposits.foldlM (applyPendingDeposit config checks) a = .ok b →
      b.validators.data.size ≤ a.validators.data.size + deposits.length := by
    intro deposits
    induction deposits with
    | nil =>
      intro a b folded
      simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at folded
      subst folded
      exact Nat.le_add_right _ _
    | cons deposit rest ih =>
      intro a b folded
      simp only [List.foldlM_cons] at folded
      obtain ⟨m, one, two⟩ := bind_ok_iff.mp folded
      have first := (applyPendingDeposit_cursorStep electra one).1
      have second := ih two
      simp only [List.length_cons]
      omega
  have counted := Nat.le_trans (size run.applies)
    (Nat.add_le_add_left (run.appliedSublist.length_le.trans run.bounded) _)
  have kept := foldlM_ok_rel (g := applyPendingDeposit config checks)
    (fun a b : BeaconState preset fork => b.slot = a.slot ∧
      b.earliestConsolidationEpoch = a.earliestConsolidationEpoch ∧
      b.consolidationBalanceToConsume = a.consolidationBalanceToConsume ∧
      (EffectiveBelow a → EffectiveBelow b) ∧
      ∀ pq : .pq ≤ fork, AttesterRecords.Unique (records a pq) → RecordsFollowActivation a pq →
        AttesterRecords.Unique (records b pq) ∧ RecordsFollowActivation b pq)
    (fun _ => ⟨rfl, rfl, rfl, id, fun _ unique follow => ⟨unique, follow⟩⟩)
    (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
      two.2.2.2.1 ∘ one.2.2.2.1,
      fun pq unique follow => two.2.2.2.2 pq (one.2.2.2.2 pq unique follow).1
        (one.2.2.2.2 pq unique follow).2⟩)
    (fun _ _ _ step => by
      obtain ⟨-, slot, earliest, carry, below⟩ := applyPendingDeposit_cursorStep electra step
      refine ⟨slot, earliest, carry, below, fun pq unique follow => ?_⟩
      obtain ⟨unique', follow', -, -⟩ := applyPendingDeposit_follow unique follow step
      exact ⟨unique', follow'⟩)
    run.applies
  exact ⟨counted, kept⟩

/-- From PQ, the pending consolidations keep every effective balance at most `bidCapAt`.

A raised frozen effective balance stays within its credential cap. -/
private theorem EffectiveBelow.of_processPendingConsolidations {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} (below : EffectiveBelow s)
    (computed : processPendingConsolidations s electra = .ok t) : EffectiveBelow t := by
  simp only [processPendingConsolidations, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, -, ⟨u, read⟩, passed, last⟩ := computed
  simp only [pure, Except.pure, Except.ok.injEq] at last
  subst last
  have step := (passPendingConsolidations_of
    (fun a b : BeaconState preset fork => EffectiveBelow a → EffectiveBelow b)
    (fun _ => id) (fun one two => two ∘ one) (fun _ => True)
    (fun _ _ _ lowered raised held => by
      obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
      obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
      exact held)
    (fun pq _ frozen held => by
      unfold increaseFrozenEffectiveBalance at frozen
      obtain ⟨v, found, rest⟩ := bind_ok_iff.mp frozen
      split at rest
      · cases rest
        exact held
      split at rest
      · cases rest
        exact held
      obtain ⟨_, _, set⟩ := bind_ok_iff.mp rest
      obtain ⟨_, rfl⟩ := setValidator_ok set
      refine held.of_putValidator ?_
      simp only [UInt64.toNat_min]
      exact Nat.le_trans (Nat.min_le_right _ _)
        (withdrawalMaxEffectiveBalance_le_bidCapAt (Nat.le_trans (by decide) pq) _))
    (fun _ _ => trivial) passed).2
  exact step below

/-- From Electra, one epoch moves the consolidation cursor by at most the charges of its bookings.

The seat bookings fill at most `MAX_ACTIVE_VALIDATORS` seats, and the deposit bookings number at
most `MAX_PENDING_DEPOSITS_PER_EPOCH`. Every churn is above the least activation balance.

From PQ the records must be kept, as on every reached state. -/
theorem processEpoch_consolidationCursor_le {config : Config} {checks : SignatureChecks}
    (electra : .pectra ≤ fork) (kept : ∀ pq : .pq ≤ fork, RecordsKept state pq)
    (computed : processEpoch config checks state = .ok after) :
    ∃ refill deposits : List (Nat × Nat),
      (∀ booking ∈ refill, preset.MIN_ACTIVATION_BALANCE.toNat < booking.2 ∧
        booking.1 < 2 ^ 64 ∧
        ((∀ v ∈ state.validators.data, v.effectiveBalance.toNat ≤ bidCapAt preset fork) →
          booking.1 ≤ bidCapAt preset fork)) ∧
      refill.length ≤ min config.MAX_ACTIVE_VALIDATORS.toNat state.validators.data.size ∧
      (∀ booking ∈ deposits, preset.MIN_ACTIVATION_BALANCE.toNat < booking.2 ∧
        booking.1 < 2 ^ 64 ∧
        ((∀ v ∈ state.validators.data, v.effectiveBalance.toNat ≤ bidCapAt preset fork) →
          booking.1 ≤ bidCapAt preset fork)) ∧
      deposits.length ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
      (after.earliestConsolidationEpoch electra).toNat ≤
        consolidationCursor electra state + bookingCost (refill ++ deposits) := by
  by_cases pq : .pq ≤ fork
  swap
  · -- Before PQ no step moves the end of the queue.
    refine ⟨[], [], by simp, by simp, by simp, by simp, ?_⟩
    rw [processEpoch_earliestConsolidationEpoch (Nat.lt_of_not_le pq) computed]
    simp [consolidationCursor, bookingCost]
  obtain ⟨before, next, head, registryOk, tail⟩ := processEpoch_registryCut computed
  -- The steps before the registry updates keep the cursor, the records and the validators.
  have headCursor := head.consolidationCursor_eq electra
    (by intro stage member; simp at member; rcases member with rfl | rfl | rfl | rfl <;> simp)
  have headEq : before.attesterRecords = state.attesterRecords ∧
      before.validators = state.validators ∧ before.slot = state.slot := by
    refine head.transport
      (fun a b => b.attesterRecords = a.attesterRecords ∧ b.validators = a.validators ∧
        b.slot = a.slot)
      (fun _ => ⟨rfl, rfl, rfl⟩)
      (by
        intro a b c one two
        exact ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩)
      (fun k member a b ok => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    have edge := EpochStage.action_cases.mp ok
    rcases member with rfl | rfl | rfl | rfl <;>
      exact (edge.attesterRecords ⟨nofun, nofun, nofun, nofun⟩).imp_right (·.imp_right (·.1))
  have bRecords : records before pq = records state pq := by simp [records, headEq.1]
  have bHeld : RecordsFollowActivation before pq :=
    (kept pq).2.of_kept (.of_data (congrArg (·.data) headEq.2.1))
      fun r member => bRecords ▸ member
  have bUnique : AttesterRecords.Unique (records before pq) := bRecords ▸ (kept pq).1 pq
  -- From PQ the registry updates are the pass alone, which keeps the records and the cursor.
  have pass := processRegistryUpdates_ok_of_pq pq registryOk
  have passStep : ActivityStep before next :=
    foldlM_ok_rel ActivityStep ActivityStep.refl (fun one two => one.trans two)
      (fun _ _ _ ok => .of_updateRegistryEntryElectra pq ok) pass
  obtain ⟨nUnique, nHeld⟩ := passStep.follow bUnique bHeld
  obtain ⟨passSlot, passConsolidation, passEffective, -⟩ := registryPassKept_foldlM pass
  have passSize : next.validators.data.size = state.validators.data.size := by
    have := congrArg Array.size passEffective
    simp only [Array.size_map] at this
    rw [this, headEq.2.1]
  have nextCursor :
      consolidationCursor electra next = consolidationCursor electra state := by
    rw [← headCursor]
    simp only [consolidationCursor, getCurrentEpoch, passSlot, passConsolidation]
  have nextBelow : EffectiveBelow state → EffectiveBelow next := fun below =>
    (below.of_validators headEq.2.1).of_effective passEffective
  -- The slashings and the eth1 reset keep the validators and the cursor.
  simp only [List.cons_append, List.nil_append] at tail
  obtain _ | ⟨slashed, rest⟩ := tail
  obtain _ | ⟨reset, rest⟩ := rest
  obtain _ | ⟨deposited, rest⟩ := rest
  obtain _ | ⟨consolidated, rest⟩ := rest
  obtain _ | ⟨seatStage, rest⟩ := rest
  have slashedEdge := EpochStage.action_cases.mp slashed
  have resetEdge := EpochStage.action_cases.mp reset
  have slashedSame := slashedEdge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩
  have resetSame := resetEdge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩
  have slashedCursor := (EpochTrace.cons slashed .nil).consolidationCursor_eq electra (by simp)
  have resetCursor := (EpochTrace.cons reset .nil).consolidationCursor_eq electra (by simp)
  obtain ⟨slashedRecords, -, -, -⟩ := slashedEdge.attesterRecords ⟨nofun, nofun, nofun, nofun⟩
  obtain ⟨resetRecords, -, -, -⟩ := resetEdge.attesterRecords ⟨nofun, nofun, nofun, nofun⟩
  -- The pending deposits add at most one validator each, and keep the cursor.
  simp only [action, electra, ↓reduceDIte] at deposited
  obtain ⟨depositSize, depositSlot, depositEarliest, -, depositBelow, depositFollow⟩ :=
    pendingDeposits_cursorStep deposited
  -- The pending consolidations keep the registry size, the records and the cursor.
  have consolidatedEdge := EpochStage.action_cases.mp consolidated
  have consolidatedCursor :=
    (EpochTrace.cons consolidated .nil).consolidationCursor_eq electra (by simp)
  have consolidatedStep := consolidatedEdge.activityStep ⟨nofun, nofun⟩
  simp only [EpochStage.Edge, electra, ↓reduceDIte] at consolidatedEdge
  have consolidatedSize := (processPendingConsolidations_kept consolidatedEdge).1.size_eq
  -- The seat pass: the prune, the seat bookings, then the exits of unseated entrants.
  have seatEdge := EpochStage.action_cases.mp seatStage
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at seatEdge
  obtain ⟨pruned, seated, prunedOk, seatedOk, exitedOk⟩ := seatEdge
  obtain ⟨sub, -, prunedConsolidation, prunedSlot, prunedValidators⟩ :=
    pruneAttesterRecords_records prunedOk
  -- The records follow activation at the seat bookings.
  obtain ⟨dUnique, dHeld⟩ := depositFollow pq
    (by simp only [records, resetRecords, slashedRecords]; exact nUnique)
    ((nHeld.of_kept (.of_data (congrArg (·.data) (resetSame.trans slashedSame)))
      fun r member => by simpa [records, resetRecords, slashedRecords] using member))
  obtain ⟨-, cHeld⟩ := consolidatedStep.follow dUnique dHeld
  have pHeld : RecordsFollowActivation pruned pq :=
    cHeld.of_kept (.of_data (congrArg (·.data) prunedValidators)) fun r member => sub.subset member
  obtain ⟨-, seatBelow, bookings, bookingsLength, bookingsEach, bookingsCursor⟩ :=
    processSeatUpdates_consolidationCursor (electra := electra) pHeld seatedOk
  have exitCursor := exitUnseatedEntrants_cursor (electra := electra) exitedOk
  -- The stages after the seat pass keep the cursor.
  have restCursor := rest.consolidationCursor_eq electra (by
    intro stage member
    simp only [List.mem_append] at member
    rcases member with member | member <;>
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [middleStages, tailStages] at member)
  -- The seat input has at most `MAX_PENDING_DEPOSITS_PER_EPOCH` more validators than the state.
  have prunedSize : pruned.validators.data.size ≤
      state.validators.data.size + preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by
    rw [prunedValidators, consolidatedSize]
    rw [resetSame, slashedSame, passSize] at depositSize
    exact depositSize
  -- Every effective balance at the seat input is at most `bidCapAt`.
  have prunedBelow : EffectiveBelow state → EffectiveBelow pruned := fun below =>
    ((depositBelow (((nextBelow below).of_validators slashedSame).of_validators resetSame)
      ).of_processPendingConsolidations consolidatedEdge).of_validators prunedValidators
  -- The cursor at the seat input is that of the state.
  have prunedCursor : consolidationCursor electra pruned = consolidationCursor electra state := by
    have cursorOf : ∀ {a b : BeaconState preset fork}, b.slot = a.slot →
        b.earliestConsolidationEpoch = a.earliestConsolidationEpoch →
        consolidationCursor electra b = consolidationCursor electra a := fun slot earliest => by
      simp only [consolidationCursor, getCurrentEpoch, slot, earliest]
    have depositCursor := cursorOf depositSlot depositEarliest
    rw [← nextCursor, ← slashedCursor, ← resetCursor, ← depositCursor, ← consolidatedCursor]
    simp only [consolidationCursor, getCurrentEpoch, prunedSlot, prunedConsolidation]
  -- The first seat bookings, up to the registry size, form `refill`; the rest form `deposits`.
  have afterLe : (after.earliestConsolidationEpoch electra).toNat ≤
      consolidationCursor electra after := Nat.le_max_left _ _
  have split := List.take_append_drop
    (min config.MAX_ACTIVE_VALIDATORS.toNat state.validators.data.size) bookings
  have each : ∀ booking ∈ bookings, preset.MIN_ACTIVATION_BALANCE.toNat < booking.2 ∧
      booking.1 < 2 ^ 64 ∧
      ((∀ v ∈ state.validators.data, v.effectiveBalance.toNat ≤ bidCapAt preset fork) →
        booking.1 ≤ bidCapAt preset fork) := fun booking member => by
    obtain ⟨above, small, capped⟩ := bookingsEach booking member
    exact ⟨above, small, capped ∘ prunedBelow⟩
  refine ⟨bookings.take (min config.MAX_ACTIVE_VALIDATORS.toNat state.validators.data.size),
    bookings.drop (min config.MAX_ACTIVE_VALIDATORS.toNat state.validators.data.size),
    fun booking member => each booking (List.mem_of_mem_take member),
    by simp, fun booking member => each booking (List.mem_of_mem_drop member), ?_, ?_⟩
  · simp only [List.length_drop]
    have := Nat.min_le_left config.MAX_ACTIVE_VALIDATORS.toNat
      pruned.validators.data.size
    have := Nat.min_le_right config.MAX_ACTIVE_VALIDATORS.toNat
      pruned.validators.data.size
    omega
  rw [split]
  omega

/-- Bookings that each cost at most a charge cost at most that charge per booking. -/
theorem bookingCost_le_length_mul {bookings : List (Nat × Nat)} {charge : Nat}
    (each : ∀ booking ∈ bookings, booking.1 / booking.2 + 1 ≤ charge) :
    bookingCost bookings ≤ bookings.length * charge := by
  induction bookings with
  | nil => simp [bookingCost]
  | cons booking rest ih =>
    have head := each booking List.mem_cons_self
    have tail := ih fun other member => each other (List.mem_cons_of_mem _ member)
    simp only [bookingCost, List.map_cons, List.sum_cons, List.length_cons] at tail ⊢
    rw [Nat.succ_mul]
    omega

/-- Bookings at churns above the least activation balance cost at most their amounts in such churns,
plus one epoch each. -/
theorem bookingCost_le_sum {bookings : List (Nat × Nat)} {least : Nat}
    (above : ∀ booking ∈ bookings, least < booking.2) :
    bookingCost bookings ≤ (bookings.map (·.1)).sum / (least + 1) + bookings.length := by
  have each : (bookings.map fun booking => booking.1 / booking.2 + 1).sum ≤
      (bookings.map fun booking => booking.1 / (least + 1)).sum + bookings.length := by
    induction bookings with
    | nil => simp
    | cons booking rest ih =>
      have head := Nat.div_le_div_left (a := booking.1) (c := least + 1)
        (above booking List.mem_cons_self) (by omega)
      have tail := ih fun other member => above other (List.mem_cons_of_mem _ member)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  exact Nat.le_trans each (Nat.add_le_add_right
    (Base.sum_map_div_le (·.1) (least + 1) bookings) _)

/-- The most that one epoch can move the consolidation cursor, from the preset and config alone.

Each booking costs at most the largest amount in the least churn above the activation balance,
plus one epoch. The refill fills at most `MAX_ACTIVE_VALIDATORS` seats, and the pending deposits
book at most `MAX_PENDING_DEPOSITS_PER_EPOCH` bids. -/
def epochConsolidationCharge (preset : Preset) (config : Config) : Nat :=
  (config.MAX_ACTIVE_VALIDATORS.toNat + preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat) *
    ((2 ^ 64 - 1) / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1)

/-- From Electra, one epoch raises the consolidation cursor by at most an envelope of the state.

The envelope charges each fillable seat and each deposit bid as one booking of at most `bidCapAt`.

Each booking is at a churn above the least activation balance.

From PQ the records must be kept and the effective balances capped, as on every reached state. -/
theorem processEpoch_consolidationCursor_envelope {config : Config} {checks : SignatureChecks}
    (electra : .pectra ≤ fork) (kept : ∀ pq : .pq ≤ fork, RecordsKept state pq)
    (capped : .pq ≤ fork → EffectiveBalancesCapped state)
    (computed : processEpoch config checks state = .ok after) :
    (after.earliestConsolidationEpoch electra).toNat ≤ consolidationCursor electra state +
      (min config.MAX_ACTIVE_VALIDATORS.toNat state.validators.data.size +
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat) *
        (bidCapAt preset fork / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1) := by
  obtain ⟨refill, deposits, refillEach, refillLength, depositsEach, depositsLength, cursor⟩ :=
    processEpoch_consolidationCursor_le electra kept computed
  -- Before PQ the epoch books nothing.
  by_cases pq : .pq ≤ fork
  swap
  · rw [processEpoch_earliestConsolidationEpoch (Nat.lt_of_not_le pq) computed]
    unfold consolidationCursor
    omega
  have below : EffectiveBelow state := EffectiveBelow.of_capped electra (capped pq)
  have bound : ∀ booking ∈ refill ++ deposits, booking.1 / booking.2 + 1 ≤
      bidCapAt preset fork / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1 := by
    intro booking member
    have small : booking.1 ≤ bidCapAt preset fork ∧
        preset.MIN_ACTIVATION_BALANCE.toNat < booking.2 := by
      rcases List.mem_append.mp member with inRefill | inDeposits
      · obtain ⟨above, -, capped⟩ := refillEach booking inRefill
        exact ⟨capped below, above⟩
      · obtain ⟨above, -, capped⟩ := depositsEach booking inDeposits
        exact ⟨capped below, above⟩
    exact Nat.add_le_add_right (Nat.le_trans (Nat.div_le_div_right small.1)
      (Nat.div_le_div_left small.2 (Nat.succ_pos _))) 1
  have charged := bookingCost_le_length_mul bound
  rw [List.length_append] at charged
  have scaled := Nat.mul_le_mul_right
    (bidCapAt preset fork / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1)
    (Nat.add_le_add refillLength depositsLength)
  omega

/-- The envelope of a state is at most the charge of an epoch. -/
theorem consolidationEnvelope_le_epochConsolidationCharge (config : Config)
    (state : BeaconState preset fork) :
    (min config.MAX_ACTIVE_VALIDATORS.toNat state.validators.data.size +
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat) *
        (bidCapAt preset fork / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1) ≤
      epochConsolidationCharge preset config := by
  unfold epochConsolidationCharge
  have capLe : bidCapAt preset fork ≤ 2 ^ 64 - 1 := by
    unfold bidCapAt bidCap
    have := preset.MAX_EFFECTIVE_BALANCE_PQ.toNat_lt
    have := preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat_lt
    have := preset.MIN_ACTIVATION_BALANCE.toNat_lt
    split <;> omega
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.min_le_left _ _) _)
    (Nat.add_le_add_right (Nat.div_le_div_right capLe) 1)

/-- From Electra, one epoch keeps or raises the end of the consolidation queue.

It raises it to at most the later of that end and the first activation epoch, plus a charge.

The charge is that of an epoch.

From PQ the records must be kept, as on every reached state. -/
theorem processEpoch_consolidation_charged {config : Config} {checks : SignatureChecks}
    (electra : .pectra ≤ fork) (kept : ∀ pq : .pq ≤ fork, RecordsKept state pq)
    (computed : processEpoch config checks state = .ok after) :
    state.earliestConsolidationEpoch electra ≤ after.earliestConsolidationEpoch electra ∧
      (after.earliestConsolidationEpoch electra).toNat ≤
        max (state.earliestConsolidationEpoch electra).toNat
          ((getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) +
        epochConsolidationCharge preset config := by
  refine ⟨processEpoch_earliestConsolidationEpoch_le computed electra, ?_⟩
  obtain ⟨refill, deposits, refillEach, refillLength, depositsEach, depositsLength, cursor⟩ :=
    processEpoch_consolidationCursor_le electra kept computed
  have bound : ∀ booking ∈ refill ++ deposits, booking.1 / booking.2 + 1 ≤
      (2 ^ 64 - 1) / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1 := by
    intro booking member
    have small : booking.1 ≤ 2 ^ 64 - 1 ∧ preset.MIN_ACTIVATION_BALANCE.toNat < booking.2 := by
      rcases List.mem_append.mp member with inRefill | inDeposits
      · have := refillEach booking inRefill
        omega
      · have := depositsEach booking inDeposits
        omega
    exact Nat.add_le_add_right (Nat.le_trans (Nat.div_le_div_right small.1)
      (Nat.div_le_div_left small.2 (Nat.succ_pos _))) 1
  have charged := bookingCost_le_length_mul bound
  rw [List.length_append] at charged
  have lengths : refill.length + deposits.length ≤
      config.MAX_ACTIVE_VALIDATORS.toNat + preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat := by
    have := Nat.min_le_left config.MAX_ACTIVE_VALIDATORS.toNat state.validators.data.size
    omega
  have scaled := Nat.mul_le_mul_right
    ((2 ^ 64 - 1) / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1) lengths
  unfold epochConsolidationCharge
  unfold consolidationCursor at cursor
  omega

/-- The most that one epoch can move the consolidation cursor, for a budget of effective balances.

Each seat and each deposit bid books at most `bidCap`, at a churn above the activation balance.

The budget term is kept from the earlier charge, whose refill sum it bounded. -/
def epochConsolidationChargeAt (preset : Preset) (config : Config) (budget : Nat) : Nat :=
  budget / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) +
    (config.MAX_ACTIVE_VALIDATORS.toNat + preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat) *
      (bidCapAt preset .pq / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1)

/-- From Electra, one epoch keeps or raises the end of the consolidation queue.

The new end is at most the later of the old end and the first activation epoch, plus a charge.

The charge is that of an epoch, for a budget at least the effective balances.

From PQ the records must be kept and the effective balances capped, as on every reached state. -/
theorem processEpoch_consolidation_chargedAt {config : Config} {checks : SignatureChecks}
    {budget : Nat} (electra : .pectra ≤ fork) (_budgeted : effectiveBalanceSum state ≤ budget)
    (kept : ∀ pq : .pq ≤ fork, RecordsKept state pq)
    (capped : .pq ≤ fork → EffectiveBalancesCapped state)
    (computed : processEpoch config checks state = .ok after) :
    state.earliestConsolidationEpoch electra ≤ after.earliestConsolidationEpoch electra ∧
      (after.earliestConsolidationEpoch electra).toNat ≤
        max (state.earliestConsolidationEpoch electra).toNat
          ((getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) +
        epochConsolidationChargeAt preset config budget := by
  refine ⟨processEpoch_earliestConsolidationEpoch_le computed electra, ?_⟩
  have envelope := processEpoch_consolidationCursor_envelope electra kept capped computed
  have seats := Nat.mul_le_mul
    (Nat.add_le_add_right (Nat.min_le_left config.MAX_ACTIVE_VALIDATORS.toNat
      state.validators.data.size) preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    (Nat.add_le_add_right (Nat.div_le_div_right
      (c := preset.MIN_ACTIVATION_BALANCE.toNat + 1)
      (bidCapAt_le_largest (preset := preset) fork)) 1)
  unfold consolidationCursor at envelope
  unfold epochConsolidationChargeAt
  exact Nat.le_trans envelope
    (Nat.add_le_add_left (Nat.le_trans seats (Nat.le_add_left _ _)) _)

/-- The most that one epoch can move the consolidation cursor, with capped effective balances.

Each seat and each deposit bid books at most `bidCap`, at a churn above the activation balance.

On mainnet it is `(2^14 + 16) * (2048 / 32 + 1)`, which is 1,049,600 epochs.

With 32 blocks of at most `blockChargeCapped` each, an epoch charges the queue 1,053,696 epochs.

From a low anchor, `FAR_FUTURE_EPOCH` is then about `1.75e13` epochs away, about `2e8` years. -/
def epochConsolidationChargeCapped (preset : Preset) (config : Config) : Nat :=
  (config.MAX_ACTIVE_VALIDATORS.toNat + preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat) *
    (bidCapAt preset .pq / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1)

/-- From Electra, one epoch keeps or raises the end of the consolidation queue.

The new end is at most the later of the old end and the first activation epoch, plus a charge.

The charge is the capped charge of an epoch.

From PQ the records must be kept and the effective balances capped, as on every reached state. -/
theorem processEpoch_consolidation_chargedCapped {config : Config} {checks : SignatureChecks}
    (electra : .pectra ≤ fork) (kept : ∀ pq : .pq ≤ fork, RecordsKept state pq)
    (capped : .pq ≤ fork → EffectiveBalancesCapped state)
    (computed : processEpoch config checks state = .ok after) :
    state.earliestConsolidationEpoch electra ≤ after.earliestConsolidationEpoch electra ∧
      (after.earliestConsolidationEpoch electra).toNat ≤
        max (state.earliestConsolidationEpoch electra).toNat
          ((getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) +
        epochConsolidationChargeCapped preset config := by
  refine ⟨processEpoch_earliestConsolidationEpoch_le computed electra, ?_⟩
  have envelope := processEpoch_consolidationCursor_envelope electra kept capped computed
  have seats := Nat.mul_le_mul
    (Nat.add_le_add_right (Nat.min_le_left config.MAX_ACTIVE_VALIDATORS.toNat
      state.validators.data.size) preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat)
    (Nat.add_le_add_right (Nat.div_le_div_right
      (c := preset.MIN_ACTIVATION_BALANCE.toNat + 1)
      (bidCapAt_le_largest (preset := preset) fork)) 1)
  unfold consolidationCursor at envelope
  unfold epochConsolidationChargeCapped
  exact Nat.le_trans envelope (Nat.add_le_add_left seats _)

/-! ## The consolidation churn carried through an epoch -/

/-- From PQ, the unseated entrants exit without churn.

So the carried consolidation churn and each effective balance stay. -/
private theorem exitUnseatedEntrants_carry {config : Config} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} (computed : exitUnseatedEntrants config s pq = .ok t) :
    t.consolidationBalanceToConsume = s.consolidationBalanceToConsume ∧
      t.validators.data.map (·.effectiveBalance) =
        s.validators.data.map (·.effectiveBalance) :=
  exitUnseatedEntrants_of (fun a b : BeaconState preset fork =>
      b.consolidationBalanceToConsume = a.consolidationBalanceToConsume ∧
        b.validators.data.map (·.effectiveBalance) = a.validators.data.map (·.effectiveBalance))
    (fun _ => ⟨rfl, rfl⟩) (fun one two => ⟨two.1.trans one.1, two.2.trans one.2⟩)
    (fun {u _ position v _} found _ _ _ set => by
      obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
      have read : u.validators.data[position] = v := by
        simpa [getValidatorAt, inside] using found
      exact ⟨rfl, effectiveBalances_putValidator inside (by rw [read])⟩)
    computed

/-- Two states with the same effective balances have the same sum of them. -/
private theorem effectiveBalanceSum_of_map {f g : Base.Fork} {a : BeaconState preset f}
    {b : BeaconState preset g}
    (same : a.validators.data.map (·.effectiveBalance) =
      b.validators.data.map (·.effectiveBalance)) :
    effectiveBalanceSum a = effectiveBalanceSum b := by
  unfold effectiveBalanceSum
  have := congrArg (fun data => (data.toList.map UInt64.toNat).sum) same
  simpa [List.map_map, Function.comp_def] using this

/-- From Electra, one epoch leaves the consolidation churn it carries within a bound.

The bound is the larger of the churn it started with and one consolidation churn bound.

That bound is read on the state it starts from.

From PQ only the seat bookings book consolidation churn, at the churn of the state after the prune.

The stages before them keep the total active balance.

Therefore that churn is at most the bound of the input.

Before PQ no stage writes the field.

The records must be kept, as on every reached state. -/
theorem processEpoch_consolidationBalanceToConsume_le {config : Config}
    {checks : SignatureChecks} (electra : .pectra ≤ fork)
    (kept : ∀ pq : .pq ≤ fork, RecordsKept state pq)
    (computed : processEpoch config checks state = .ok after) :
    (after.consolidationBalanceToConsume electra).toNat ≤
      max (state.consolidationBalanceToConsume electra).toNat
        (consolidationChurnCeiling config state) := by
  by_cases pq : .pq ≤ fork
  swap
  · rw [processEpoch_consolidationBalanceToConsume_of_lt_pq (Nat.lt_of_not_le pq) computed]
    exact le_max_left _ _
  obtain ⟨seatIn, seatOut, head, seatsOk, tail⟩ := processEpoch_cut .seats computed
  -- From PQ the stages before the seat pass keep the carried churn and the records' laws.
  have notSeats : ∀ stage ∈ stagesBefore .seats, stage ≠ .seats := by decide
  obtain ⟨headCarry, headFollow⟩ := head.transport
    (fun a b : BeaconState preset fork =>
      b.consolidationBalanceToConsume = a.consolidationBalanceToConsume ∧
        (AttesterRecords.Unique (records a pq) → RecordsFollowActivation a pq →
          AttesterRecords.Unique (records b pq) ∧ RecordsFollowActivation b pq))
    (fun _ => ⟨rfl, fun unique follow => ⟨unique, follow⟩⟩)
    (fun one two => ⟨two.1.trans one.1, fun unique follow =>
      two.2 (one.2 unique follow).1 (one.2 unique follow).2⟩)
    fun stage member a b ok => by
      have edge := action_cases.mp ok
      by_cases registry : stage = .registry
      · subst registry
        have pass := processRegistryUpdates_ok_of_pq pq
          (show processRegistryUpdates config a = .ok b from edge)
        have passStep : ActivityStep a b :=
          foldlM_ok_rel ActivityStep ActivityStep.refl (fun one two => one.trans two)
            (fun _ _ _ ok => .of_updateRegistryEntryElectra pq ok) pass
        exact ⟨(registryPassKept_foldlM pass).2.2.2, passStep.follow⟩
      by_cases deposits : stage = .pendingDeposits
      · subst deposits
        simp only [Edge, electra, ↓reduceDIte] at edge
        obtain ⟨-, -, -, carry, -, follow⟩ := pendingDeposits_cursorStep edge
        exact ⟨carry, follow pq⟩
      have seats := notSeats stage member
      exact ⟨(edge.consolidationBalanceToConsume_eq ⟨registry, deposits⟩ fun _ => seats).2,
        (edge.activityStep ⟨registry, deposits⟩ seats).follow⟩
  obtain ⟨-, inHeld⟩ := headFollow ((kept pq).1 pq) (kept pq).2
  -- The seat pass: the prune, the seat bookings, then the exits of unseated entrants.
  have seatEdge := action_cases.mp seatsOk
  simp only [Edge, pq, ↓reduceDIte] at seatEdge
  obtain ⟨pruned, seated, prunedOk, seatedOk, exitedOk⟩ := seatEdge
  obtain ⟨sub, -, -, -, prunedValidators⟩ := pruneAttesterRecords_records prunedOk
  have prunedCarry : pruned.consolidationBalanceToConsume = seatIn.consolidationBalanceToConsume :=
    by obtain ⟨_, rfl⟩ := pruneAttesterRecords_eq prunedOk; rfl
  have pHeld : RecordsFollowActivation pruned pq :=
    inHeld.of_kept (.of_data (congrArg (·.data) prunedValidators)) fun r member => sub.subset member
  obtain ⟨-, -, -, -, seatCarry⟩ :=
    processSeatUpdates_cursorCarry (electra := electra) pHeld seatedOk
  -- The seat updates book at the churn of the prune, whose total active balance is the input's.
  have peek := seatedOk
  unfold processSeatUpdates at peek
  obtain ⟨churn, churnOk, -⟩ := bind_ok_iff.mp peek
  have total := EpochTrace.prune_totalActive_of_pq (kept pq) head prunedOk
  have sameChurn : getConsolidationChurnLimit config pruned =
      getConsolidationChurnLimit config state := by
    simp only [getConsolidationChurnLimit, getBalanceChurnLimit, getActivationExitChurnLimit,
      total]
  have bound := getConsolidationChurnLimit_le_ceiling (sameChurn ▸ churnOk)
  have seatedLe := seatCarry churn churnOk
  obtain ⟨exitCarry, -⟩ := exitUnseatedEntrants_carry exitedOk
  -- The stages after the seat pass keep the carried churn.
  have tailCarry : after.consolidationBalanceToConsume = seatOut.consolidationBalanceToConsume :=
    tail.transport
      (fun (a b : BeaconState preset fork) =>
        b.consolidationBalanceToConsume = a.consolidationBalanceToConsume)
      (fun _ => rfl) (fun one two => two.trans one)
      fun stage member _ _ ok => by
        have outside : stage ≠ .registry ∧ stage ≠ .pendingDeposits ∧ stage ≠ .seats := by
          refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd member (by decide)
        exact ((action_cases.mp ok).consolidationBalanceToConsume_eq ⟨outside.1, outside.2.1⟩
          fun _ => outside.2.2).2
  rw [congrFun tailCarry electra, congrFun exitCarry electra]
  rw [congrFun prunedCarry electra, congrFun headCarry electra] at seatedLe
  omega

end EthLib.Consensus
