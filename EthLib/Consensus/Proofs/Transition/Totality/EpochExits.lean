module

public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.Transition.PendingDepositActivity
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.AttestingSetUpdate
import EthLib.Consensus.Proofs.Transition.SetsKeptEpoch
import EthLib.Consensus.Proofs.Transition.Totality.Bound
import EthLib.Consensus.Proofs.Transition.Totality.PqDepositCreditFrame

/-!
# Proofs: the exit queue after one epoch

One epoch carries a ceiling on the exit queue into the next, both before and from Electra.

From Electra the ceiling rises by the cost owed by the exits not yet started.

Before Electra it rises by at most the registry size.

At PQ the same ceiling holds.

There a new validator has no exit epoch, and no deposit takes churn.

From spec 0272625d3 no epoch stage books consolidation churn.

So an epoch keeps the end of the consolidation queue and the churn it carried.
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

private theorem consolidationKept_exitEpochAndUpdateChurnAtFork {config : Config}
    {s t : BeaconState preset fork}
    {amount : Gwei} {epoch : Epoch}
      (ok : exitEpochAndUpdateChurnAtFork config s amount = .ok (t, epoch)) :
    ConsolidationKept s t := by
  unfold exitEpochAndUpdateChurnAtFork at ok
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
      (consolidationKept_exitEpochAndUpdateChurnAtFork queue) :)

private theorem consolidationKept_addValidator {s t : BeaconState preset fork}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry s pubkey credentials amount xmssPubkey vrfRoot = .ok t) :
    ConsolidationKept s t := by
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok computed
  rfl

/-- Before PQ, every write that an epoch step makes keeps the end of the consolidation queue.

From PQ the frame laws also admit a booking, which no epoch stage makes. -/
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
  bookConsolidation _ pq := absurd pq (Nat.not_le_of_lt beforePq)
  coreEntryBalance _ _ := rfl
  attestingSets _ _ := rfl

/-- Before PQ, no step of an epoch moves the end of the consolidation queue.

At every fork `processEpoch_consolidation_eq` gives the same. -/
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
    · have rest := weighJustificationAndFinalization_frame weighed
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
    obtain ⟨passed, passedOk, done⟩ := bind_ok_iff.mp computed
    cases done
    have later := passPendingConsolidations_earliestConsolidationEpoch (result := passed) passedOk
    obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp (liftAccessor_ok.mp loweredOk)
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp (liftAccessor_ok.mp raisedOk)
    exact later

/-- From PQ, the attesting set update keeps the consolidation queue and the churn it carried.

It writes only the core entry balance and the attesting sets. -/
private theorem processAttestingSetUpdate_queue {config : Config} {pq : .pq ≤ fork}
    {s t : BeaconState preset fork} (computed : processAttestingSetUpdate config s pq = .ok t) :
    t.earliestConsolidationEpoch = s.earliestConsolidationEpoch ∧
      t.consolidationBalanceToConsume = s.consolidationBalanceToConsume := by
  rw [processAttestingSetUpdate_eq] at computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨_, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨_, rfl⟩, -, -⟩ := computeCoreIndicesFrom_spec coreOk
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
  cases computed
  exact ⟨rfl, rfl⟩

/-- Every epoch stage keeps the slot and the end of the consolidation queue, at every fork.

The registry updates and the pending deposits are the exceptions. -/
theorem EpochStage.Edge.earliestConsolidationEpoch_eq {config : Config}
    {checks : SignatureChecks} {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : Edge config checks stage s t)
    (other : stage ≠ .registry ∧ stage ≠ .pendingDeposits) :
    t.slot = s.slot ∧ t.earliestConsolidationEpoch = s.earliestConsolidationEpoch := by
  refine ⟨edge.slot_eq, ?_⟩
  cases stage <;> simp only [Edge] at edge
  case registry | pendingDeposits => simp at other
  case attestingSetUpdate =>
    split at edge
    · exact (processAttestingSetUpdate_queue edge).1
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
      -- A span of no epoch is an error.
      split at edge
      · cases edge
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
    {amount : Gwei} {epoch : Epoch}
    (ok : exitEpochAndUpdateChurnAtFork config s amount = .ok (t, epoch)) :
    CarryKept s t := by
  unfold exitEpochAndUpdateChurnAtFork at ok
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
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry s pubkey credentials amount xmssPubkey vrfRoot = .ok t) :
    CarryKept s t := by
  obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok computed
  rfl

/-- Before PQ, every write that an epoch step makes keeps the consolidation churn carried.

From PQ the frame laws also admit a booking, which no epoch stage makes. -/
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
  bookConsolidation _ pq := absurd pq (Nat.not_le_of_lt beforePq)
  coreEntryBalance _ _ := rfl
  attestingSets _ _ := rfl

/-- Before PQ, no step of an epoch moves the consolidation churn carried.

At every fork `processEpoch_consolidation_eq` gives the same. -/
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
    obtain ⟨passed, passedOk, done⟩ := bind_ok_iff.mp computed
    cases done
    have later := passPendingConsolidations_carry (result := passed) passedOk
    obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp (liftAccessor_ok.mp loweredOk)
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp (liftAccessor_ok.mp raisedOk)
    exact later

/-- Every epoch stage keeps the slot and the consolidation churn carried, at every fork.

The registry updates and the pending deposits are the exceptions. -/
theorem EpochStage.Edge.consolidationBalanceToConsume_eq {config : Config}
    {checks : SignatureChecks} {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : Edge config checks stage s t)
    (other : stage ≠ .registry ∧ stage ≠ .pendingDeposits) :
    t.slot = s.slot ∧ t.consolidationBalanceToConsume = s.consolidationBalanceToConsume := by
  refine ⟨edge.slot_eq, ?_⟩
  cases stage <;> simp only [Edge] at edge
  case registry | pendingDeposits => simp at other
  case attestingSetUpdate =>
    split at edge
    · exact (processAttestingSetUpdate_queue edge).2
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
      -- A span of no epoch is an error.
      split at edge
      · cases edge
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

Before PQ an Izar deposit may exit its new validator at once, at the current epoch. -/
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

/-- A pending deposit sets no exit epoch, except that from PQ a new validator may exit at once.

That exit is at the current epoch, so at most any bound on it. -/
private theorem ExitEpochsKept.of_applyPendingDeposit {config : Config}
    {checks : SignatureChecks} {deposit : PendingDeposit} {epoch : Nat}
    (current : (getCurrentEpoch state).toNat ≤ epoch)
    (computed : applyPendingDeposit config checks state deposit = .ok after) :
    ExitEpochsKept epoch state after := by
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ |
    ⟨-, added, add, same | ⟨_, _, _, -, position, read, -, written⟩⟩
  · exact .refl _ _
  · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    exact .refl _ _
  · -- The new validator has no exit epoch.
    subst same
    intro validator member set
    rw [addValidatorToRegistry_validators_eq_push add, Array.mem_push] at member
    rcases member with old | rfl
    · exact .inl ⟨validator, old, rfl⟩
    · exact absurd rfl set
  · -- From PQ the new validator of a legacy deposit exits at the current epoch.
    have pushed := (exitAtOnce_spec add position read written).1
    have slot := addValidatorToRegistry_slot add
    intro validator member set
    rw [pushed, Array.mem_push] at member
    rcases member with old | rfl
    · exact .inl ⟨validator, old, rfl⟩
    · refine .inr ?_
      simp only [getCurrentEpoch, slot] at current ⊢
      exact current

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

/-- A churn of exits that succeeds has a churn quotient and an increment other than 0. -/
private theorem churnConstants_ne_zero_of_exitChurnLimitAtFork {config : Config} {churn : Gwei}
    (computed : exitChurnLimitAtFork config state = .ok churn) :
    (if .glamsterdam ≤ fork then config.CHURN_LIMIT_QUOTIENT_GLOAS
      else config.CHURN_LIMIT_QUOTIENT) ≠ 0 ∧ preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 := by
  unfold exitChurnLimitAtFork at computed
  split at computed <;> rename_i gloas <;> simp only [gloas, ↓reduceIte]
  · obtain ⟨_, -, quotient, rounded⟩ := getExitChurnLimit_ok_iff.mp computed
    exact ⟨quotient, (roundToIncrement_ok_iff.mp rounded).1⟩
  · simp only [getActivationExitChurnLimit, bind_ok_iff] at computed
    obtain ⟨_, wholeOk, -⟩ := computed
    obtain ⟨_, -, quotient, rounded⟩ := getBalanceChurnLimit_ok_iff.mp wholeOk
    exact ⟨quotient, (roundToIncrement_ok_iff.mp rounded).1⟩

/-- A write of one validator that keeps its exit epoch keeps the exits. -/
private theorem ExitsKept.of_setValidatorAt {index : Nat} {old new : Validator}
    (found : getValidatorAt state index = .ok old)
    (set : state.setValidatorAt index new = .ok after) (same : new.exitEpoch = old.exitEpoch) :
    ExitsKept state after := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  refine ⟨rfl, rfl, rfl, fun validator member _ => ?_⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set member with kept | rfl
  · exact .inl ⟨validator, kept, rfl⟩
  · exact .inl ⟨old, Array.mem_of_getElem? (getValidatorAt_eq_ok_iff.mp found), same.symm⟩

/-- From Electra, the registry updates keep the exits, or the two constants of the churn are not 0.

A validator that starts to exit reads the churn of exits, which divides by both. -/
private theorem registryUpdates_exitsKept_or_constants {config : Config}
    (electra : .pectra ≤ fork) (computed : processRegistryUpdates config state = .ok after) :
    ExitsKept state after ∨
      ((if .glamsterdam ≤ fork then config.CHURN_LIMIT_QUOTIENT_GLOAS
        else config.CHURN_LIMIT_QUOTIENT) ≠ 0 ∧ preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0) := by
  refine or_iff_not_imp_right.mpr fun zero => ?_
  obtain ⟨_, -, pass⟩ := processRegistryUpdates_ok_of_electra electra computed
  refine foldlM_ok_rel ExitsKept ExitsKept.refl (fun one two => one.trans two)
    (fun _ _ _ step => ?_) pass
  obtain ⟨_, found, ⟨-, _, -, set⟩ | ⟨-, -, _, -, exited⟩ | ⟨-, -, -, set⟩ | ⟨-, -, -, rfl⟩⟩ :=
    updateRegistryEntryElectra_steps step
  · exact .of_setValidatorAt found set rfl
  · obtain ⟨_, -, ⟨-, rfl⟩ | ⟨-, _, _, _, queue, -⟩⟩ := initiateValidatorExit_ok exited
    · exact .refl _
    · simp only [exitEpochAndUpdateChurnAtFork, electra, ↓reduceDIte,
        computeExitEpochAndUpdateChurn, bind_ok_iff] at queue
      obtain ⟨_, -, _, churnOk, -⟩ := queue
      exact absurd (churnConstants_ne_zero_of_exitChurnLimitAtFork churnOk) zero
  · exact .of_setValidatorAt found set rfl
  · exact .refl _

/-- Every epoch stage other than the registry updates keeps the slot and the exit queue.

Each exit epoch it sets was set before, or is at most the current epoch. -/
private theorem ExitsKept.of_edge {config : Config} {checks : SignatureChecks}
    {stage : EpochStage} {s t : BeaconState preset fork} (edge : Edge config checks stage s t)
    (other : stage ≠ .registry) : ExitsKept s t := by
  obtain ⟨epoch, carry⟩ := edge.exitQueue other
  refine ⟨edge.slot_eq, epoch, carry, ?_⟩
  by_cases plain : stage ≠ .pendingDeposits ∧ stage ≠ .effectiveBalances ∧
      (.pq ≤ fork → stage ≠ .pendingConsolidations)
  · rw [ExitEpochsKept, edge.validators_eq ⟨other, plain.1, plain.2.1, plain.2.2⟩]
    exact ExitEpochsKept.refl _ s
  cases stage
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
      split at edge
      · obtain ⟨_, -, registry⟩ := (processPendingDepositsIzar_frame edge).registry
        intro validator member set
        rw [registry, Array.mem_append] at member
        rcases member with old | new
        · exact .inl ⟨validator, old, rfl⟩
        · -- A new validator has no exit epoch.
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_toArray.mp new)
          exact absurd rfl set
      obtain ⟨run, rfl⟩ := processPendingDeposits_applied edge
      -- The final write sets only the queue and the churn, so it keeps every validator.
      --
      -- Each deposit keeps the slot, so a new exit at once is at the current epoch of `s`.
      have kept := foldlM_ok_invariant (g := applyPendingDeposit config checks)
        (fun b => ExitEpochsKept (getCurrentEpoch s).toNat s b ∧ b.slot = s.slot)
        (fun _ _ _ held step => ⟨held.1.trans (.of_applyPendingDeposit (by
          simp only [getCurrentEpoch, held.2]; exact Nat.le_refl _) step),
          (frame_applyPendingDeposit step).slot.trans held.2⟩)
        ⟨.refl _ s, rfl⟩ run.applies
      exact kept.1
    · subst edge
      exact .refl _ _
  case effectiveBalances =>
    simp only [Edge] at edge
    exact processEffectiveBalanceUpdates_induction (ExitEpochsKept _ s)
      (fun _ _ _ prior step => prior.trans (.of_updateEffectiveBalance step)) (.refl _ s) edge
  all_goals exact absurd ⟨nofun, nofun, fun _ => nofun⟩ plain

/-- From Electra, one epoch keeps a ceiling on the exit queue, raised by the cost owed. -/
theorem processEpoch_exits_of_electra
    -- A configuration and the signature checks.
    {config : Config} {checks : SignatureChecks}
    -- The fork is Electra or later.
    (electra : .pectra ≤ fork)
    -- The epoch processing takes `state` to `after`.
    (computed : processEpoch config checks state = .ok after)
    -- The registry is within its limit.
    (within : state.RegistryWithinLimit)
    -- The effective balances sum to below 2^64.
    (summed : effectiveBalanceSum state < 2 ^ 64)
    -- The least churn is at least one increment.
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    -- The largest churn of activations and exits is at least one increment.
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    -- A ceiling on the exit queue.
    {ceiling : Nat}
    -- The ceiling is at least the first epoch at which a new exit can take effect.
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    -- The end of the exit queue and each exit epoch that is set are at most the ceiling.
    (bounded : ExitsAtMost electra ceiling state)
    -- The ceiling plus the cost of unstarted exits and the withdrawal delay is below `2^64 - 1`.
    (room : ceiling + exitCost preset state + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64 - 1)
    -- The churn carried for exits plus three churn bounds is below `2^64`.
    (carried : (state.exitBalanceToConsume electra).toNat + 3 * exitChurnCeiling config state <
      2 ^ 64)
    -- From PQ the registry updates read the exit churn from the current attesting set.
    (inRange : AttestingSetsInRange state) (held : AttestingSetHeld state (getCurrentEpoch state)) :
    -- The queue end and each set exit epoch are at most the ceiling plus the unstarted exit cost.
    ExitsAtMost electra (ceiling + exitCost preset state) after ∧
      -- The churn carried for exits is at most the larger of the one before and one churn bound.
      (after.exitBalanceToConsume electra).toNat ≤
        max (state.exitBalanceToConsume electra).toNat (exitChurnCeiling config state) := by
  obtain ⟨before, next, head, registryOk, tail⟩ := processEpoch_registryCut computed
  -- The steps before the registry updates keep the validators, the slot and the exit queue.
  obtain ⟨validators, slot, epoch, carry, sets⟩ := head.transport
    (fun (first second : BeaconState preset fork) =>
      second.validators = first.validators ∧ second.slot = first.slot ∧
        second.earliestExitEpoch = first.earliestExitEpoch ∧
        second.exitBalanceToConsume = first.exitBalanceToConsume ∧ SetsKept first second)
    (fun _ => ⟨rfl, rfl, rfl, rfl, .refl _⟩)
    (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
      two.2.2.2.1.trans one.2.2.2.1, one.2.2.2.2.trans two.2.2.2.2⟩)
    fun stage member _ _ ok => by
      have edge := action_cases.mp ok
      have queue := edge.exitQueue (by rintro rfl; simp at member)
      refine ⟨edge.validators_eq ⟨by rintro rfl; simp at member,
        by rintro rfl; simp at member, by rintro rfl; simp at member,
        fun _ => by rintro rfl; simp at member⟩, edge.slot_eq, queue.1, queue.2,
        setsKept_epochStage (by rintro rfl; simp at member) ok⟩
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
  -- From PQ they run the same pass.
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
  -- The stages before the registry updates keep the attesting sets and the validators.
  have inRangeBefore : AttestingSetsInRange before := fun pq e set read index member => by
    rw [sets.getAttestingSet_eq] at read
    rw [validators]
    exact inRange pq e set read index member
  have heldBefore : AttestingSetHeld before (getCurrentEpoch before) := fun pq => by
    rw [sets.getAttestingSet_eq, epochSame]
    exact held pq
  obtain ⟨middle, churned⟩ : ExitsAtMost electra (ceiling + exitCost preset state) next ∧
      (next.exitBalanceToConsume electra).toNat ≤
        max (state.exitBalanceToConsume electra).toNat (exitChurnCeiling config state) := by
    -- With a churn quotient or an increment of 0 no exit starts, so the old bounds stay.
    rcases registryUpdates_exitsKept_or_constants electra registryOk with
      unchanged | ⟨quotient, increment⟩
    · refine ⟨(ExitsAtMost.of_kept unchanged ⟨queuedBefore, exitsBefore⟩ (by omega)).mono
        (Nat.le_add_right _ _), ?_⟩
      rw [unchanged.2.2.1, carry]
      exact Nat.le_max_left _ _
    by_cases pq : .pq ≤ fork
    · -- From PQ the registry updates are the Electra pass at the computed activation epoch.
      obtain ⟨_, -, folded⟩ := processRegistryUpdates_ok_of_pq pq registryOk
      obtain ⟨queued, exits, carried'⟩ := foldlM_updateRegistryEntryElectra_exits
        (state := before) electra quotient withinBefore summedBefore
        (UInt64.pos_iff_ne_zero.mpr increment) minimum maximum ceiling firstBefore
        queuedBefore exitsBefore roomBefore carriedBefore inRangeBefore heldBefore folded
      rw [costSame] at queued exits
      rw [churnSame, carry] at carried'
      exact ⟨⟨by omega, fun validator member set => by have := exits validator member set; omega⟩,
        carried'⟩
    · -- The bounds on the ceiling and the exit queue are those that the registry updates need.
      obtain ⟨registered, registeredOk, queued, exits, carried', -⟩ :=
        processRegistryUpdates_total_of_electra (config := config) before electra
          (Nat.lt_of_not_le pq) quotient withinBefore summedBefore
          (UInt64.pos_iff_ne_zero.mpr increment) minimum maximum ceiling firstBefore queuedBefore
          exitsBefore roomBefore carriedBefore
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
  -- Before PQ an Izar deposit may exit its new validator at once, at the current epoch.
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

/-- From Electra and before PQ, `processEpoch_exits_of_electra` with no premise on the sets.

Before PQ no attesting set is read. -/
theorem processEpoch_exits_of_electra_of_lt {config : Config} {checks : SignatureChecks}
    (electra : .pectra ≤ fork) (beforePq : fork < .pq)
    (computed : processEpoch config checks state = .ok after)
    (within : state.RegistryWithinLimit) (summed : effectiveBalanceSum state < 2 ^ 64)
    (minimum : preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA)
    (maximum :
      preset.EFFECTIVE_BALANCE_INCREMENT ≤ config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT)
    {ceiling : Nat}
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    (bounded : ExitsAtMost electra ceiling state)
    (room : ceiling + exitCost preset state + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64 - 1)
    (carried : (state.exitBalanceToConsume electra).toNat + 3 * exitChurnCeiling config state <
      2 ^ 64) :
    ExitsAtMost electra (ceiling + exitCost preset state) after ∧
      (after.exitBalanceToConsume electra).toNat ≤
        max (state.exitBalanceToConsume electra).toNat (exitChurnCeiling config state) :=
  processEpoch_exits_of_electra electra computed within summed minimum maximum first bounded room
    carried (.of_lt beforePq state) (.of_lt beforePq state _)

/-- A validator churn limit that succeeds has a churn quotient other than 0. -/
private theorem quotient_ne_zero_of_getValidatorChurnLimit {config : Config} {limit : UInt64}
    (computed : getValidatorChurnLimit config state = .ok limit) :
    config.CHURN_LIMIT_QUOTIENT ≠ 0 := by
  intro zero
  unfold getValidatorChurnLimit at computed
  simp only [bind_ok_iff, liftArith] at computed
  obtain ⟨_, -, _, -, _, divided, -⟩ := computed
  simp [Uint64.divChecked, zero, Except.mapError] at divided

/-- Before Electra, one epoch keeps a ceiling on the exit epochs, raised by the registry size. -/
theorem processEpoch_exits_of_lt_electra
    -- A configuration and the signature checks.
    {config : Config} {checks : SignatureChecks}
    -- The fork is before Electra.
    (before : fork < .pectra)
    -- The epoch processing takes `state` to `after`.
    (computed : processEpoch config checks state = .ok after)
    -- A ceiling on the exit epochs.
    {ceiling : Nat}
    -- The ceiling must be at least the first epoch at which a new exit can take effect.
    (first : (getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ ceiling)
    -- Each exit epoch that is set must be at most the ceiling.
    (exits : ∀ validator ∈ state.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ ceiling)
    -- The ceiling plus the registry size and the withdrawal delay must stay below 2^64.
    (room : ceiling + state.validators.data.size +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64) :
    -- Take a validator after the epoch whose exit epoch is set.
    ∀ validator ∈ after.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      -- Its exit epoch is at most the ceiling plus the registry size before the epoch.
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
        fun _ => by rintro rfl; simp at member⟩, ?_⟩
      -- Every epoch stage keeps the slot.
      exact edge.slot_eq
  have sizeSame : middle.validators.data.size = state.validators.data.size := by
    rw [validators]
  have epochSame : getCurrentEpoch middle = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  -- The registry updates succeed, so the churn quotient that they read is not 0.
  obtain ⟨_, _, _, _, churnOk, -⟩ := processRegistryUpdates_activationEpochs before registryOk
  -- They set each exit epoch to at most the ceiling plus the registry size.
  --
  -- The hypotheses are the bounds that the registry updates need.
  obtain ⟨registered, registeredOk, bounded⟩ :=
    processRegistryUpdates_total_of_lt_electra (config := config) middle before
      (quotient_ne_zero_of_getValidatorChurnLimit churnOk) ceiling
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

/-- The largest bid before Izar: the larger of Electra's two maxima of an effective balance. -/
def bidCap (preset : Preset) : Nat :=
  max preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat preset.MIN_ACTIVATION_BALANCE.toNat

/-- The largest bid at a fork: `bidCap` before Izar.

From Izar it also covers the preset ceiling `MAX_EFFECTIVE_BALANCE_IZAR`. -/
def bidCapAt (preset : Preset) (fork : Base.Fork) : Nat :=
  if .izar ≤ fork then max (bidCap preset) preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat
  else bidCap preset

/-- Before Izar the largest bid is `bidCap`. -/
theorem bidCapAt_of_lt_izar (early : fork < .izar) : bidCapAt preset fork = bidCap preset := by
  have notIzar : ¬Fork.izar ≤ fork := Nat.not_le_of_lt early
  simp only [bidCapAt, notIzar, ↓reduceIte]

/-- From Izar the largest bid is the same at every fork. -/
theorem bidCapAt_of_izar (izar : .izar ≤ fork) :
    bidCapAt preset fork = max (bidCap preset) preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
  simp only [bidCapAt, izar, ↓reduceIte]

private theorem getMaxEffectiveBalance_le_bidCap (validator : Validator) :
    (getMaxEffectiveBalance preset validator).toNat ≤ bidCap preset := by
  unfold getMaxEffectiveBalance bidCap
  split <;> omega

/-- From Electra to before Izar, the cap of a validator is at most the largest bid of its fork.

From Izar the cap is the stored maximum, which an arbitrary record does not bound. -/
theorem withdrawalMaxEffectiveBalance_le_bidCapAt (electra : .pectra ≤ fork)
    (early : fork < .izar) (validator : Validator) :
    (maxEffectiveBalanceAtFork preset fork validator).toNat ≤ bidCapAt preset fork := by
  have notIzar : ¬Fork.izar ≤ fork := Nat.not_le_of_lt early
  rw [bidCapAt_of_lt_izar early]
  simp only [maxEffectiveBalanceAtFork, electra, notIzar, ↓reduceIte]
  exact getMaxEffectiveBalance_le_bidCap validator

/-- The largest bid of a fork is at most that of PQ, the largest at any fork. -/
theorem bidCapAt_le_largest (fork : Base.Fork) :
    bidCapAt preset fork ≤ bidCapAt preset .pq := by
  rw [bidCapAt_of_izar (fork := .pq) (by decide)]
  by_cases izar : .izar ≤ fork
  · rw [bidCapAt_of_izar izar]
  · rw [bidCapAt_of_lt_izar (Nat.lt_of_not_le izar)]
    exact Nat.le_max_left _ _

/-- Take the bound of a validator's effective balance.

From Electra it is at most the largest bid of its fork. -/
theorem capBoundAt_le_bidCapAt (electra : .pectra ≤ fork) (v : Validator) :
    (capBoundAt preset fork v).toNat ≤ bidCapAt preset fork := by
  by_cases izar : .izar ≤ fork
  · rw [capBoundAt_of_izar izar, bidCapAt_of_izar izar]
    exact Nat.le_max_right _ _
  · have early := Nat.lt_of_not_le izar
    rw [capBoundAt_of_lt_izar early]
    exact withdrawalMaxEffectiveBalance_le_bidCapAt electra early v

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

/-- One registry update from Electra keeps:

- the slot;
- the consolidation queue;
- each effective balance. -/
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
  · have same := (exitEpochAndUpdateChurnAtFork_validators queue).1
    obtain ⟨inside, rfl⟩ := setValidator_ok set
    have read : queued.validators.data[index.toNat] = validator := by
      have := getValidator_eq_ok_iff.mp found
      simp only [← same] at this
      exact Option.some.inj ((Array.getElem?_eq_getElem inside).symm.trans this)
    rw [effectiveBalances_putValidator inside (by rw [read]), same]

/-- From Electra, the pass of the registry updates keeps:

- the slot;
- the consolidation queue;
- each effective balance. -/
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

/-- A later state keeps the end of the consolidation queue and the churn it carried. -/
private abbrev QueueKept (s t : BeaconState preset fork) : Prop :=
  t.earliestConsolidationEpoch = s.earliestConsolidationEpoch ∧
    t.consolidationBalanceToConsume = s.consolidationBalanceToConsume

private theorem QueueKept.trans {s m t : BeaconState preset fork} (one : QueueKept s m)
    (two : QueueKept m t) : QueueKept s t :=
  ⟨two.1.trans one.1, two.2.trans one.2⟩

/-- One pending deposit keeps the end of the consolidation queue and the churn it carried.

From spec 0272625d3 a new validator registers or exits at once, and books no consolidation churn.
-/
private theorem applyPendingDeposit_queue {config : Config} {checks : SignatureChecks}
    {deposit : PendingDeposit} {s t : BeaconState preset fork}
    (computed : applyPendingDeposit config checks s deposit = .ok t) :
    QueueKept s t :=
  applyPendingDeposit_of
    QueueKept (fun _ => ⟨rfl, rfl⟩) QueueKept.trans
    (fun raised => by obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised; exact ⟨rfl, rfl⟩)
    (fun added => ⟨consolidationKept_addValidator added, carryKept_addValidator added⟩)
    (fun {_ _ _ _ _ _ _ _ _ _ _} _ _ _ _ _ written => by
      obtain ⟨_, rfl⟩ := setValidator_ok written
      exact ⟨rfl, rfl⟩)
    computed

/-- No stage of an epoch writes the end of the consolidation queue or the churn it carried.

From spec 0272625d3 only the consolidation requests of a block book consolidation churn. -/
theorem processEpoch_consolidation_eq {config : Config} {checks : SignatureChecks}
    (computed : processEpoch config checks state = .ok after) :
    after.earliestConsolidationEpoch = state.earliestConsolidationEpoch ∧
      after.consolidationBalanceToConsume = state.consolidationBalanceToConsume := by
  refine (processEpoch_trace computed).transport
    QueueKept (fun _ => ⟨rfl, rfl⟩) QueueKept.trans
    fun stage _ s t ok => ?_
  have edge := action_cases.mp ok
  by_cases registry : stage = .registry
  · subst registry
    simp only [Edge] at edge
    by_cases electra : .pectra ≤ fork
    · -- From Electra, PQ included, the registry updates are one pass of validator writes.
      obtain ⟨_, _, pass⟩ := processRegistryUpdates_ok_of_electra electra edge
      have kept := registryPassKept_foldlM pass
      exact ⟨kept.2.1, kept.2.2.2⟩
    · have beforePq : fork < .pq := Nat.lt_of_lt_of_le (Nat.lt_of_not_le electra) (by decide)
      exact ⟨(consolidationLaws beforePq).processRegistryUpdates edge,
        (carryLaws beforePq).processRegistryUpdates edge⟩
  by_cases deposits : stage = .pendingDeposits
  · subst deposits
    simp only [Edge] at edge
    split at edge
    · unfold processPendingDepositsAtFork at edge
      split at edge
      · rw [(processPendingDepositsIzar_frame edge).rest]
        exact ⟨rfl, rfl⟩
      exact processPendingDeposits_of QueueKept (fun _ => ⟨rfl, rfl⟩) QueueKept.trans
        (fun ok => applyPendingDeposit_queue ok) (fun _ _ _ => ⟨rfl, rfl⟩) edge
    · subst edge
      exact ⟨rfl, rfl⟩
  exact ⟨(edge.earliestConsolidationEpoch_eq ⟨registry, deposits⟩).2,
    (edge.consolidationBalanceToConsume_eq ⟨registry, deposits⟩).2⟩

/-- No step of an epoch lowers the end of the consolidation queue, at every fork. -/
theorem processEpoch_earliestConsolidationEpoch_le {config : Config} {checks : SignatureChecks}
    (computed : processEpoch config checks state = .ok after) (electra : .pectra ≤ fork) :
    state.earliestConsolidationEpoch electra ≤ after.earliestConsolidationEpoch electra :=
  UInt64.le_of_eq (congrFun (processEpoch_consolidation_eq computed).1 electra).symm

/-- From Electra, one epoch moves the consolidation cursor by at most the charges of its bookings.

The refill bookings fill at most `CORE_SIZE` seats.

The deposit bookings number at most `MAX_PENDING_DEPOSITS_PER_EPOCH`.

Every churn is above the least activation balance.

From spec 0272625d3 an epoch books nothing, so both lists are empty. -/
theorem processEpoch_consolidationCursor_le {config : Config} {checks : SignatureChecks}
    (electra : .pectra ≤ fork) (computed : processEpoch config checks state = .ok after) :
    ∃ refill deposits : List (Nat × Nat),
      (∀ booking ∈ refill, preset.MIN_ACTIVATION_BALANCE.toNat < booking.2 ∧
        booking.1 < 2 ^ 64 ∧
        ((∀ v ∈ state.validators.data, v.effectiveBalance.toNat ≤ bidCapAt preset fork) →
          booking.1 ≤ bidCapAt preset fork)) ∧
      refill.length ≤ min config.CORE_SIZE.toNat state.validators.data.size ∧
      (∀ booking ∈ deposits, preset.MIN_ACTIVATION_BALANCE.toNat < booking.2 ∧
        booking.1 < 2 ^ 64 ∧
        ((∀ v ∈ state.validators.data, v.effectiveBalance.toNat ≤ bidCapAt preset fork) →
          booking.1 ≤ bidCapAt preset fork)) ∧
      deposits.length ≤ preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat ∧
      (after.earliestConsolidationEpoch electra).toNat ≤
        consolidationCursor electra state + bookingCost (refill ++ deposits) := by
  refine ⟨[], [], nofun, Nat.zero_le _, nofun, Nat.zero_le _, ?_⟩
  rw [congrFun (processEpoch_consolidation_eq computed).1 electra]
  simp only [List.append_nil, bookingCost, List.map_nil, List.sum_nil, Nat.add_zero,
    consolidationCursor]
  exact Nat.le_max_left _ _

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

/-- Bookings at churns above the least activation balance cost at most a sum in total.

It is their amounts in such churns, plus one epoch for each booking. -/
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

Each booking costs at most a sum.

It is the largest amount in the least churn above the activation balance, plus one epoch.

It charges `CORE_SIZE` seats and `MAX_PENDING_DEPOSITS_PER_EPOCH` bids.

From spec 0272625d3 an epoch books none. -/
def epochConsolidationCharge (preset : Preset) (config : Config) : Nat :=
  (config.CORE_SIZE.toNat + preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat) *
    ((2 ^ 64 - 1) / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1)

-- `capped` keeps its name so that existing readers keep their arguments, named ones included.
set_option linter.unusedVariables false in
/-- From Electra, one epoch raises the consolidation cursor by at most an envelope of the state.

The envelope charges each fillable seat and each deposit bid as one booking of at most `bidCapAt`.

From spec 0272625d3 an epoch books nothing, so `capped` is unused. -/
theorem processEpoch_consolidationCursor_envelope {config : Config} {checks : SignatureChecks}
    (electra : .pectra ≤ fork) (capped : .pq ≤ fork → EffectiveBalancesCapped state)
    (computed : processEpoch config checks state = .ok after) :
    (after.earliestConsolidationEpoch electra).toNat ≤ consolidationCursor electra state +
      (min config.CORE_SIZE.toNat state.validators.data.size +
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat) *
        (bidCapAt preset fork / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1) := by
  rw [congrFun (processEpoch_consolidation_eq computed).1 electra]
  unfold consolidationCursor
  omega

/-- The envelope of a state is at most the charge of an epoch. -/
theorem consolidationEnvelope_le_epochConsolidationCharge (config : Config)
    (state : BeaconState preset fork) :
    (min config.CORE_SIZE.toNat state.validators.data.size +
          preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat) *
        (bidCapAt preset fork / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1) ≤
      epochConsolidationCharge preset config := by
  unfold epochConsolidationCharge
  have capLe : bidCapAt preset fork ≤ 2 ^ 64 - 1 := by
    unfold bidCapAt bidCap
    have := preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat_lt
    have := preset.MIN_ACTIVATION_BALANCE.toNat_lt
    have := preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat_lt
    split <;> omega
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.min_le_left _ _) _)
    (Nat.add_le_add_right (Nat.div_le_div_right capLe) 1)

/-- From Electra, one epoch keeps or raises the end of the consolidation queue.

It raises it to at most the later of that end and the first activation epoch, plus a charge.

The charge is that of an epoch.

From spec 0272625d3 an epoch keeps that end. -/
theorem processEpoch_consolidation_charged {config : Config} {checks : SignatureChecks}
    (electra : .pectra ≤ fork) (computed : processEpoch config checks state = .ok after) :
    state.earliestConsolidationEpoch electra ≤ after.earliestConsolidationEpoch electra ∧
      (after.earliestConsolidationEpoch electra).toNat ≤
        max (state.earliestConsolidationEpoch electra).toNat
          ((getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) +
        epochConsolidationCharge preset config := by
  refine ⟨processEpoch_earliestConsolidationEpoch_le computed electra, ?_⟩
  rw [congrFun (processEpoch_consolidation_eq computed).1 electra]
  omega

/-- The most that one epoch can move the consolidation cursor, for a budget of effective balances.

Each seat and each deposit bid books at most `bidCap`, at a churn above the activation balance.

The budget term is kept from the earlier charge, whose refill sum it bounded.

An epoch books nothing, so Electra's `bidCap` also serves from Izar. -/
def epochConsolidationChargeAt (preset : Preset) (config : Config) (budget : Nat) : Nat :=
  budget / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) +
    (config.CORE_SIZE.toNat + preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat) *
      (bidCap preset / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1)

-- `capped` keeps its name so that existing readers keep their arguments, named ones included.
set_option linter.unusedVariables false in
/-- From Electra, one epoch keeps or raises the end of the consolidation queue.

The new end is at most the later of the old end and the first activation epoch, plus a charge.

The charge is that of an epoch, for a budget at least the effective balances.

From spec 0272625d3 an epoch keeps that end, so `capped` is unused. -/
theorem processEpoch_consolidation_chargedAt {config : Config} {checks : SignatureChecks}
    {budget : Nat} (electra : .pectra ≤ fork) (_budgeted : effectiveBalanceSum state ≤ budget)
    (capped : .pq ≤ fork → EffectiveBalancesCapped state)
    (computed : processEpoch config checks state = .ok after) :
    state.earliestConsolidationEpoch electra ≤ after.earliestConsolidationEpoch electra ∧
      (after.earliestConsolidationEpoch electra).toNat ≤
        max (state.earliestConsolidationEpoch electra).toNat
          ((getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) +
        epochConsolidationChargeAt preset config budget := by
  refine ⟨processEpoch_earliestConsolidationEpoch_le computed electra, ?_⟩
  rw [congrFun (processEpoch_consolidation_eq computed).1 electra]
  omega

/-- The most that one epoch can move the consolidation cursor, with capped effective balances.

Each seat and each deposit bid books at most `bidCap`, at a churn above the activation balance.

An epoch books nothing, so Electra's `bidCap` also serves from Izar.

On mainnet it is `(7168 + 16) * 64`, which is 459,776 epochs.

The 64 is one more than 2,048 ETH over 32 ETH and 1 Gwei, rounded down.

With 32 blocks of at most `blockChargeCapped`, 512 each, an epoch charges the queue 476,160 epochs.

From a low anchor, `FAR_FUTURE_EPOCH` is then about `4e13` epochs away, about `5e8` years. -/
def epochConsolidationChargeCapped (preset : Preset) (config : Config) : Nat :=
  (config.CORE_SIZE.toNat + preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat) *
    (bidCap preset / (preset.MIN_ACTIVATION_BALANCE.toNat + 1) + 1)

-- `capped` keeps its name so that existing readers keep their arguments, named ones included.
set_option linter.unusedVariables false in
/-- From Electra, one epoch keeps or raises the end of the consolidation queue.

The new end is at most the later of the old end and the first activation epoch, plus a charge.

The charge is the capped charge of an epoch.

From spec 0272625d3 an epoch keeps that end, so `capped` is unused. -/
theorem processEpoch_consolidation_chargedCapped {config : Config} {checks : SignatureChecks}
    (electra : .pectra ≤ fork) (capped : .pq ≤ fork → EffectiveBalancesCapped state)
    (computed : processEpoch config checks state = .ok after) :
    state.earliestConsolidationEpoch electra ≤ after.earliestConsolidationEpoch electra ∧
      (after.earliestConsolidationEpoch electra).toNat ≤
        max (state.earliestConsolidationEpoch electra).toNat
          ((getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) +
        epochConsolidationChargeCapped preset config := by
  refine ⟨processEpoch_earliestConsolidationEpoch_le computed electra, ?_⟩
  rw [congrFun (processEpoch_consolidation_eq computed).1 electra]
  omega

/-! ## The consolidation churn carried through an epoch -/

/-- From Electra, one epoch leaves the consolidation churn it carries within a bound.

The bound is the larger of the churn it started with and one consolidation churn bound.

That bound is read on the state it starts from.

From spec 0272625d3 no stage writes the field. -/
theorem processEpoch_consolidationBalanceToConsume_le {config : Config}
    {checks : SignatureChecks} (electra : .pectra ≤ fork)
    (computed : processEpoch config checks state = .ok after) :
    (after.consolidationBalanceToConsume electra).toNat ≤
      max (state.consolidationBalanceToConsume electra).toNat
        (consolidationChurnCeiling config state) := by
  rw [congrFun (processEpoch_consolidation_eq computed).2 electra]
  exact Nat.le_max_left _ _

end EthLib.Consensus
