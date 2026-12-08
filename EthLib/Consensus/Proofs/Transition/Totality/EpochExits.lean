module

public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryElectra
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.Transition.PendingDepositActivity
import EthLib.Consensus.Proofs.Transition.PqDeposits
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle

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
    simp only [bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨_, _, _, loweredOk, _, raisedOk, ⟨passed, read⟩, passedOk, computed⟩ := computed
    cases computed
    obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp loweredOk
    obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raisedOk
    exact (passPendingConsolidations_earliestConsolidationEpoch (result := (passed, read))
      passedOk :)

/-- Every epoch stage keeps the slot and the end of the consolidation queue, at every fork.

The registry updates and the pending deposits are the exceptions, since from PQ they book
consolidation churn. -/
theorem EpochStage.Edge.earliestConsolidationEpoch_eq {config : Config}
    {checks : SignatureChecks} {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : Edge config checks stage s t)
    (other : stage ≠ .registry ∧ stage ≠ .pendingDeposits) :
    t.slot = s.slot ∧ t.earliestConsolidationEpoch = s.earliestConsolidationEpoch := by
  refine ⟨edge.slot_eq, ?_⟩
  cases stage <;> simp only [Edge] at edge
  case registry | pendingDeposits => simp at other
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
  rcases applyPendingDeposit_cases computed with rfl | ⟨_, raised⟩ | ⟨_, added⟩
  · exact .refl _ _
  · obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    exact .refl _ _
  · intro validator member set
    rw [addValidatorToRegistry_validators_eq_push added, Array.mem_push] at member
    rcases member with old | rfl
    · exact .inl ⟨validator, old, rfl⟩
    · exact absurd rfl set

/-- A PQ admission keeps the registry size, and the exit epoch at each position. -/
private theorem replaceSmallest_size {electra : .pectra ≤ fork} {index : ValidatorIndex}
    {perEpoch amount forkEpoch : UInt64} {path : PqDeposits.Admission} {won : Bool}
    (run : PqDeposits.replaceSmallest perEpoch state electra index amount path forkEpoch =
      .ok (after, won)) : after.validators.data.size = state.validators.data.size := by
  unfold PqDeposits.replaceSmallest at run
  split at run
  · cases run; rfl
  split at run
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨⟨mid, a⟩, scheduled, _, set, rfl, _⟩ := run
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    unfold PqDeposits.schedule at scheduled
    obtain ⟨⟨moved, b⟩, move, rest⟩ := bind_ok_iff.mp scheduled
    have size := (PqDeposits.moveToActiveValidator_frame move).1
    cases path with
    | fromReserve =>
      cases rest
      simpa [BeaconState.putValidator] using size
    | newValidator =>
      simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at rest
      obtain ⟨_, _, _, _, _, set', rfl, rfl⟩ := rest
      obtain ⟨_, rfl⟩ := setValidator_ok set'
      simpa [BeaconState.putValidator] using size
  · cases run; rfl

/-- A PQ pending deposit sets no exit epoch, except the one of a new validator that wins no seat.

That validator exits at the current epoch. -/
private theorem ExitEpochsKept.of_applyPendingDepositPq {config : Config}
    {checks : SignatureChecks} {pq : .pq ≤ fork} {deposit : PendingDeposit}
    (run : applyPendingDepositPq config checks state pq deposit = .ok after) :
    ExitEpochsKept (getCurrentEpoch state).toNat state after := by
  unfold applyPendingDepositPq at run
  dsimp only at run
  split at run
  · -- A top-up credits a known validator and may book its return, which keeps every exit.
    simp only [bind_ok_iff, liftAccessor_ok] at run
    obtain ⟨_, _, top⟩ := run
    have frame := PqDeposits.applyTopUp_frame top
    exact .of_frame frame.1 fun i old found => by
      obtain ⟨next, read, same, -⟩ := frame.2 i old found
      exact ⟨next, read, same⟩
  obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp run
  cases creates
  · cases rest
    exact .refl _ _
  simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
  obtain ⟨index, _, added, add, v, _, branch⟩ := rest
  -- The new validator has no exit epoch.
  have one : ExitEpochsKept (getCurrentEpoch state).toNat state added := by
    intro validator member set
    rw [addValidatorToRegistry_validators_eq_push add, Array.mem_push] at member
    rcases member with old | rfl
    · exact .inl ⟨validator, old, rfl⟩
    · exact absurd rfl set
  -- A new validator that wins no seat exits at the current epoch.
  have refund {t : BeaconState preset fork} (fast : (do
      let w ← liftAccessor (liftArith (addChecked (getCurrentEpoch state)
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
      liftAccessor (added.setValidator index
        { v with exitEpoch := getCurrentEpoch state, withdrawableEpoch := w })) = .ok t) :
      ExitEpochsKept (getCurrentEpoch state).toNat state t := by
    simp only [bind_ok_iff, liftAccessor_ok] at fast
    obtain ⟨_, _, set⟩ := fast
    obtain ⟨_, rfl⟩ := setValidator_ok set
    intro validator member exited
    simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
    rcases Array.mem_or_eq_of_mem_set member with old | rfl
    · exact one validator old exited
    · exact .inr (Nat.le_refl _)
  split at branch
  · simp only [bind_ok_iff, liftAccessor_ok] at branch
    obtain ⟨_, _, ⟨scheduled, won⟩, replace, finish⟩ := branch
    cases won
    · exact refund finish
    cases finish
    -- A new validator that wins a seat books an activation, which keeps every exit.
    have two : ExitEpochsKept (getCurrentEpoch state).toNat added scheduled :=
      .of_frame (replaceSmallest_size replace)
        fun i old found => PqDeposits.replaceSmallest_exitEpoch (pq := pq) replace i old found
    exact one.trans two
  · exact refund branch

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

/-- The PQ refill books activations and consolidation churn only.

It keeps the exit queue, and the exit epoch at each position. -/
private theorem refill_kept {config : Config} {perEpoch : Gwei} {electra : .pectra ≤ fork}
    (ok : PqDeposits.refill config perEpoch state electra = .ok after) :
    after.earliestExitEpoch = state.earliestExitEpoch ∧
      after.exitBalanceToConsume = state.exitBalanceToConsume ∧ ExitEpochsKept 0 state after := by
  unfold PqDeposits.refill at ok
  split at ok
  · cases ok
    exact ⟨rfl, rfl, .refl 0 _⟩
  refine foldlM_ok_rel (fun s t => t.earliestExitEpoch = s.earliestExitEpoch ∧
      t.exitBalanceToConsume = s.exitBalanceToConsume ∧ ExitEpochsKept 0 s t)
    (fun s => ⟨rfl, rfl, .refl 0 s⟩)
    (fun one two => by
      exact ⟨two.1.trans one.1, two.2.1.trans one.2.1, one.2.2.trans two.2.2⟩) ?_ ok
  intro s entry t step
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨_, _, ⟨mid, _⟩, moved, rfl⟩ := step
  have frame := PqDeposits.moveToActiveValidator_frame moved
  have queue : mid.earliestExitEpoch = s.earliestExitEpoch ∧
      mid.exitBalanceToConsume = s.exitBalanceToConsume := by
    simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at moved
    obtain ⟨_, _, ⟨_, _⟩, _, _, _, _, set, rfl, rfl⟩ := moved
    obtain ⟨_, rfl⟩ := setValidator_ok set
    exact ⟨rfl, rfl⟩
  refine ⟨queue.1, queue.2, .of_frame frame.1 fun i old found => ?_⟩
  obtain ⟨next, read, same, -⟩ := frame.2 i old found
  exact ⟨next, read, same⟩

/-- From Electra, the pending deposits succeed only when the churn of deposits does. -/
private theorem depositChurnLimit_of_atFork {config : Config} {checks : SignatureChecks}
    {electra : .pectra ≤ fork}
    (computed : processPendingDepositsAtFork config checks state electra = .ok after) :
    ∃ churn, depositChurnLimit config state = .ok churn := by
  unfold processPendingDepositsAtFork at computed
  split at computed
  all_goals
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
  by_cases plain : stage ≠ .pendingDeposits ∧ stage ≠ .effectiveBalances
  · rw [ExitEpochsKept, edge.validators_eq ⟨other, plain⟩]
    exact ExitEpochsKept.refl _ s
  cases stage
  case pendingDeposits =>
    simp only [Edge] at edge
    split at edge
    · unfold processPendingDepositsAtFork at edge
      split at edge
      · rename_i pq
        -- Each PQ deposit keeps the slot, so each refund exits at the current epoch of `s`.
        have kept := processPendingDeposits_of
          (applyOne := fun s => applyPendingDepositPq config checks s pq)
          (fun a b => b.slot = a.slot ∧ ExitEpochsKept (getCurrentEpoch a).toNat a b)
          (fun a => ⟨rfl, .refl _ a⟩)
          (fun one two => ⟨two.1.trans one.1, .trans_of_slot one.1 one.2 two.2⟩)
          (fun step => ⟨(applyPendingDepositPq_forkActiveAt step).1,
            .of_applyPendingDepositPq step⟩)
          (fun a _ _ => ⟨rfl, fun validator member _ => .inl ⟨validator, member, rfl⟩⟩) edge
        exact kept.2
      · obtain ⟨run, rfl⟩ := processPendingDeposits_applied edge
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
  all_goals exact absurd ⟨nofun, nofun⟩ plain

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
        by rintro rfl; simp at member, by rintro rfl; simp at member⟩, ?_, queue.1, queue.2⟩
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
  -- At PQ they run the same pass with no activation, then refill the seats.
  --
  -- The refill books activations and consolidation churn, so it moves no exit.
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
    · obtain ⟨updated, _, pass, -, refill⟩ := processRegistryUpdates_ok_of_pq pq registryOk
      obtain ⟨queued, exits, carried'⟩ := foldlM_updateRegistryEntryElectra_exits electra
        quotient withinBefore summedBefore increment minimum maximum ceiling firstBefore
        queuedBefore exitsBefore roomBefore carriedBefore pass
      obtain ⟨earliest, left, refilled⟩ := refill_kept refill
      rw [costSame] at queued exits
      rw [churnSame, carry] at carried'
      refine ⟨⟨by rw [earliest]; omega, fun validator member set => ?_⟩, by
        rw [left]; exact carried'⟩
      rcases refilled validator member set with ⟨old, oldMember, same⟩ | low
      · have := exits old oldMember (by rw [same]; exact set)
        rw [← same]
        omega
      · omega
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
  -- At PQ a new validator that wins no seat exits at once, at the current epoch.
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
        by rintro rfl; simp at member, by rintro rfl; simp at member⟩, ?_⟩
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

/-- A PQ booking moves the queue by at most its amount in churns plus one epoch.

It keeps the slot. -/
theorem moveToActiveValidator_consolidationCursor {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {perEpoch amount forkEpoch epoch : UInt64}
    (moved : PqDeposits.moveToActiveValidator perEpoch state electra index amount forkEpoch =
      .ok (after, epoch))
    (positive : 0 < perEpoch.toNat) :
    after.slot = state.slot ∧ consolidationCursor electra after ≤
      consolidationCursor electra state + bookingCost [(amount.toNat, perEpoch.toNat)] := by
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, liftArith, mapError_ok_iff, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at moved
  obtain ⟨first, firstOk, ⟨atEpoch, left⟩, queued, _, _, _, set, rfl, rfl⟩ := moved
  obtain ⟨_, rfl⟩ := setValidator_ok set
  have firstValue := (computeActivationExitEpoch_ok_iff.mp firstOk).2
  obtain ⟨placed, spent, last⟩ := churnQueue_spend queued
  have placedNat := UInt64.le_iff_toNat_le.mp placed
  have maxNat := UInt64.toNat_max (state.earliestConsolidationEpoch electra) first
  refine ⟨rfl, ?_⟩
  show max atEpoch.toNat ((getCurrentEpoch state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) ≤
    consolidationCursor electra state + bookingCost [(amount.toNat, perEpoch.toNat)]
  simp only [consolidationCursor, bookingCost, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  rcases last with same | below
  · have := congrArg UInt64.toNat same
    rw [maxNat] at this
    have := Nat.zero_le (amount.toNat / perEpoch.toNat)
    omega
  · have step := epochs_le_div_add_one positive (Nat.le_refl perEpoch.toNat)
      (epochs := atEpoch.toNat - (state.earliestConsolidationEpoch electra ⊔ first).toNat)
      (amount := amount.toNat) (by omega) below
    rw [maxNat] at step placedNat
    have := Nat.zero_le (amount.toNat / perEpoch.toNat)
    omega

/-- A PQ admission books at most one amount, at a churn above the least activation balance.

It keeps the slot. -/
theorem replaceSmallest_consolidationCursor {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {perEpoch amount forkEpoch : UInt64}
    {path : PqDeposits.Admission} {won : Bool}
    (run : PqDeposits.replaceSmallest perEpoch state electra index amount path forkEpoch =
      .ok (after, won)) :
    after.slot = state.slot ∧ ∃ bookings : List (Nat × Nat), bookings.length ≤ 1 ∧
      (∀ booking ∈ bookings, preset.MIN_ACTIVATION_BALANCE.toNat < booking.2 ∧
        booking.1 = amount.toNat) ∧
      consolidationCursor electra after ≤ consolidationCursor electra state + bookingCost bookings
    := by
  unfold PqDeposits.replaceSmallest at run
  split at run
  · cases run
    exact ⟨rfl, [], by simp, by simp, by simp [bookingCost]⟩
  rename_i enabled
  have above : preset.MIN_ACTIVATION_BALANCE.toNat < perEpoch.toNat :=
    UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp enabled)
  split at run
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at run
    obtain ⟨⟨mid, a⟩, scheduled, _, set, rfl, _⟩ := run
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    unfold PqDeposits.schedule at scheduled
    obtain ⟨⟨moved, b⟩, move, rest⟩ := bind_ok_iff.mp scheduled
    obtain ⟨slot, cursor⟩ := moveToActiveValidator_consolidationCursor move (by omega)
    have done : moved.slot = state.slot ∧ ∃ bookings : List (Nat × Nat), bookings.length ≤ 1 ∧
        (∀ booking ∈ bookings, preset.MIN_ACTIVATION_BALANCE.toNat < booking.2 ∧
          booking.1 = amount.toNat) ∧
        consolidationCursor electra moved ≤
          consolidationCursor electra state + bookingCost bookings :=
      ⟨slot, [(amount.toNat, perEpoch.toNat)], by simp, by simp [above], cursor⟩
    cases path with
    | fromReserve =>
      cases rest
      exact done
    | newValidator =>
      simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at rest
      obtain ⟨_, _, _, _, _, set', rfl, rfl⟩ := rest
      obtain ⟨_, rfl⟩ := setValidator_ok set'
      exact done
  · cases run
    exact ⟨rfl, [], by simp, by simp, by simp [bookingCost]⟩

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
    t.validators.data.map (·.effectiveBalance) = s.validators.data.map (·.effectiveBalance)

private theorem registryPassKept_setValidatorAt {s t : BeaconState preset fork} {index : Nat}
    {old validator : Validator} (found : getValidatorAt s index = .ok old)
    (set : s.setValidatorAt index validator = .ok t)
    (same : validator.effectiveBalance = old.effectiveBalance) : RegistryPassKept s t := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have read : s.validators.data[index] = old := by
    simpa [getValidatorAt, inside] using found
  exact ⟨rfl, rfl, effectiveBalances_putValidator inside (read ▸ same)⟩

private theorem registryPassKept_exit {config : Config} {s t : BeaconState preset fork}
    {index : ValidatorIndex} (computed : initiateValidatorExit config s index = .ok t) :
    RegistryPassKept s t := by
  refine ⟨(frame_initiateValidatorExit computed).slot, consolidationKept_exit computed, ?_⟩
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
  refine foldlM_ok_rel RegistryPassKept (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩)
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
    exact ok ▸ ⟨rfl, rfl, rfl⟩

/-- A prefix of a sorted filter of a list sums to at most the list, and is no longer. -/
private theorem take_mergeSort_filter_le {α : Type} (f : α → Nat) (list : List α) (count : Nat)
    (keep : α → Bool) (order : α → α → Bool) :
    (((list.filter keep).mergeSort order).take count |>.map f).sum ≤ (list.map f).sum ∧
      (((list.filter keep).mergeSort order).take count).length ≤ list.length := by
  have perm := List.mergeSort_perm (list.filter keep) order
  refine ⟨?_, ?_⟩
  · refine Nat.le_trans ((List.take_sublist _ _).map f |>.sum_le_sum fun _ _ => Nat.zero_le _) ?_
    rw [(perm.map f).sum_eq]
    exact (List.filter_sublist.map f).sum_le_sum fun _ _ => Nat.zero_le _
  · refine Nat.le_trans (List.take_sublist _ _).length_le ?_
    rw [perm.length_eq]
    exact List.filter_sublist.length_le

/-- The refill entries hold at most the registry, so their effective balances sum to at most the
registry's. -/
theorem refillEntries_effectiveBalances (config : Config) (state : BeaconState preset fork) :
    ((PqDeposits.refillEntries config state).map (·.1.effectiveBalance.toNat)).sum ≤
        effectiveBalanceSum state ∧
      (PqDeposits.refillEntries config state).length ≤ state.validators.data.size := by
  have total : (state.validators.data.toList.zipIdx.map (·.1.effectiveBalance.toNat)).sum =
      effectiveBalanceSum state := by
    unfold effectiveBalanceSum
    congr 1
    calc state.validators.data.toList.zipIdx.map (·.1.effectiveBalance.toNat)
        = (state.validators.data.toList.zipIdx.map Prod.fst).map
            (·.effectiveBalance.toNat) := by rw [List.map_map]; rfl
      _ = _ := by rw [List.zipIdx_map_fst]
  unfold PqDeposits.refillEntries
  dsimp only
  split
  · simp
  have bound := take_mergeSort_filter_le (fun e : Validator × Nat => e.1.effectiveBalance.toNat)
    state.validators.data.toList.zipIdx
  exact ⟨(bound _ _ _).1.trans total.le, (bound _ _ _).2.trans (by simp)⟩

/-- The PQ refill books each of its entries at its effective balance and the churn of the refill.

When that churn is at most the least activation balance, it books nothing. It keeps the slot. -/
theorem refill_consolidationCursor {config : Config} {perEpoch : Gwei}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork}
    (ok : PqDeposits.refill config perEpoch state electra = .ok after) :
    after.slot = state.slot ∧ ∃ bookings : List (Nat × Nat),
      (bookings = [] ∨ preset.MIN_ACTIVATION_BALANCE < perEpoch ∧
        bookings = (PqDeposits.refillEntries config state).map
          fun entry => (entry.1.effectiveBalance.toNat, perEpoch.toNat)) ∧
      consolidationCursor electra after ≤ consolidationCursor electra state + bookingCost bookings
    := by
  unfold PqDeposits.refill at ok
  split at ok
  · cases ok
    exact ⟨rfl, [], .inl rfl, by simp [bookingCost]⟩
  rename_i enabled
  have above : preset.MIN_ACTIVATION_BALANCE < perEpoch := UInt64.not_le.mp enabled
  have positive : 0 < perEpoch.toNat := by
    have := UInt64.lt_iff_toNat_lt.mp above
    omega
  suffices each : ∀ (entries : List (Validator × Nat)) (start : BeaconState preset fork),
      entries.foldlM (fun s (v, i) => do
        let index ← liftArith (ofNatChecked i)
        return (← PqDeposits.moveToActiveValidator perEpoch s electra index v.effectiveBalance
          config.PQ_FORK_EPOCH).1) start = .ok after →
      after.slot = start.slot ∧ consolidationCursor electra after ≤
        consolidationCursor electra start + bookingCost
          (entries.map fun entry => (entry.1.effectiveBalance.toNat, perEpoch.toNat)) by
    obtain ⟨slot, cursor⟩ := each _ _ ok
    exact ⟨slot, _, .inr ⟨above, rfl⟩, cursor⟩
  intro entries
  induction entries with
  | nil =>
    intro start folded
    cases folded
    exact ⟨rfl, by simp [bookingCost]⟩
  | cons entry rest ih =>
    intro start folded
    rw [List.foldlM_cons] at folded
    obtain ⟨middle, step, folded⟩ := bind_ok_iff.mp folded
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
    obtain ⟨_, _, ⟨_, _⟩, moved, rfl⟩ := step
    obtain ⟨slot, cursor⟩ := moveToActiveValidator_consolidationCursor moved positive
    obtain ⟨slot', cursor'⟩ := ih _ folded
    refine ⟨slot'.trans slot, ?_⟩
    simp only [bookingCost, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at cursor ⊢
    simp only [bookingCost] at cursor'
    omega

end EthLib.Consensus
