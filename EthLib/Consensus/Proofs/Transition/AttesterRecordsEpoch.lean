module

public import EthLib.Consensus.Proofs.Transition.AttesterRecords
public import EthLib.Consensus.Transition.EpochPending
public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.EpochRewards
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.EpochJustification
import EthLib.Consensus.Proofs.Transition.BuilderPayments
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.PqSeatWrites
import EthLib.Consensus.Proofs.Transition.Requests
public import EthLib.Consensus.Transition.ForkBoundary

/-!
# Proofs: the attester records over an epoch and a slot

From PQ an epoch and a slot keep the attester records unique, and keep each record following
the activation of its validator. Neither needs a ceiling on the epochs of the run.
-/

@[expose] public section

namespace EthLib.Consensus

open Base AttesterRecords

variable {preset : Preset} {fork : Base.Fork}

/-! ## The pending deposits -/

/-- A new validator keeps the records, the slot and every activation of the registry. -/
theorem ActivityStep.of_addValidatorToRegistry {s t : BeaconState preset fork}
    {pubkey : Cryptography.Bls.BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    (computed : addValidatorToRegistry s pubkey credentials amount = .ok t) :
    ActivityStep s t := by
  have pushed := addValidatorToRegistry_validators_eq_push computed
  have rest : t.attesterRecords = s.attesterRecords ∧ t.slot = s.slot := by
    unfold addValidatorToRegistry at computed
    split at computed
    · simp only [addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at computed
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := computed
      exact ⟨rfl, rfl⟩
    · split at computed
      · cases computed
        exact ⟨rfl, rfl⟩
      · cases computed
  refine ⟨rest.1, rest.2, fun i v found => ⟨v, ?_, id⟩⟩
  rw [pushed, Array.getElem?_push]
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  simp [Nat.ne_of_lt inside, found]

/-- From PQ, a pending deposit keeps the records unique and following activation.

It writes a balance, appends a validator or appends a registration, and no record. -/
theorem applyPendingDeposit_follow {config : Config} {checks : SignatureChecks}
    {s t : BeaconState preset fork} {pq : .pq ≤ fork} {deposit : PendingDeposit}
    (unique : Unique (records s pq)) (held : RecordsFollowActivation s pq)
    (computed : applyPendingDeposit config checks s deposit = .ok t) :
    Unique (records t pq) ∧ RecordsFollowActivation t pq ∧ ActivationKept s t ∧
      t.slot = s.slot := by
  have step : ActivityStep s t :=
    applyPendingDeposit_of ActivityStep ActivityStep.refl (fun one two => one.trans two)
      (fun raised => by
        obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
        exact ⟨rfl, rfl, .of_data rfl⟩)
      (fun added => ActivityStep.of_addValidatorToRegistry added)
      (fun _ _ _ _ => ⟨rfl, rfl, .of_data rfl⟩) computed
  obtain ⟨tUnique, tHeld⟩ := step.follow unique held
  exact ⟨tUnique, tHeld, step.kept, step.slot⟩

/-! ## Balance writes -/

theorem ActivityStep.of_increaseBalance {s t : BeaconState preset fork} {index : ValidatorIndex}
    {delta : Gwei} (computed : increaseBalance s index delta = .ok t) : ActivityStep s t := by
  obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp computed
  exact ⟨rfl, rfl, .of_data rfl⟩

theorem ActivityStep.of_decreaseBalance {s t : BeaconState preset fork} {index : ValidatorIndex}
    {delta : Gwei} (computed : decreaseBalance s index delta = .ok t) : ActivityStep s t := by
  obtain ⟨_, set⟩ := decreaseBalance_ok computed
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact ⟨rfl, rfl, .of_data rfl⟩

/-- From PQ, raising the frozen effective balance of a target keeps its activation epoch. -/
theorem ActivityStep.of_increaseFrozenEffectiveBalance {s t : BeaconState preset fork}
    {pq : .pq ≤ fork} {index : ValidatorIndex} {amount : Gwei}
    (computed : increaseFrozenEffectiveBalance s pq index amount = .ok t) : ActivityStep s t := by
  unfold increaseFrozenEffectiveBalance at computed
  obtain ⟨v, found, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed; exact .refl _
  split at computed
  · simp only [pure, Except.pure, Except.ok.injEq] at computed
    subst computed; exact .refl _
  obtain ⟨_, -, set⟩ := bind_ok_iff.mp computed
  exact .of_setValidator (getValidator_eq_ok_iff.mp found) (by rfl) set

/-- A pass over the pending consolidations keeps the records and every activation epoch. -/
theorem ActivityStep.of_passPendingConsolidations {nextEpoch : Epoch} :
    ∀ (consolidations : List PendingConsolidation) (s : BeaconState preset fork) result,
      passPendingConsolidations nextEpoch s consolidations = .ok result →
      ActivityStep s result.1
  | [], s, result, computed => by
    simp only [passPendingConsolidations, pure, Except.pure, Except.ok.injEq] at computed
    subst computed; exact .refl _
  | c :: rest, s, result, computed => by
    simp only [passPendingConsolidations, bind_ok_iff, liftAccessor_ok] at computed
    obtain ⟨source, -, computed⟩ := computed
    split at computed
    · obtain ⟨⟨u, read⟩, passed, last⟩ := bind_ok_iff.mp computed
      simp only [pure, Except.pure, Except.ok.injEq] at last
      subst last
      exact ActivityStep.of_passPendingConsolidations rest s (u, read) passed
    split at computed
    · simp only [pure, Except.pure, Except.ok.injEq] at computed
      subst computed; exact .refl _
    obtain ⟨_, -, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨lowered, loweredOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨raised, raisedOk, computed⟩ := bind_ok_iff.mp computed
    have head := (ActivityStep.of_decreaseBalance (liftAccessor_ok.mp loweredOk)).trans
      (ActivityStep.of_increaseBalance (liftAccessor_ok.mp raisedOk))
    split at computed
    · obtain ⟨frozen, frozenOk, computed⟩ := bind_ok_iff.mp computed
      obtain ⟨⟨u, read⟩, passed, last⟩ := bind_ok_iff.mp computed
      simp only [pure, Except.pure, Except.ok.injEq] at last
      subst last
      exact head.trans ((ActivityStep.of_increaseFrozenEffectiveBalance
        (liftAccessor_ok.mp frozenOk)).trans
        (ActivityStep.of_passPendingConsolidations rest frozen (u, read) passed))
    · obtain ⟨m, mOk, computed⟩ := bind_ok_iff.mp computed
      simp only [pure, Except.pure, Except.ok.injEq] at mOk
      subst mOk
      obtain ⟨⟨u, read⟩, passed, last⟩ := bind_ok_iff.mp computed
      simp only [pure, Except.pure, Except.ok.injEq] at last
      subst last
      exact head.trans (ActivityStep.of_passPendingConsolidations rest raised (u, read) passed)

/-- The pending consolidations keep the records and every activation epoch. -/
theorem ActivityStep.of_processPendingConsolidations {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} (computed : processPendingConsolidations s electra = .ok t) :
    ActivityStep s t := by
  simp only [processPendingConsolidations, bind_ok_iff, liftAccessor_ok] at computed
  obtain ⟨_, -, ⟨u, read⟩, passed, last⟩ := computed
  simp only [pure, Except.pure, Except.ok.injEq] at last
  subst last
  have step := ActivityStep.of_passPendingConsolidations _ s _ passed
  exact ⟨step.records, step.slot, step.kept⟩

/-! ## The stages of an epoch -/

/-- Every epoch stage but five keeps the attester records, the registry and the slot.

From PQ the seat pass writes records and activation epochs. -/
theorem EpochStage.Edge.attesterRecords {config : Config} {checks : SignatureChecks}
    {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t)
    (other : stage ≠ .registry ∧ stage ≠ .pendingDeposits ∧ stage ≠ .pendingConsolidations ∧
      stage ≠ .effectiveBalances) (seats : stage ≠ .seats := by decide) :
    t.attesterRecords = s.attesterRecords ∧ t.validators = s.validators ∧ t.slot = s.slot ∧
      t.earliestConsolidationEpoch = s.earliestConsolidationEpoch := by
  cases stage <;> simp only [EpochStage.Edge] at edge
  case justification =>
    obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok edge
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
      rw [← rest]
      exact ⟨rfl, rfl, rfl, rfl⟩
  case inactivity =>
    split at edge
    · rw [processInactivityUpdates_frame edge]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl⟩
  case rewards =>
    rw [processRewardsAndPenalties_frame edge]
    exact ⟨rfl, rfl, rfl, rfl⟩
  case reserveRewards =>
    split at edge
    · exact processReserveRewards_rel
        (fun a b => b.attesterRecords = a.attesterRecords ∧ b.validators = a.validators ∧
          b.slot = a.slot ∧ b.earliestConsolidationEpoch = a.earliestConsolidationEpoch)
        (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
        (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
          two.2.2.2.trans one.2.2.2⟩)
        (fun ok => by
          obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp ok; exact ⟨rfl, rfl, rfl, rfl⟩)
        edge
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl⟩
  case slashings =>
    rw [processSlashings_frame edge]
    exact ⟨rfl, rfl, rfl, rfl⟩
  case eth1Reset =>
    split at edge
    · rw [processEth1DataReset_frame edge]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl⟩
  case payments =>
    split at edge
    · rw [processBuilderPendingPayments_eq edge]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl⟩
  case slashingsReset =>
    obtain ⟨_, _, _, _, rfl⟩ := processSlashingsReset_eq edge
    exact ⟨rfl, rfl, rfl, rfl⟩
  case randaoReset =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := processRandaoMixesReset_eq edge
    exact ⟨rfl, rfl, rfl, rfl⟩
  case history =>
    split at edge
    · unfold processHistoricalSummariesUpdate at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact ⟨rfl, rfl, rfl, rfl⟩
    · unfold processHistoricalRootsUpdate at edge
      simp only [bind_ok_iff, liftAccessor_ok] at edge
      obtain ⟨_, _, edge⟩ := edge
      split at edge
      · simp only [bind_ok_iff, liftSsz_ok, pure, Except.pure, Except.ok.injEq] at edge
        obtain ⟨_, _, _, _, rfl⟩ := edge
        exact ⟨rfl, rfl, rfl, rfl⟩
      · cases edge; exact ⟨rfl, rfl, rfl, rfl⟩
  case participation =>
    split at edge
    · subst edge
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rename_i early
      obtain ⟨u, computed, _, _, restored⟩ :=
        processParticipationRecordUpdates_eq (state := s) (Nat.lt_of_not_le early)
      obtain rfl := Except.ok.inj (computed.symm.trans edge)
      exact ⟨congrArg (·.attesterRecords) restored, congrArg (·.validators) restored,
        congrArg (·.slot) restored, congrArg (·.earliestConsolidationEpoch) restored⟩
  case syncCommittees =>
    split at edge
    · unfold processSyncCommitteeUpdates at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      all_goals exact ⟨rfl, rfl, rfl, rfl⟩
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl⟩
  case proposerLookahead =>
    split at edge
    · simp only [processProposerLookahead, bind_ok_iff, pure, Except.pure,
        Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact ⟨rfl, rfl, rfl, rfl⟩
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl⟩
  case ptcWindow =>
    split at edge
    · simp only [processPtcWindow, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at edge
      obtain ⟨_, _, _, _, rfl⟩ := edge
      exact ⟨rfl, rfl, rfl, rfl⟩
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl⟩
  case seats => exact absurd rfl seats
  case preregistrationExpiry =>
    split at edge
    · subst edge
      exact ⟨rfl, rfl, rfl, rfl⟩
    · exact edge ▸ ⟨rfl, rfl, rfl, rfl⟩
  all_goals simp at other

/-- The update of the effective balances keeps the records and every activation epoch. -/
private theorem activityStep_processEffectiveBalanceUpdates {s t : BeaconState preset fork}
    (computed : processEffectiveBalanceUpdates s = .ok t) : ActivityStep s t :=
  processEffectiveBalanceUpdates_induction (ActivityStep s)
    (fun current index next held step => by
      unfold updateEffectiveBalance at step
      obtain ⟨v, found, step⟩ := bind_ok_iff.mp step
      obtain ⟨_, -, step⟩ := bind_ok_iff.mp step
      obtain ⟨_, -, set⟩ := bind_ok_iff.mp step
      exact held.trans (ActivityStep.of_setValidatorAt
        (getValidatorAt_eq_ok_iff.mp (liftAccessor_ok.mp found)) (by rfl)
        (liftAccessor_ok.mp set)))
    (.refl s) computed

/-- Every epoch stage but three keeps the records, the slot and every activation epoch.

From PQ the seat pass writes records and activation epochs. -/
theorem EpochStage.Edge.activityStep {config : Config} {checks : SignatureChecks}
    {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t)
    (other : stage ≠ .registry ∧ stage ≠ .pendingDeposits) (seats : stage ≠ .seats := by decide) :
    ActivityStep s t := by
  by_cases balances : stage = .effectiveBalances
  · subst balances
    simp only [EpochStage.Edge] at edge
    exact activityStep_processEffectiveBalanceUpdates edge
  by_cases consolidations : stage = .pendingConsolidations
  · subst consolidations
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact ActivityStep.of_processPendingConsolidations edge
    · exact edge ▸ .refl _
  obtain ⟨records, validators, slot, -⟩ :=
    edge.attesterRecords ⟨other.1, other.2, consolidations, balances⟩ seats
  exact ⟨records, slot, .of_data (congrArg (·.data) validators)⟩

/-! ## An epoch -/

/-- What a stage after the registry updates keeps, from a state that meets three conditions.

The state is before the last epoch and has an indexable registry.

Its records are unique and follow activation.

The stage keeps the slot, every activation epoch, both properties and the indexable registry. -/
private def FollowStep (pq : .pq ≤ fork) (a b : BeaconState preset fork) : Prop :=
  getCurrentEpoch a < FAR_FUTURE_EPOCH → a.validators.data.size ≤ 2 ^ 64 →
    Unique (records a pq) → RecordsFollowActivation a pq →
      b.slot = a.slot ∧ ActivationKept a b ∧ Unique (records b pq) ∧
        RecordsFollowActivation b pq ∧ b.validators.data.size ≤ 2 ^ 64

private theorem FollowStep.refl {pq : .pq ≤ fork} (a : BeaconState preset fork) :
    FollowStep pq a a :=
  fun _ size unique held => ⟨rfl, .refl a, unique, held, size⟩

private theorem FollowStep.trans {pq : .pq ≤ fork} {a m b : BeaconState preset fork}
    (one : FollowStep pq a m) (two : FollowStep pq m b) : FollowStep pq a b := by
  intro live size unique held
  obtain ⟨slot, kept, mUnique, mHeld, mSize⟩ := one live size unique held
  have epoch : getCurrentEpoch m = getCurrentEpoch a := by simp only [getCurrentEpoch, slot]
  obtain ⟨slot', kept', bUnique, bHeld, bSize⟩ := two (epoch ▸ live) mSize mUnique mHeld
  exact ⟨slot'.trans slot, kept.trans kept', bUnique, bHeld, bSize⟩

private theorem FollowStep.of_activity {pq : .pq ≤ fork} {a b : BeaconState preset fork}
    (step : ActivityStep a b)
    (size : a.validators.data.size ≤ 2 ^ 64 → b.validators.data.size ≤ 2 ^ 64) :
    FollowStep pq a b := fun _ indexable unique held =>
  let ⟨u, h⟩ := step.follow unique held
  ⟨step.slot, step.kept, u, h, size indexable⟩

/-- The stages before the registry updates keep the records, the validators and the slot. -/
private theorem keeps_before_registry {config : Config} {checks : SignatureChecks}
    {ks : List EpochStage} {s t : BeaconState preset fork}
    (inside : ∀ k ∈ ks, k ∈ EpochStage.stagesBefore .registry)
    (head : EpochTrace (EpochStage.action config checks) ks s t) :
    t.attesterRecords = s.attesterRecords ∧ t.validators = s.validators ∧ t.slot = s.slot := by
  have stagesBefore : EpochStage.stagesBefore .registry =
      [.justification, .inactivity, .rewards, .reserveRewards] := rfl
  refine head.transport
    (fun a b => b.attesterRecords = a.attesterRecords ∧ b.validators = a.validators ∧
      b.slot = a.slot)
    (fun _ => ⟨rfl, rfl, rfl⟩)
    (by
      intro a b c one two
      exact ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩)
    (fun k member a b ok =>
      ((EpochStage.action_cases.mp ok).attesterRecords ?_ ?_).imp_right (·.imp_right (·.1)))
  all_goals
    have listed := inside k member
    rw [stagesBefore] at listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl <;> decide

/-- From PQ, the registry updates and the stages around them keep the records unique.

The records also keep following activation. -/
private theorem follow_through_registry {config : Config} {checks : SignatureChecks}
    {rest : List EpochStage} {s before next t : BeaconState preset fork} (pq : .pq ≤ fork)
    (unique : Unique (records s pq)) (held : RecordsFollowActivation s pq)
    (indexable : s.RegistryIndexable) (live : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    (other : ∀ k ∈ rest, k ≠ .registry)
    (head :
      EpochTrace (EpochStage.action config checks) (EpochStage.stagesBefore .registry) s before)
    (step : EpochStage.action config checks .registry before = .ok next)
    (tail : EpochTrace (EpochStage.action config checks) rest next t) :
    Unique (records t pq) ∧ RecordsFollowActivation t pq ∧ ActivationKept s t ∧
      t.slot = s.slot := by
  have headEq := keeps_before_registry (fun _ member => member) head
  have bRecords : records before pq = records s pq := by simp [records, headEq.1]
  have bKept : ActivationKept s before := .of_data (congrArg (·.data) headEq.2.1)
  have bEpoch : getCurrentEpoch before = getCurrentEpoch s := by
    simp only [getCurrentEpoch, headEq.2.2]
  obtain ⟨nUnique, nHeld, nKept, nSlot⟩ := processRegistryUpdates_follow pq
    (bRecords ▸ unique) (held.of_kept bKept fun r member => bRecords ▸ member)
    (by unfold BeaconState.RegistryIndexable at indexable; rw [headEq.2.1]; exact indexable)
    (bEpoch ▸ live) (EpochStage.action_cases.mp step)
  -- Each stage after the registry updates follows, the seat pass included.
  have tailStep : FollowStep pq next t := by
    refine tail.transport (FollowStep pq) FollowStep.refl (fun one two => one.trans two)
      (fun k member a b ok => ?_)
    have edge := EpochStage.action_cases.mp ok
    have registry := other k member
    by_cases deposits : k = .pendingDeposits
    · subst deposits
      have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
      simp only [EpochStage.Edge, electra, processPendingDepositsAtFork, ↓reduceDIte] at edge
      exact processPendingDeposits_of (FollowStep pq) FollowStep.refl
        (fun one two => one.trans two)
        (fun applied live size unique held =>
          let ⟨u, h, kept, slot⟩ := applyPendingDeposit_follow unique held applied
          ⟨slot, kept, u, h, applyPendingDeposit_of
            (fun a b : BeaconState preset fork =>
              a.validators.data.size ≤ 2 ^ 64 → b.validators.data.size ≤ 2 ^ 64)
            (fun _ => id) (fun one two => two ∘ one)
            (fun raised => by rw [increaseBalance_validators raised]; exact id)
            (fun added _ => by
              have lt := addValidatorToRegistry_size_lt added
              rw [addValidatorToRegistry_validators_eq_push added, Array.size_push]
              omega)
            (fun _ _ _ _ => id) applied size⟩)
        (fun _ _ _ => FollowStep.of_activity ⟨rfl, rfl, .of_data rfl⟩ id) edge
    by_cases seats : k = .seats
    · -- The prune keeps a sublist, the seat updates follow, and the exits write no record.
      subst seats
      intro live size unique held
      simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
      obtain ⟨pruned, seated, prunedOk, seatedOk, exited⟩ := edge
      obtain ⟨sub, -, -, prunedSlot, prunedValidators⟩ := pruneAttesterRecords_records prunedOk
      have pUnique : Unique (records pruned pq) := unique.sublist sub
      have pHeld : RecordsFollowActivation pruned pq :=
        held.of_kept (.of_data (congrArg (·.data) prunedValidators))
          fun r member => sub.subset member
      have pEpoch : getCurrentEpoch pruned = getCurrentEpoch a := by
        simp only [getCurrentEpoch, prunedSlot]
      obtain ⟨sUnique, sHeld, sKept, sSize, seatSlot⟩ := processSeatUpdates_follow pUnique pHeld
        (by rw [prunedValidators]; exact size) (pEpoch ▸ live) seatedOk
      have exitStep := ActivityStep.of_exitUnseatedEntrants exited
      obtain ⟨tUnique, tHeld⟩ := exitStep.follow sUnique sHeld
      refine ⟨by rw [exitStep.slot, seatSlot, prunedSlot],
        (ActivationKept.of_data (congrArg (·.data) prunedValidators)).trans
          (sKept.trans exitStep.kept), tUnique, tHeld, ?_⟩
      rw [(exitUnseatedEntrants_unactivated exited).1, sSize, prunedValidators]
      exact size
    have step := edge.activityStep ⟨registry, deposits⟩ seats
    refine .of_activity step ?_
    by_cases consolidations : k = .pendingConsolidations
    · subst consolidations
      simp only [EpochStage.Edge] at edge
      split at edge
      · intro small
        have each := (processPendingConsolidations_kept edge).1.2.2 (2 ^ 64)
        refine Nat.le_of_not_lt fun inside => ?_
        have outside : a.validators.data[2 ^ 64]? = none := Array.getElem?_eq_none (by omega)
        rw [outside, Array.getElem?_eq_getElem inside] at each
        simp at each
      · subst edge
        exact id
    by_cases balances : k = .effectiveBalances
    · subst balances
      simp only [EpochStage.Edge] at edge
      have same := processEffectiveBalanceUpdates_induction
        (fun u : BeaconState preset fork => u.validators.data.size = a.validators.data.size)
        (fun current index next held update => by
          unfold updateEffectiveBalance at update
          obtain ⟨v, found, update⟩ := bind_ok_iff.mp update
          obtain ⟨_, -, update⟩ := bind_ok_iff.mp update
          obtain ⟨_, -, set⟩ := bind_ok_iff.mp update
          rw [(sameSizes_setValidatorAt (liftAccessor_ok.mp set)).1]
          exact held)
        rfl edge
      rw [same]
      exact id
    obtain ⟨-, validators, -, -⟩ :=
      edge.attesterRecords ⟨registry, deposits, consolidations, balances⟩ seats
    rw [validators]
    exact id
  have nEpoch : getCurrentEpoch next = getCurrentEpoch s := by
    simp only [getCurrentEpoch, nSlot, headEq.2.2]
  have nSize : next.validators.data.size ≤ 2 ^ 64 := by
    have regEdge := EpochStage.action_cases.mp step
    simp only [EpochStage.Edge, processRegistryUpdates, pq, ↓reduceIte] at regEdge
    have same : next.validators.data.size = before.validators.data.size :=
      foldlM_ok_rel
        (fun a b : BeaconState preset fork => b.validators.data.size = a.validators.data.size)
        (fun _ => rfl) (fun one two => two.trans one)
        (fun _ _ _ ok => size_updateRegistryEntryElectra ok) regEdge
    rw [same, headEq.2.1]
    exact indexable
  obtain ⟨tSlot, tKept, tUnique, tHeld, -⟩ := tailStep (nEpoch ▸ live) nSize nUnique nHeld
  exact ⟨tUnique, tHeld, bKept.trans (nKept.trans tKept), tSlot.trans (nSlot.trans headEq.2.2)⟩

/-- From PQ, an epoch keeps the records unique and following activation, with no ceiling. -/
theorem processEpoch_follow {config : Config} {checks : SignatureChecks}
    {s t : BeaconState preset fork} (pq : .pq ≤ fork) (unique : Unique (records s pq))
    (held : RecordsFollowActivation s pq) (indexable : s.RegistryIndexable)
    (live : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    (computed : processEpoch config checks s = .ok t) :
    Unique (records t pq) ∧ RecordsFollowActivation t pq ∧ ActivationKept s t ∧
      t.slot = s.slot := by
  obtain ⟨before, next, head, step, tail⟩ := processEpoch_cut .registry computed
  exact follow_through_registry pq unique held indexable live (by decide) head step tail

/-- From PQ, each prefix of the epoch schedule keeps the records unique and following activation.

The payload committees read the records after the prefix that ends with the proposer lookahead. -/
theorem RecordsKept.of_prefix {config : Config} {checks : SignatureChecks}
    {s t : BeaconState preset fork} (pq : .pq ≤ fork) (holds : RecordsKept s pq)
    (indexable : s.RegistryIndexable) (live : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    {ks : List EpochStage} (leading : ks <+: EpochStage.epochStages)
    (computed : EpochTrace.run (EpochStage.action config checks) ks s = .ok t) :
    RecordsKept t pq := by
  have taken := (List.prefix_iff_eq_take.mp leading).symm
  generalize ks.length = n at taken
  subst taken
  have trace := EpochTrace.run_ok_iff.mp computed
  have split : EpochStage.epochStages = EpochStage.stagesBefore .registry ++
      .registry :: EpochStage.stagesAfter .registry := rfl
  have before : (EpochStage.stagesBefore .registry).length = 4 := rfl
  by_cases short : n ≤ 4
  · -- The prefix ends before the registry updates, which keep the records.
    have inside : ∀ k ∈ EpochStage.epochStages.take n, k ∈ EpochStage.stagesBefore .registry := by
      intro k member
      rw [split, List.take_append_of_le_length (by omega)] at member
      exact List.mem_of_mem_take member
    have kept := keeps_before_registry inside trace
    exact holds.of_same kept.1 (.of_data (congrArg (·.data) kept.2.1))
  · -- The prefix runs the registry updates, then a prefix of the later stages.
    rw [split, List.take_append, List.take_of_length_le (by omega), before,
      show n - 4 = (n - 5) + 1 by omega, List.take_succ_cons] at trace
    obtain ⟨mid, head, rest⟩ := EpochTrace.append_iff.mp trace
    cases rest with
    | cons step tail =>
      obtain ⟨u, h, -, -⟩ := follow_through_registry pq (holds.1 pq) holds.2 indexable live
        (fun k member same => by
          subst same
          exact absurd (List.mem_of_mem_take member) (by decide))
        head step tail
      exact ⟨fun _ => u, h⟩

/-! ## A slot -/

/-- From PQ, an epoch keeps the records unique and following activation, with no ceiling. -/
theorem RecordsKept.of_processEpoch {config : Config} {checks : SignatureChecks}
    {s t : BeaconState preset fork} (pq : .pq ≤ fork) (holds : RecordsKept s pq)
    (indexable : s.RegistryIndexable) (live : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    (computed : processEpoch config checks s = .ok t) : RecordsKept t pq := by
  obtain ⟨u, h, -, -⟩ := processEpoch_follow pq (holds.1 pq) holds.2 indexable live computed
  exact ⟨fun pq' => u, h⟩

/-- Caching a slot keeps the records. -/
theorem RecordsKept.of_processSlot {s t : BeaconState preset fork} {pq : .pq ≤ fork}
    (holds : RecordsKept s pq) (computed : processSlot s = .ok t) : RecordsKept t pq := by
  obtain ⟨_, eq⟩ := processSlot_ok computed
  exact holds.of_same (by rw [eq]) (.of_data (by rw [eq]))

/-- From PQ, one slot keeps the records unique and following activation, with no ceiling. -/
theorem RecordsKept.of_advanceSlot {config : Config} {checks : SignatureChecks}
    {s t : BeaconState preset fork} (pq : .pq ≤ fork) (holds : RecordsKept s pq)
    (indexable : s.RegistryIndexable) (computed : advanceSlot config checks s = .ok t) :
    RecordsKept t pq := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨w, cachedEq⟩ := processSlot_ok run.cachedOk
  have cValidators : run.cached.validators = s.validators := by rw [cachedEq]
  have cSlot : run.cached.slot = s.slot := by rw [cachedEq]
  have cHolds : RecordsKept run.cached pq :=
    holds.of_same (by rw [cachedEq]) (.of_data (congrArg (·.data) cValidators))
  have cIndexable : run.cached.RegistryIndexable := by
    unfold BeaconState.RegistryIndexable at indexable ⊢; rw [cValidators]; exact indexable
  -- The slot is below the largest, since its successor fits, so the epoch is too.
  have live : getCurrentEpoch run.cached < FAR_FUTURE_EPOCH := by
    have next := run.next_toNat
    have bound := run.next.toNat_lt
    rw [UInt64.lt_iff_toNat_lt]
    simp only [getCurrentEpoch, computeEpochAtSlot, UInt64.toNat_div, cSlot]
    have := Nat.div_le_self s.slot.toNat preset.SLOTS_PER_EPOCH.toNat
    change _ < 2 ^ 64 - 1
    omega
  have epoched : RecordsKept run.epoched pq := by
    rcases epochIfLast_cases run.epochedOk with ⟨-, epochOk⟩ | ⟨-, same⟩
    · exact .of_processEpoch pq cHolds cIndexable live epochOk
    · rw [same]; exact cHolds
  exact epoched.of_same rfl (.of_data rfl)

/-! ## An upgrade -/

/-- An upgrade keeps the records: only the upgrade to PQ reaches PQ, and it writes kept ones. -/
theorem RecordsKept.of_upgradeNext {config : Config} {checks : SignatureChecks}
    {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) :
    ∀ pq, RecordsKept post.val.state pq := by
  intro pq
  obtain ⟨fork, state⟩ := pre
  cases fork
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact .of_upgradeToPq upgraded
  case pq =>
    simp only [upgradeNext] at computed
    cases computed
  all_goals
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    first
      | (obtain ⟨_, -, rfl⟩ := computed; exact absurd pq (by dsimp only; decide))
      | cases computed

end EthLib.Consensus
